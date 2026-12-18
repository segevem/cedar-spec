/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

import Lake
open Lake DSL

meta if get_config? env = some "dev" then -- dev is so not everyone has to build it
require "leanprover" / "doc-gen4" @ git "v4.36.0"

require "leanprover-community" / "batteries" @ git "v4.36.0"

-- Specimen derives the relational spec's generators (`CedarGen`), against Basalt
require specimen from git "https://github.com/strata-org/specimen" @ "0e61b44e3fb3a5a45750cf64326ff56cde903b1f"

package Cedar

@[default_target]
lean_lib Cedar where
  defaultFacets := #[LeanLib.staticFacet]

@[default_target]
lean_lib SymCC where
  defaultFacets := #[LeanLib.staticFacet]

lean_lib Cedar.SymCC where
  defaultFacets := #[LeanLib.staticFacet]

lean_lib DiffTest where
  defaultFacets := #[LeanLib.staticFacet]

lean_lib UnitTest where
  defaultFacets := #[LeanLib.staticFacet]

lean_lib SymTest where
  defaultFacets := #[LeanLib.staticFacet]

lean_lib Protobuf where
  defaultFacets := #[LeanLib.staticFacet]

lean_lib CedarProto where
  defaultFacets := #[LeanLib.staticFacet]

lean_lib CedarFFI where
  defaultFacets := #[LeanLib.staticFacet]

-- The FFI with the derived generators (`CedarFFI.Generate`), for the Rust harness's `specimen-gen`
-- feature, which links everything it reaches (`cedar-lean-ffi/build_lean_lib_gen.sh`).
lean_lib CedarFFIGen

/-- `--load-dynlib` for the compiled libraries of Specimen, Basalt and their dependencies that have
been built (their `:dynlib` facets), so that the derivations and proofs run Specimen's and
Basalt's tactics compiled; a library not built is left out, and its code is interpreted (the same
results, more slowly). In dependency order. -/
def nativeLibs : Array String := run_io do
  let libs : Array String := #[
    ".lake/packages/batteries/.lake/build/lib/libbatteries_Batteries.so",
    ".lake/packages/Qq/.lake/build/lib/libQq_Qq.so",
    ".lake/packages/aesop/.lake/build/lib/libaesop_Aesop.so",
    ".lake/packages/proofwidgets/.lake/build/lib/libproofwidgets_ProofWidgets.so",
    ".lake/packages/importGraph/.lake/build/lib/libimportGraph_ImportGraph.so",
    ".lake/packages/LeanSearchClient/.lake/build/lib/libLeanSearchClient_LeanSearchClient.so",
    ".lake/packages/plausible/.lake/build/lib/libplausible_Plausible.so",
    ".lake/packages/mathlib/.lake/build/lib/libmathlib_Mathlib.so",
    ".lake/packages/splitmix/.lake/build/lib/libsplitmix_SplitMixFFI.so",
    ".lake/packages/splitmix/.lake/build/lib/libsplitmix_SplitMix.so",
    ".lake/packages/basalt/.lake/build/lib/libbasalt_Basalt.so",
    ".lake/packages/specimen/.lake/build/lib/libspecimen_Specimen.so"
  ]
  let mut args := #[]
  for l in libs do
    let p : System.FilePath := __dir__ / l
    if ← p.pathExists then args := args.push s!"--load-dynlib={p}"
  return args

-- Generators for the relational spec, derived with Specimen. Not a default target.
-- The Basalt emission flag has to be set for the whole library (Specimen's
-- Docs/Specimen-Basalt-port.md, section 7.1); `weak.` because not every module imports Specimen.
lean_lib CedarGen where
  leanOptions := #[⟨`weak.specimen.emitBasalt, true⟩, ⟨`weak.specimen.matchTrees, true⟩]
  moreLeanArgs := nativeLibs


-- The proofs that the expression generators are sound and complete (`CedarGenProof.ExprGen`).
lean_lib CedarGenProof where
  roots := #[`CedarGenProof.ExprGen, `CedarGenProof.ExprGen.Setup, `CedarGenProof.ExprGen.Sound, `CedarGenProof.PolicyGen, `CedarGenProof.PolicyGenSound,
    `CedarGenProof.ExprGen.Parts]
  moreLeanArgs := nativeLibs

-- The large components' parts, checked 24 at once, with 8 threads each.
lean_lib CedarGenProofParts where
  globs := #[.submodules `CedarGenProof.ExprGen.Parts, .submodules `CedarGenProof.ExprGen.Floors]
  moreLeanArgs := nativeLibs.push "-j8"

lean_exe CedarUnitTests where
  root := `UnitTest.Main

lean_exe CedarSymTests where
  root := `SymTest.Main

lean_exe Cli where
  root := `Cli.Main

-- Check that a .lean file imports all files in its corresponding directory
partial def checkThmFile (module : String) (paths : List System.FilePath) : IO Nat := do
  let path := paths.head!
  let dir := path.withExtension ""
  if ← dir.isDir then
    let contents ← paths.mapM IO.FS.readFile
    let mod_files ← dir.readDir
    let mut exitCode := 0

    for file in mod_files.toList do
      let file_name := file.fileName
      if file_name.endsWith ".lean" then
        let subModule := s!"{module}.{file_name.dropEnd 5}"
        let expectedImports := [s!"import {subModule}\n", s!"import all {subModule}\n"]
        if contents.all λ content =>
            expectedImports.all λ expected => content.replace expected "" == content
        then
          IO.println s!"{path} missing import: import {subModule}"
          exitCode := 1
        let subExitCode ← checkThmFile subModule (dir / file_name :: paths)
        if subExitCode != 0 then
          exitCode := subExitCode

    return exitCode
  else
    return 0

/--
Check that Cedar.Thm imports all top level proofs recursively.

USAGE:
  lake run checkThm
  lake lint
-/
@[lint_driver]
script checkThm do
  let exitCode ← checkThmFile "Cedar.Thm" [⟨"Cedar/Thm.lean"⟩, ⟨"SymCC.lean"⟩]
  return ⟨exitCode⟩
