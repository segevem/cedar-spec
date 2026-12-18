# symcc_triage

`triage <schema.bin|schema.cedarschema> <policies.bin|policy.cedar> [outprefix|-]` compiles every policy of the input,
for every request environment of the schema, with the Rust SymCC compiler and the Lean one (through the FFI), and
prints the two sets of never-errors assertion terms: `=== policy i env ...: EQUAL|DIFFER`, `Lean asserts:`, `Rust asserts:`.
With an output prefix, the two SMT-LIB problems of every DIFFER pair are written to `<prefix>.e<env>.p<policy>.{rust,lean}.smt2`.
Environment: `QUIET=1` prints only DIFFER pairs; `DUMP_SCHEMA=1` prints the decoded protobuf schema and exits.

Build: needs the Lean library (`cedar-lean-ffi/build_lean_lib_gen.sh`) and `source cedar-drt/set_env_vars.sh`; the Cargo paths are
relative to this directory inside the cedar-spec checkout. Use it through `../../drt/triage_symcc.sh`.

Hand-written reproduction: a `.cedarschema` and a `.cedar` file (one policy), for example a policy with `getTag`/`hasTag` over an
entity with tags, or a record literal, and run `triage m.cedarschema m.cedar -`.
