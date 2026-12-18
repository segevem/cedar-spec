---
name: 1087-notation-deadoperand
description: "#1087 state: pushed 11479832 (notation, golfed proofs, levels split to cedar/relational-spec-level) and next steps for the #1088 rebase"
---

State (2026-12-02): all in ~/pr-stack/cedar-l1-main, UNCOMMITTED on top of 662c6f32 (scratch copy
~/pr-stack/cedar-notation; patch ~/sv3/pr-bodies/1087-notation.patch). Full Cedar build, lake lint,
standard axioms all pass.

Done in #1087's spec (Typing.lean + proofs in Thm/…/Flags.lean, Policy.lean):
- Bool flags → enums `EntityCheck` (declared/unchecked), `SyntaxCheck` (parsed/any); section variables.
- Notation for nearly every relation: `env; c ⊢ x : ty ⊣ cout` (local), `⊢ˡ`/`⊢ˢ`/`⊢[decl, syn]`,
  `⊢*`, `⊢ᶜᵃˡˡ`, `⊢ᶠˡᵈ`, `⊢ᵒʳᵈ[lb]`, `⊢ʳᵉᶜᵈ[b]`, `⊢ᵈᵉᵃᵈ`, `⊢ʰᵃˢ`, `⊢ᵍᵉᵗ`, `⊢ᵉˣᵗ`, `k ↦ v ∈ m`,
  `k ↦ _ ∉ m`, `↦ᵃᵗᵗ/ᵗᵃᵍ/ᵗᵃᵍˢ/ᵃⁿᶜ/ᵉⁿᵘᵐ/ᵘⁱᵈ`, `∪ᶜᵃᵖ`, `⊆ᶜᵃᵖ`, `⊩ x ∋ᵃᵗᵗ/ᵗᵃᵍ`, `≼[…]`, `⋠[…]`,
  `≼?[acts]`, `≼*[acts]`, `∈ᵘⁱᵈ/ᵗʸᵖ/ᵈᵉᶜ[ets, acts]`, `<ᵏᵉʸ`, `⇝ˢᵒʳᵗ`, `≠ᵖʳⁱᵐ`, `≠ᵇᵒᵒˡ`, `⊔?`, `⊔*`.
  User kept as names: LubQualified, LubRecord, InsertSortedField, shape tests, Valid* parse checks.
- Pattern: `section; set_option hygiene false in local notation …; inductive …; end; /-- doc -/ notation …`
  (auto unexpander). Only the 9 `;`-judgments use `syntax`+`atomic(…)`+hand unexpanders (`;` would
  otherwise break `tac; tac`). User prefers ≤3–4 letter superscript words (monospace spacing).
- `DeadOperand` is structural (rules per Expr form, guards DeclIf/IsTargetOf/ExtHasIf/DistinctKeysIf);
  `deadOperand_iff` proves it equals old `DeclIf ∧ ParserImageIf`. New `DistinctKeys` (via
  MapNotContainsKey), `Idents`/`ExtHasParsed`; `isCedarIdent a = true` is the only Boolean leaf.
  ParserImageIf removed. Lean promoted DeadOperand's `env` to a parameter (still explicit in ctors).

Next steps:
1. #1087: user commits (`git commit -a --amend -s --no-edit`) and force-pushes
   (`--force-with-lease=cedar/relational-spec:662c6f32`); check CI/DCO; update PR body
   (~/sv3/pr-bodies/1087.md) with a short paragraph on flags + notation. Optional polish: drop the
   repeated "`X args`:" prefix in borrowed notation docstrings; restate headline theorems with ⊢ˡ/⊢ˢ.
2. #1088 rebase (blocked until Specimen+Basalt on Lean 4.36): Bool→enum renames; derive DeadOperand's
   generator via derive_mutual; DROP hand-written dead-operand producer (Instances.lean ~762, its 1/4
   anyExpr-then-check branch nearly always fails under strict flags) and parserImageB/entitiesDeclaredB
   (rename any survivors to Cedar style `is…`); add a delegated hand-written identifier producer (with
   laws) for `isCedarIdent s = true` (#102 producer premises). User: no sanity-check assertions (proofs
   cover correctness); #1087 spec must not differ between #1087 and #1088.
3. Character-level CedarIdent relation crashed Specimen (Option.get! none; Char.ofNat/String.ofList in
   conclusions) — separate Specimen task if ever wanted.

**How to apply:** before touching #1087 again, re-read cedar-l1-main's working tree (uncommitted).

**Update 2026-12-09:** all of the above is PUSHED. #1087 = 11479832 (one signed-off commit): notation+enums, proof files renamed TypingSoundness/TypingCompleteness, strict validation theorem for policy sets, proofs golfed 9.8k→7.5k lines (shared helpers in Thm/…/Relational/Lemmas.lean; per-rule metaprogram tactic tried on hasType_sound and REJECTED: +50% compile time; CapsCongr keeps its small `rebuild` elab), and the levels part (ValidPolicyAtLevel/LevelOk/validateWithLevel_iff, ~1160 lines) REMOVED from the PR — saved on fork branch cedar/relational-spec-level (761fcd70, on top of #1087) for a follow-up PR. PR body in ~/sv3/pr-bodies/1087.md. Scratch: golf-*/golf2-* worktrees, golf-merge.
