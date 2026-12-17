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

module

public import Cedar.Thm.Validation.Relational.TypingCompleteness

/-! # `HasType` reads its input capabilities only up to `CapsEquiv`

This follows from soundness and completeness: a derivation from `c` is a run of `typeOf` on the
erasure of `c`, which (`typeOf_capsEquiv`) is a run on any set-equal capabilities, and completeness
gives a derivation from any `c''` with set-equal erasure. -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec Cedar.Data Cedar.Validation

/-- Input-capability congruence: `HasType` consults its input capabilities only up to set-equality
    of their erasures (`CapsEquiv`), and its output capabilities vary only up to set-equality when
    the input capabilities do. -/
theorem hasType_capsCongr {env : TypeEnv} (hwf : EnvAssumptions env) {x : Expr} {c c'' : TCaps}
    {ty : CedarType} {cout : TCaps} (h : HasType .unchecked .any x c env ty cout)
    (he : CapsEquiv (eraseCaps c) (eraseCaps c'')) :
    ∃ cout', HasType .unchecked .any x c'' env ty cout' ∧
      CapsEquiv (eraseCaps cout) (eraseCaps cout') := by
  obtain ⟨tx, c₁, hx, ht, hc₁⟩ := hasType_sound hwf h
  obtain ⟨c₂, hx₂, hc₂⟩ := typeOf_capsEquiv he hx
  obtain ⟨cout', hHT, hc'⟩ := typeOf_complete hwf hx₂ c'' (.refl _)
  exact ⟨cout', ht ▸ hHT, (hc₁.trans hc₂).trans hc'.symm⟩

/-- Input-capability congruence for strict typing. -/
theorem hasType_capsCongr_strict {env : TypeEnv} (hwf : EnvAssumptions env) {x : Expr}
    {c c'' : TCaps} {ty : CedarType} {cout : TCaps}
    (h : HasType .declared .parsed x c env ty cout)
    (he : CapsEquiv (eraseCaps c) (eraseCaps c'')) :
    ∃ cout', HasType .declared .parsed x c'' env ty cout' ∧
      CapsEquiv (eraseCaps cout) (eraseCaps cout') := by
  obtain ⟨cout', hHT, hc⟩ := hasType_capsCongr hwf h.weaken he
  obtain ⟨hd, hk⟩ := h.strict_syntax
  exact ⟨cout', hHT.strengthen hd hk, hc⟩

end Cedar.Validation.Relational
