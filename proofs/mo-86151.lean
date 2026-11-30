import OMAStatements.S_mo_86151

-- Problem: comprehension in Boolean-valued vs Lukasiewicz-valued models (MathOverflow 86151)
-- Upstream: statements/mo-86151.lean (declaration OMA.S_mo_86151.main)
-- Boolean: instantiate x := r, (a ⇨ aᶜ) ⊓ (aᶜ ⇨ a) = aᶜ ⊓ a = ⊥. Lukasiewicz: one point, value 1/2.

namespace OMA.P86151

theorem bool_part (B : Type) [CompleteBooleanAlgebra B] (M : Type) (mem : M → M → B) :
    (⨆ r, ⨅ x, ((mem x r ⇨ (mem x x)ᶜ) ⊓ ((mem x x)ᶜ ⇨ mem x r))) = ⊥ := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro r
  refine (iInf_le _ r).trans ?_
  rw [himp_eq, himp_eq, compl_compl]
  simp

theorem luk_part : ∃ (M : Type) (mem : M → M → ℝ), (∀ x y, 0 ≤ mem x y ∧ mem x y ≤ 1) ∧
    (⨆ r, ⨅ x, (1 - |mem x r - (1 - mem x x)|)) = 1 := by
  refine ⟨Unit, fun _ _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num

end OMA.P86151

open OMA.P86151 in
theorem OMA.solution : type_of% @OMA.S_mo_86151.main := ⟨bool_part, luk_part⟩
