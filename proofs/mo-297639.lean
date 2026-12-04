import OMAStatements.S_mo_297639
import Mathlib

open scoped Topology
open OMA.S_mo_297639 in
theorem OMA.solution : type_of% @OMA.S_mo_297639.main := by
  intro E _ _ _ R center r P S hS
  have h0 : S 0 = P := by
    simp only [S, P, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have hidem : ∀ z, S 0 (S 0 z) = S 0 z := by
    intro z
    have := congrArg (fun T => T z) (hS 0 0 le_rfl le_rfl)
    simp only [add_zero, ContinuousLinearMap.comp_apply] at this
    exact this.symm
  have hfix : ∀ x ∈ Set.range P, S 0 x = x := by
    rintro x ⟨z, rfl⟩
    rw [h0] at hidem ⊢
    exact hidem z
  refine ⟨h0, fun t ht x => ⟨S t x, ?_⟩, hfix, ⟨fun h z => ⟨z, ?_⟩, fun h => ?_⟩⟩
  · have := congrArg (fun T => T x) (hS 0 t le_rfl ht)
    simp only [zero_add, ContinuousLinearMap.comp_apply] at this
    rw [← h0]; exact this.symm
  · rw [← h0, h]; rfl
  · apply ContinuousLinearMap.ext
    intro x
    exact hfix x (h x)
