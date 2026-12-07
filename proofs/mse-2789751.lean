import OMAStatements.S_mse_2789751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2789751.main := by
  refine ⟨?_, ?_⟩
  · intro G _ g h h1 h2
    have hh : h = (g ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left h1
    subst hh
    have hg : g⁻¹ = 1 := by
      rw [← h2]
      group
    have hg1 : g = 1 := inv_eq_one.mp hg
    subst hg1
    simp
  · refine ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, ?_⟩
    first | decide | (refine ⟨rfl, rfl, ?_⟩; decide)
