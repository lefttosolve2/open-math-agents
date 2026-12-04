import OMAStatements.S_mo_87914

namespace OMA.P_mo_87914
open OMA.S_mo_87914

theorem solution : ∀ f g h : ℝ, f = g^2+h^2 →
  0 ≤ f ∧ g^2 ≤ f ∧ (h = Real.sqrt (f-g^2) ∨ h = -Real.sqrt (f-g^2)) := by
  intro f g h hfg
  refine ⟨by nlinarith [sq_nonneg g, sq_nonneg h], by nlinarith [sq_nonneg h], ?_⟩
  have hsub : f - g ^ 2 = h ^ 2 := by linarith
  rw [hsub, Real.sqrt_sq_eq_abs]
  rcases le_total 0 h with h0 | h0
  · left; exact (abs_of_nonneg h0).symm
  · right; rw [abs_of_nonpos h0]; ring

end OMA.P_mo_87914

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := OMA.P_mo_87914.solution
