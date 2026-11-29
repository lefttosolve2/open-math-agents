import OMAStatements.S_oeis_a301708

-- Problem: A301708, Barker's closed form (no range given) fails at n = 0.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The constant coefficient of the g.f. is 1 * 1⁻¹ = 1, so a(0) = 1, while at n = 0 the right
side of the closed form is (i*(1 - 1) + 22*0)/4 = 0. -/

namespace OMA_A301708_Proof

open OMA.S_oeis_a301708 PowerSeries

theorem a_zero : a 0 = 1 := by
  unfold a
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_inv]
  simp

end OMA_A301708_Proof

open OMA.S_oeis_a301708 OMA_A301708_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301708.main) := by
  intro h
  have h0 := h 0
  rw [a_zero] at h0
  norm_num at h0
