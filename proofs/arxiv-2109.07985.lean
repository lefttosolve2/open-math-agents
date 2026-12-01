import OMAStatements.S_arxiv_2109_07985

namespace OMA.X_arxiv_2109_07985

open OMA.S_arxiv_2109_07985

theorem poly_ne (P : MvPolynomial (Fin 2) ℚ) (v : Fin 2 → ℚ) (h : MvPolynomial.eval v P ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) K P ≠ 0 := by
  intro h0
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h0
  rw [h0, map_zero] at h
  exact h rfl

theorem hq : q ≠ 0 := poly_ne _ ![1, 1] (by simp)
theorem ht : t ≠ 0 := poly_ne _ ![1, 1] (by simp)

theorem hq2 : q ^ 2 - 1 ≠ 0 := by
  have := poly_ne (MvPolynomial.X 0 ^ 2 - 1) ![2, 0] (by simp; norm_num)
  simpa [q, map_sub, map_pow] using this

theorem hD : q ^ 6 + t ^ 4 ≠ 0 := by
  have := poly_ne (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 4) ![1, 1] (by simp)
  simpa [q, t, map_add, map_pow] using this

theorem hqq : q - q⁻¹ ≠ 0 := by
  intro h
  apply hq2
  have : q - q⁻¹ = (q ^ 2 - 1) / q := by field_simp [hq]
  rw [this, div_eq_zero_iff] at h
  rcases h with h | h
  · exact h
  · exact absurd h hq

theorem entries : cartanC2 = !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] := by
  have h1 := hqq
  have h0 := hq
  have h2 : -1 + q ^ 2 ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact hq2
  have h3 := hq2
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [cartanC2, deformedCartan, qInt, zpow_neg, zpow_ofNat]
  all_goals (try field_simp)
  all_goals (try ring)

end OMA.X_arxiv_2109_07985

open OMA.S_arxiv_2109_07985 OMA.X_arxiv_2109_07985 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07985.main := by
  have h0 := hq
  have h1 := ht
  have h2 := hD
  have hdet : cartanC2.det = q ^ 3 * t ^ (-2 : ℤ) + q ^ (-3 : ℤ) * t ^ 2 := by
    rw [entries, Matrix.det_fin_two_of]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    ring
  refine ⟨entries, hdet, ?_, ?_⟩
  · rw [hdet]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    ring
  · apply Matrix.inv_eq_left_inv
    rw [entries]
    have h3 : 1 + q ^ 6 * (t ^ 4)⁻¹ ≠ 0 := by
      rw [show 1 + q ^ 6 * (t ^ 4)⁻¹ = (q ^ 6 + t ^ 4) / t ^ 4 by field_simp; ring]
      exact div_ne_zero h2 (pow_ne_zero _ h1)
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_neg, zpow_ofNat]
    all_goals (try field_simp)
    all_goals (try ring)
    all_goals (rw [← add_mul]; exact mul_inv_cancel₀ (by simpa using h2))
