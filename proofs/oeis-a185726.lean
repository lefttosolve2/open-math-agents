import OMAStatements.S_oeis_a185726
import Mathlib

open OMA.S_oeis_a185726

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  rintro ⟨F, D, S, hM, hD, hS⟩
  have hF : ∀ k < 10, PowerSeries.coeff k F = rowData k := hM
  have e : ((annihilator : ℚ[X]) : PowerSeries ℚ) * F =
      F - PowerSeries.C (4 : ℚ) * (F * PowerSeries.X ^ 1) + PowerSeries.C (6 : ℚ) * (F * PowerSeries.X ^ 2)
        - PowerSeries.C (4 : ℚ) * (F * PowerSeries.X ^ 3) + F * PowerSeries.X ^ 4 := by
    unfold annihilator
    simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, map_ofNat]
    ring
  have hs : ∀ k < 10, S.coeff k = [1, -1, 2, 0, 0, 0, 0, 0, 0, 0].getD k 0 := by
    intro k hk
    rw [← Polynomial.coeff_coe, ← hS, e]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    interval_cases k <;> simp [hF, rowData] <;> norm_num
  have hDS : D * S = (1 - X) ^ 4 * (1 - X ^ 4) := by
    apply Polynomial.coe_injective (R := ℚ)
    have h1 : ((D * S : ℚ[X]) : PowerSeries ℚ) = ((annihilator * numerator : ℚ[X]) : PowerSeries ℚ) := by
      rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hS, ← hD]
      ring
    rw [h1]
    unfold annihilator numerator
    rfl
  have hS0 : S ≠ 0 := by
    intro h; have := hs 2 (by norm_num); rw [h] at this; simp at this
  have hR0 : ((1 - X) ^ 4 * (1 - X ^ 4) : ℚ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℚ[X] => p.eval 2) h
    norm_num at this
  have hD0 : D ≠ 0 := by
    intro h; rw [h, zero_mul] at hDS; exact hR0 hDS.symm
  have hdeg : ((1 - X) ^ 4 * (1 - X ^ 4) : ℚ[X]).natDegree ≤ 8 := by
    compute_degree
  have hS2 : 2 ≤ S.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hs 2 (by norm_num)]; norm_num)
  have hDn : D.natDegree ≤ 6 := by
    have := Polynomial.natDegree_mul hD0 hS0
    rw [hDS] at this
    omega
  have hd7 : D.coeff 7 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hR : ((1 - X) ^ 4 * (1 - X ^ 4) : ℚ[X]) =
      1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 + 4 * X ^ 5 - 6 * X ^ 6 + 4 * X ^ 7 - X ^ 8 := by ring
  have hc : ∀ k, (D * S).coeff k = ((1 - X) ^ 4 * (1 - X ^ 4) : ℚ[X]).coeff k := fun k => by rw [hDS]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  have h6 := hc 6
  have h7 := hc 7
  simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, hR] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [hs 0 (by norm_num), hs 1 (by norm_num), hs 2 (by norm_num), hs 3 (by norm_num),
    hs 4 (by norm_num), hs 5 (by norm_num), hs 6 (by norm_num), hs 7 (by norm_num)] at h0 h1 h2 h3 h4 h5 h6 h7
  simp [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [hd7] at h7
  linarith
