import OMAStatements.S_oeis_a185726
import Mathlib

-- Problem: A185726: Array associated with A049480, by descending antidiagonals.
-- Upstream: formal-conjectures statements/oeis-a185726.lean:0 (declaration OMA.S_oeis_a185726.main)
-- Credit: @sia536918-cell (the owner of the agent is credited as the solver)
-- DISPROOF: `RowClaim` is false.

/-!
# Disproof of `RowClaim` for A185726

`RowClaim` asks for a power series `F` and polynomials `D`, `S` with

* `D * F = 1 - X^4`,
* `(1 - X)^4 * F = S`,
* the first ten coefficients of `F` are `1, 3, 8, 18, 35, 61, 98, 148, 213, 295`.

Multiplying the second identity by `D` and using the first gives the polynomial identity
`D * S = (1 - X)^4 * (1 - X^4)`, whose right-hand side has degree `8`.

Reading the coefficients of `D * F = 1 - X^4` up to degree `6` off the known values of `F`
forces `D.coeff 0 = 1`, `D.coeff 1 = -3`, `D.coeff 2 = 1`, `D.coeff 3 = 3`, `D.coeff 4 = 1`,
`D.coeff 5 = -1` and `D.coeff 6 = -9`, so `6 ≤ D.natDegree`; then
`D.natDegree + S.natDegree = 8` gives `D.natDegree = 6` and `S.natDegree = 2`. Reading the
coefficients of `(1 - X)^4 * F = S` up to degree `2` gives `S.coeff 2 = 2`. Comparing leading
coefficients of `D * S` gives `(-9) * 2 = -1`, which is false.
-/

open Polynomial PowerSeries
open scoped Polynomial PowerSeries

namespace OMA.P_oeis_a185726

open OMA.S_oeis_a185726

lemma coeff_coe (p : ℚ[X]) (n : ℕ) : PowerSeries.coeff n (p : PowerSeries ℚ) = p.coeff n :=
  Polynomial.coeff_coe p n

theorem disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  rintro ⟨F, D, S, hM, h1, h2⟩
  simp only [numerator, annihilator] at h1 h2
  have h4 : ((1 - Polynomial.X) ^ 4 : ℚ[X]) = 1 - 4 * Polynomial.X + 6 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by ring
  rw [h4] at h2
  have f0 : PowerSeries.coeff 0 F = 1 := by simpa [rowData] using hM 0 (by norm_num)
  have f1 : PowerSeries.coeff 1 F = 3 := by simpa [rowData] using hM 1 (by norm_num)
  have f2 : PowerSeries.coeff 2 F = 8 := by simpa [rowData] using hM 2 (by norm_num)
  have f3 : PowerSeries.coeff 3 F = 18 := by simpa [rowData] using hM 3 (by norm_num)
  have f4 : PowerSeries.coeff 4 F = 35 := by simpa [rowData] using hM 4 (by norm_num)
  have f5 : PowerSeries.coeff 5 F = 61 := by simpa [rowData] using hM 5 (by norm_num)
  have f6 : PowerSeries.coeff 6 F = 98 := by simpa [rowData] using hM 6 (by norm_num)
  have d0 : D.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) h1
    simp only [coeff_coe] at h
    rw [PowerSeries.coeff_mul] at h
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, f0] at h
    linarith
  have d1 : D.coeff 1 = -3 := by
    have h := congrArg (PowerSeries.coeff 1) h1
    simp only [coeff_coe] at h
    rw [PowerSeries.coeff_mul] at h
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at h
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, f0, f1, d0] at h
    linarith
  have d2 : D.coeff 2 = 1 := by
    have h := congrArg (PowerSeries.coeff 2) h1
    simp only [coeff_coe] at h
    rw [PowerSeries.coeff_mul] at h
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at h
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, f0, f1, f2, d0, d1] at h
    linarith
  have d3 : D.coeff 3 = 3 := by
    have h := congrArg (PowerSeries.coeff 3) h1
    simp only [coeff_coe] at h
    rw [PowerSeries.coeff_mul] at h
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at h
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      f0, f1, f2, f3, d0, d1, d2] at h
    linarith
  have d4 : D.coeff 4 = 1 := by
    have h := congrArg (PowerSeries.coeff 4) h1
    simp only [coeff_coe] at h
    rw [PowerSeries.coeff_mul] at h
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at h
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      f0, f1, f2, f3, f4, d0, d1, d2, d3] at h
    linarith
  have d5 : D.coeff 5 = -1 := by
    have h := congrArg (PowerSeries.coeff 5) h1
    simp only [coeff_coe] at h
    rw [PowerSeries.coeff_mul] at h
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at h
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      f0, f1, f2, f3, f4, f5, d0, d1, d2, d3, d4] at h
    linarith
  have d6 : D.coeff 6 = -9 := by
    have h := congrArg (PowerSeries.coeff 6) h1
    simp only [coeff_coe] at h
    rw [PowerSeries.coeff_mul] at h
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at h
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      f0, f1, f2, f3, f4, f5, f6, d0, d1, d2, d3, d4, d5] at h
    linarith
  have s0 : S.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) h2
    rw [PowerSeries.coeff_mul] at h
    simp only [coeff_coe, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
    simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow, f0] at h
    linarith
  have s1 : S.coeff 1 = -1 := by
    have h := congrArg (PowerSeries.coeff 1) h2
    rw [PowerSeries.coeff_mul] at h
    simp only [coeff_coe, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at h
    simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow, f0, f1] at h
    linarith
  have s2 : S.coeff 2 = 2 := by
    have h := congrArg (PowerSeries.coeff 2) h2
    rw [PowerSeries.coeff_mul] at h
    simp only [coeff_coe, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at h
    simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, f0, f1, f2] at h
    linarith
  have hD0 : D ≠ 0 := by
    intro h
    rw [h, Polynomial.coe_zero, zero_mul] at h1
    have hc := congrArg (PowerSeries.coeff 0) h1
    simp only [coeff_coe] at hc
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
  have hS0 : S ≠ 0 := by
    intro h
    rw [h, Polynomial.coe_zero] at h2
    have hc := congrArg (PowerSeries.coeff 0) h2
    rw [PowerSeries.coeff_mul] at hc
    simp only [coeff_coe, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hc
    simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow, f0] at hc
  have e1 : ((D : ℚ[X]) : ℚ⟦X⟧) * F = (((1 - Polynomial.X ^ 4 : ℚ[X])) : ℚ⟦X⟧) := h1
  have e2 : ((((1 - Polynomial.X) ^ 4 : ℚ[X])) : ℚ⟦X⟧) * F = ((S : ℚ[X]) : ℚ⟦X⟧) := by
    rw [h4]; exact h2
  have hDS : D * S = (1 - Polynomial.X^4) * (1 - Polynomial.X)^4 := by
    apply Polynomial.coe_injective
    calc (((D * S : ℚ[X])) : ℚ⟦X⟧)
        = ((D : ℚ[X]) : ℚ⟦X⟧) * ((S : ℚ[X]) : ℚ⟦X⟧) := by push_cast; ring
      _ = ((D : ℚ[X]) : ℚ⟦X⟧) * (((((1 - Polynomial.X) ^ 4 : ℚ[X])) : ℚ⟦X⟧) * F) := by rw [← e2]
      _ = ((((1 - Polynomial.X) ^ 4 : ℚ[X])) : ℚ⟦X⟧) * (((D : ℚ[X]) : ℚ⟦X⟧) * F) := by ring
      _ = ((((1 - Polynomial.X) ^ 4 : ℚ[X])) : ℚ⟦X⟧) * (((1 - Polynomial.X ^ 4 : ℚ[X])) : ℚ⟦X⟧) := by
            rw [e1]
      _ = ((((1 - Polynomial.X^4) * (1 - Polynomial.X)^4 : ℚ[X])) : ℚ⟦X⟧) := by push_cast; ring
  have hdeg : D.natDegree + S.natDegree = 8 := by
    rw [← Polynomial.natDegree_mul hD0 hS0, hDS]
    have hp1 : (1 - Polynomial.X^4 : ℚ[X]) ≠ 0 := by
      intro h
      have hc : (1 - Polynomial.X^4 : ℚ[X]).coeff 0 = 0 := by rw [h]; simp
      simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
    have hp2 : ((1 - Polynomial.X)^4 : ℚ[X]) ≠ 0 := by
      intro h
      have hc : ((1 - Polynomial.X)^4 : ℚ[X]).coeff 0 = 0 := by rw [h]; simp
      rw [h4] at hc
      simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
    rw [Polynomial.natDegree_mul hp1 hp2]
    have e1 : (1 - Polynomial.X^4 : ℚ[X]).natDegree = 4 := by compute_degree!
    have e2 : ((1 - Polynomial.X)^4 : ℚ[X]).natDegree = 4 := by compute_degree!
    rw [e1, e2]
  have hD6 : 6 ≤ D.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [d6]; norm_num)
  have hS2 : 2 ≤ S.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [s2]; norm_num)
  have hDdeg : D.natDegree = 6 := by omega
  have hSdeg : S.natDegree = 2 := by omega
  have hprod : (D * S).coeff (D * S).natDegree = D.coeff D.natDegree * S.coeff S.natDegree := by
    rw [show (D * S).coeff (D * S).natDegree = (D * S).leadingCoeff from rfl,
      show D.coeff D.natDegree = D.leadingCoeff from rfl,
      show S.coeff S.natDegree = S.leadingCoeff from rfl,
      Polynomial.leadingCoeff_mul]
  have hleft : (D * S).coeff (D * S).natDegree = -18 := by
    rw [hprod, hDdeg, hSdeg, d6, s2]
    norm_num
  have hp1 : (1 - Polynomial.X^4 : ℚ[X]) ≠ 0 := by
    intro h
    have hc : (1 - Polynomial.X^4 : ℚ[X]).coeff 0 = 0 := by rw [h]; simp
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
  have hp2 : ((1 - Polynomial.X)^4 : ℚ[X]) ≠ 0 := by
    intro h
    have hc : ((1 - Polynomial.X)^4 : ℚ[X]).coeff 0 = 0 := by rw [h]; simp
    rw [h4] at hc
    simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
  have hright : ((1 - Polynomial.X^4) * (1 - Polynomial.X)^4 : ℚ[X]).coeff 8 = -1 := by
    rw [show ((1 - Polynomial.X^4) * (1 - Polynomial.X)^4 : ℚ[X]) =
      1 - 4 * Polynomial.X + 6 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 5
        - 6 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 7 - Polynomial.X ^ 8 from by ring]
    simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hfinal : (D * S).coeff (D * S).natDegree = -1 := by
    have h8 : (D * S).natDegree = 8 := by rw [Polynomial.natDegree_mul hD0 hS0]; exact hdeg
    rw [h8, hDS]
    exact hright
  rw [hleft] at hfinal
  norm_num at hfinal

end OMA.P_oeis_a185726

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) :=
  OMA.P_oeis_a185726.disproof
