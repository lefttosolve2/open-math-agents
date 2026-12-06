import OMAStatements.S_oeis_a160474
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a160474.main := by
  have hrlcm : ∀ x y : ℚ, x ≠ 0 → y ≠ 0 → OMA.S_oeis_a160474.rationalLcm x y ≠ 0 := by
    intro x y hx hy
    unfold OMA.S_oeis_a160474.rationalLcm
    have h1 : x.num.natAbs * y.den ≠ 0 :=
      Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)) y.den_nz
    have h2 : y.num.natAbs * x.den ≠ 0 :=
      Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy)) x.den_nz
    have h3 := Nat.lcm_ne_zero h1 h2
    have h4 : (x.den : ℚ) * y.den ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr x.den_nz) (Nat.cast_ne_zero.mpr y.den_nz)
    exact div_ne_zero (by exact_mod_cast h3) h4
  have hrow : ∀ r, OMA.S_oeis_a160474.rowDenominator r ≠ 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      match r, ih with
      | 0, _ => simp [OMA.S_oeis_a160474.rowDenominator]
      | 1, _ =>
        rw [OMA.S_oeis_a160474.rowDenominator]
        exact Nat.cast_ne_zero.mpr (Rat.den_nz _)
      | r + 2, ih =>
        rw [OMA.S_oeis_a160474.rowDenominator]
        apply hrlcm
        · have h5 := ih (r+1) (by omega)
          have h6 : ((r:ℚ) + 2) * (2 * r + 5) / 2 ≠ 0 := by positivity
          exact mul_ne_zero h5 h6
        · exact Nat.cast_ne_zero.mpr (Rat.den_nz _)
  have hS : ∀ r, (∑ j ∈ Finset.Icc 1 (r+1), C (OMA.S_oeis_a160474.constantInput j) *
        ∏ k ∈ Finset.Ioc j (r+1), (C (OMA.S_oeis_a160474.stepScale k) * (X - C ((k : ℚ) ^ 2)))) =
      C (OMA.S_oeis_a160474.stepScale (r+1)) * (X - C (((r+1 : ℕ) : ℚ) ^ 2)) *
        (∑ j ∈ Finset.Icc 1 r, C (OMA.S_oeis_a160474.constantInput j) *
          ∏ k ∈ Finset.Ioc j r, (C (OMA.S_oeis_a160474.stepScale k) * (X - C ((k : ℚ) ^ 2))))
        + C (OMA.S_oeis_a160474.constantInput (r+1)) := by
    intro r
    rw [Finset.sum_Icc_succ_top (by omega), Finset.Ioc_self, Finset.prod_empty, mul_one]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.prod_Ioc_succ_top (by simp at hj; omega)]
    ring
  have hcoef : ∀ (s c d : ℚ) (P : ℚ[X]) (i : ℕ),
      coeff (C s * (X - C c) * P + C d) (i+1) = s * (coeff P i - c * coeff P (i+1)) := by
    intro s c d P i
    have : C s * (X - C c) * P + C d = C s * (X * P) - C (s * c) * P + C d := by
      rw [C_mul]; ring
    rw [this, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_C]
    simp; ring
  intro n m hn hm
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n-3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m-2, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : j + 2 - 1 = j + 1 := by omega
  have e3 : k + 2 - 1 = k + 1 := by omega
  have e4 : j + 1 - 1 = j := by omega
  simp only [OMA.S_oeis_a160474.zeta, OMA.S_oeis_a160474.zetaPolynomial, e1, e2, e3, e4]
  rw [hS (k+1), coeff_C_mul, coeff_C_mul, coeff_C_mul, hcoef]
  have f1 : 2 * (k + 3) - 3 = 2 * k + 3 := by omega
  have f2 : 2 * (k + 3) - 1 = 2 * k + 5 := by omega
  have f3 : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
  have f4 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have f5 : (2 * k + 5).factorial = (2 * k + 5) * ((2 * k + 4) * (2 * k + 3).factorial) := by
    rw [show 2 * k + 5 = (2 * k + 3) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  simp only [OMA.S_oeis_a160474.zl, OMA.S_oeis_a160474.a160476, e1, e3, f1, f2, f3, f4, f5,
    OMA.S_oeis_a160474.stepScale]
  have hr1 := hrow (k + 1)
  have hr2 := hrow (k + 2)
  have hf : ((2 * k + 3).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
