import OMAStatements.S_oeis_a160474

/-!
The recurrence holds for structural reasons. Splitting off the summand `j = r` gives
`ZETA(r) = (p(r) / p(r - 1)) * s(r) * (X - r²) * ZETA(r - 1) + p(r) * Zc(r)` with
`s(r) = stepScale r`, and the constant summand does not affect the coefficients with `m ≥ 2`.
The multiplier `zl n` simplifies to `p(r) * s(r) / p(r - 1)`; this uses `p(r - 1) ≠ 0`,
which holds because every `rowDenominator` value is positive.
Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_oeis_a160474

open Polynomial OMA.S_oeis_a160474

theorem rationalLcm_pos (x y : ℚ) (hx : 0 < x) (hy : 0 < y) : 0 < rationalLcm x y := by
  unfold rationalLcm
  have h1 : 0 < x.num.natAbs * y.den :=
    Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne') y.den_pos
  have h2 : 0 < y.num.natAbs * x.den :=
    Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hy).ne') x.den_pos
  have h3 : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have h4 : (0 : ℚ) < y.den := by exact_mod_cast y.den_pos
  apply div_pos
  · exact_mod_cast Nat.lcm_pos h1 h2
  · exact mul_pos h3 h4

theorem rowDenominator_pos : ∀ r, 0 < rowDenominator r
  | 0 => by simp [rowDenominator]
  | 1 => by
      simp only [rowDenominator]
      exact_mod_cast (constantInput 1).den_pos
  | r + 2 => by
      simp only [rowDenominator]
      apply rationalLcm_pos
      · have h := rowDenominator_pos (r + 1)
        have h' : (0 : ℚ) < ((r : ℚ) + 2) * (2 * r + 5) / 2 := by positivity
        exact mul_pos h h'
      · exact_mod_cast (constantInput (r + 2)).den_pos

/-- The inner sum of `zetaPolynomial`. -/
noncomputable def psum (r : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.Icc 1 r, C (constantInput j) * ∏ k ∈ Finset.Ioc j r,
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))

theorem zetaPolynomial_eq (r : ℕ) : zetaPolynomial r = C (rowDenominator r) * psum r := rfl

theorem psum_succ (s : ℕ) : psum (s + 1) =
    C (stepScale (s + 1)) * (X - C (((s + 1 : ℕ) : ℚ) ^ 2)) * psum s +
      C (constantInput (s + 1)) := by
  unfold psum
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1), Finset.Ioc_self, Finset.prod_empty,
    mul_one]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [Finset.prod_Ioc_succ_top hj.2]
  ring

theorem coeff_succ (s m : ℕ) : (zetaPolynomial (s + 1)).coeff (m + 1) =
    rowDenominator (s + 1) * stepScale (s + 1) *
      ((psum s).coeff m - ((s + 1 : ℕ) : ℚ) ^ 2 * (psum s).coeff (m + 1)) := by
  rw [zetaPolynomial_eq, psum_succ]
  have e : C (stepScale (s + 1)) * (X - C (((s + 1 : ℕ) : ℚ) ^ 2)) * psum s =
      C (stepScale (s + 1)) * (X * psum s) -
        C (stepScale (s + 1) * ((s + 1 : ℕ) : ℚ) ^ 2) * psum s := by
    rw [C_mul]; ring
  rw [e]
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_mul, coeff_C_succ]
  ring

theorem zl_eq (t : ℕ) :
    zl (t + 3) = rowDenominator (t + 1 + 1) * stepScale (t + 1 + 1) / rowDenominator (t + 1) := by
  have h1 := rowDenominator_pos (t + 1)
  have h2 := rowDenominator_pos (t + 1 + 1)
  have f : ((2 * t + 5).factorial : ℚ) = (2 * t + 5) * (2 * t + 4) * (2 * t + 3).factorial := by
    rw [show 2 * t + 5 = (2 * t + 3) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have h3 : (0 : ℚ) < (2 * t + 3).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold zl a160476 stepScale
  rw [show t + 3 - 1 - 1 = t + 1 by omega, show 2 * (t + 3 - 1) - 3 = 2 * t + 1 by omega,
    show 2 * (t + 3 - 1) - 1 = 2 * t + 3 by omega, show t + 3 - 1 = t + 1 + 1 by omega,
    show 2 * (t + 3) - 3 = 2 * t + 3 by omega, show 2 * (t + 3) - 1 = 2 * t + 5 by omega, f]
  push_cast
  field_simp
  ring

end OMA.P_oeis_a160474

open Polynomial OMA.S_oeis_a160474 OMA.P_oeis_a160474 in
theorem OMA.solution : type_of% @OMA.S_oeis_a160474.main := by
  intro n m hn hm
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1 := rowDenominator_pos (t + 1)
  have hc := coeff_succ (t + 1) k
  unfold zeta
  rw [show t + 3 - 1 - 1 = t + 1 by omega, show k + 2 - 1 - 1 = k by omega,
    show t + 3 - 1 = t + 1 + 1 by omega, show k + 2 - 1 = k + 1 by omega, hc, zl_eq t,
    zetaPolynomial_eq (t + 1), coeff_C_mul, coeff_C_mul]
  field_simp
