import OMAStatements.S_oeis_a160474

namespace OMA.A160474Proof

open Polynomial OMA.S_oeis_a160474

theorem rationalLcm_positive {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    0 < rationalLcm x y := by
  have hxnum : x.num.natAbs ≠ 0 := by simpa using (Rat.num_pos.mpr hx).ne'
  have hynum : y.num.natAbs ≠ 0 := by simpa using (Rat.num_pos.mpr hy).ne'
  unfold rationalLcm
  apply div_pos
  · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero
      (mul_ne_zero hxnum (Rat.den_ne_zero y))
      (mul_ne_zero hynum (Rat.den_ne_zero x))))
  · exact mul_pos (Nat.cast_pos.mpr x.den_pos) (Nat.cast_pos.mpr y.den_pos)

theorem rowDenominator_positive (r : ℕ) : 0 < rowDenominator r := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num [rowDenominator]
  | one =>
    change 0 < ((constantInput 1).den : ℚ)
    exact Nat.cast_pos.mpr (Rat.den_pos _)
  | more r _ ih =>
    rw [rowDenominator]
    exact rationalLcm_positive (mul_pos ih (by positivity))
      (Nat.cast_pos.mpr (Rat.den_pos _))

theorem zl_step (r : ℕ) (hr : 1 ≤ r) :
    zl (r + 2) = rowDenominator (r + 1) / rowDenominator r * stepScale (r + 1) := by
  have hprev : r + 2 - 1 = r + 1 := by omega
  have hprev' : r + 1 - 1 = r := by omega
  have hexp : 2 * (r + 2) - 3 = (2 * (r + 1) - 3) + 2 := by omega
  have hfact : 2 * (r + 2) - 1 = (2 * (r + 1) - 1) + 1 + 1 := by omega
  have hfactor : 2 * (r + 1) - 1 + 1 = 2 * (r + 1) := by omega
  have hfac : ((2 * (r + 2) - 1).factorial : ℚ) =
      (2 * ((r + 1 : ℕ) : ℚ) + 1) * (2 * ((r + 1 : ℕ) : ℚ)) *
        ((2 * (r + 1) - 1).factorial : ℚ) := by
    rw [hfact, Nat.factorial_succ, Nat.factorial_succ, hfactor]
    push_cast
    ring
  have hd := (rowDenominator_positive r).ne'
  have hf : (0 : ℚ) < ((2 * (r + 1) - 1).factorial : ℚ) := by positivity
  have hp : (0 : ℚ) < (2 : ℚ) ^ (2 * (r + 1) - 3) := by positivity
  have hq : (0 : ℚ) < ((r + 1 : ℕ) : ℚ) := by positivity
  have hb : (0 : ℚ) < 2 * ((r + 1 : ℕ) : ℚ) + 1 := by positivity
  rw [zl, hprev, a160476, a160476, hprev, hprev', hexp, pow_add, hfac, stepScale]
  field_simp [hd, hf.ne', hp.ne', hq.ne', hb.ne']

theorem zetaPolynomial_step (r : ℕ) :
    zetaPolynomial (r + 1) = C (rowDenominator (r + 1) * constantInput (r + 1)) +
      C (rowDenominator (r + 1) / rowDenominator r * stepScale (r + 1)) *
        ((X - C (((r + 1 : ℕ) : ℚ) ^ 2)) * zetaPolynomial r) := by
  let factor (k : ℕ) : ℚ[X] := C (stepScale k) * (X - C ((k : ℚ) ^ 2))
  let summand (s j : ℕ) : ℚ[X] := C (constantInput j) * ∏ k ∈ Finset.Ioc j s, factor k
  have hsum : (∑ j ∈ Finset.Icc 1 (r + 1), summand (r + 1) j) =
      C (constantInput (r + 1)) + factor (r + 1) * ∑ j ∈ Finset.Icc 1 r, summand r j := by
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (show 1 ≤ r + 1 by omega),
      Finset.sum_insert (show r + 1 ∉ Finset.Icc 1 r by simp)]
    have hlast : summand (r + 1) (r + 1) = C (constantInput (r + 1)) := by
      simp [summand]
    rw [hlast, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjr := (Finset.mem_Icc.mp hj).2
    have hend : r + 1 ∉ Finset.Ioc j r := by simp
    simp only [summand]
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hjr, Finset.prod_insert hend]
    ac_rfl
  have hscale :
      C (rowDenominator (r + 1) / rowDenominator r * stepScale (r + 1)) *
        C (rowDenominator r) = C (rowDenominator (r + 1)) * C (stepScale (r + 1)) := by
    rw [← map_mul, ← map_mul]
    congr 1
    have hd := (rowDenominator_positive r).ne'
    field_simp [hd]
  change C (rowDenominator (r + 1)) * (∑ j ∈ Finset.Icc 1 (r + 1), summand (r + 1) j) =
      C (rowDenominator (r + 1) * constantInput (r + 1)) +
        C (rowDenominator (r + 1) / rowDenominator r * stepScale (r + 1)) *
          ((X - C (((r + 1 : ℕ) : ℚ) ^ 2)) *
            (C (rowDenominator r) * ∑ j ∈ Finset.Icc 1 r, summand r j))
  rw [hsum, mul_add, ← map_mul C (rowDenominator (r + 1)) (constantInput (r + 1))]
  congr 1
  dsimp only [factor]
  linear_combination -(X - C (((r + 1 : ℕ) : ℚ) ^ 2)) *
    (∑ j ∈ Finset.Icc 1 r, summand r j) * hscale

end OMA.A160474Proof

open Polynomial OMA.S_oeis_a160474 OMA.A160474Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a160474.main := by
  intro n m hn hm
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = a + 2 := ⟨m - 2, by omega⟩
  have hn0 : r + 2 - 1 - 1 = r := by omega
  have hn1 : r + 2 - 1 = r + 1 := by omega
  have hm0 : a + 2 - 1 - 1 = a := by omega
  have hm1 : a + 2 - 1 = a + 1 := by omega
  rw [zl_step r (by omega)]
  unfold zeta
  rw [hn0, hn1, hm0, hm1, zetaPolynomial_step,
    coeff_add, coeff_C_succ, zero_add, coeff_C_mul, coeff_X_sub_C_mul]
