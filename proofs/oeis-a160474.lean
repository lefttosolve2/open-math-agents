import OMAStatements.S_oeis_a160474
import Mathlib

namespace OMA.X_oeis_a160474
open OMA.S_oeis_a160474 Polynomial

noncomputable def S (r : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.Icc 1 r, C (constantInput j) * ∏ k ∈ Finset.Ioc j r,
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))

lemma zp (r : ℕ) : zetaPolynomial r = C (rowDenominator r) * S r := rfl

lemma S_succ (r : ℕ) : S (r + 1) =
    C (stepScale (r + 1)) * (X - C (((r + 1 : ℕ) : ℚ) ^ 2)) * S r + C (constantInput (r + 1)) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]
  simp only [Finset.Ioc_self, Finset.prod_empty, mul_one]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
  rw [Finset.prod_Ioc_succ_top hjr]
  ring

lemma rl_pos {x y : ℚ} (hx : 0 < x) (hy : 0 < y) : 0 < rationalLcm x y := by
  unfold rationalLcm
  apply div_pos
  · have h1 : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne'
    have h2 : 0 < y.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hy).ne'
    exact_mod_cast Nat.lcm_pos (Nat.mul_pos h1 y.den_pos) (Nat.mul_pos h2 x.den_pos)
  · have := x.den_pos
    have := y.den_pos
    positivity

theorem rd_pos : ∀ r, 0 < rowDenominator r
  | 0 => by simp [rowDenominator]
  | 1 => by
      simp only [rowDenominator]
      exact_mod_cast (constantInput 1).den_pos
  | r + 2 => by
      rw [rowDenominator]
      apply rl_pos
      · exact mul_pos (rd_pos (r + 1)) (by positivity)
      · exact_mod_cast (constantInput (r + 2)).den_pos

lemma key (s : ℕ) : zl (s + 3) * rowDenominator (s + 1) =
    rowDenominator (s + 2) * stepScale (s + 2) := by
  have hA : a160476 (s + 3) =
      rowDenominator (s + 2) * 2 ^ (2 * s + 3) / (3 * ((2 * s + 5).factorial : ℚ)) := by
    simp only [a160476, show s + 3 - 1 = s + 2 by omega, show 2 * (s + 3) - 3 = 2 * s + 3 by omega,
      show 2 * (s + 3) - 1 = 2 * s + 5 by omega]
  have hB : a160476 (s + 2) =
      rowDenominator (s + 1) * 2 ^ (2 * s + 1) / (3 * ((2 * s + 3).factorial : ℚ)) := by
    simp only [a160476, show s + 2 - 1 = s + 1 by omega, show 2 * (s + 2) - 3 = 2 * s + 1 by omega,
      show 2 * (s + 2) - 1 = 2 * s + 3 by omega]
  have hF : ((2 * s + 5).factorial : ℚ) = (2 * s + 5) * (2 * s + 4) * ((2 * s + 3).factorial : ℚ) := by
    rw [show 2 * s + 5 = (2 * s + 3) + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hD := (rd_pos (s + 1)).ne'
  have hF3 : ((2 * s + 3).factorial : ℚ) ≠ 0 := by positivity
  unfold zl
  rw [show s + 3 - 1 = s + 2 by omega, hA, hB, hF]
  unfold stepScale
  push_cast
  field_simp
  ring

end OMA.X_oeis_a160474

open OMA.X_oeis_a160474 OMA.S_oeis_a160474 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a160474.main := by
  intro n m hn hm
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 3 := ⟨n - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  show (zetaPolynomial (s + 2)).coeff (j + 1) = zl (s + 3) *
    ((zetaPolynomial (s + 1)).coeff j - ((s + 2 : ℕ) : ℚ) ^ 2 * (zetaPolynomial (s + 1)).coeff (j + 1))
  rw [zp, zp, S_succ, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_add, coeff_C,
    if_neg (by omega), mul_assoc, coeff_C_mul, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
  have k := key s
  push_cast at k ⊢
  linear_combination ((S (s + 1)).coeff j - ((s : ℚ) + 2) ^ 2 * (S (s + 1)).coeff (j + 1)) * k.symm
