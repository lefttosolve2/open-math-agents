import OMAStatements.S_arxiv_1911_03942

open Polynomial MeasureTheory
open OMA.S_arxiv_1911_03942

private theorem integrableMonomial (d : ℕ) :
    Integrable (fun x : ℝ => x ^ d * Real.exp (-2 * x ^ 2)) := by
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num) (s := (d : ℝ))
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg d)))

private theorem normalizedMoment (d : ℕ) :
    √(2 / Real.pi) * (∫ x : ℝ, x ^ d * Real.exp (-2 * x ^ 2)) = gaussianMoment d := by
  let f (x : ℝ) := x ^ d * Real.exp (-2 * x ^ 2)
  have split : (∫ x, f x) = (∫ x in Set.Ioi 0, f x) + ∫ x in Set.Ioi 0, f (-x) := by
    rw [integral_comp_neg_Ioi, neg_zero, ← Set.compl_Ioi]
    exact (integral_add_compl measurableSet_Ioi (integrableMonomial d)).symm
  change √(2 / Real.pi) * (∫ x, f x) = _
  rw [split]
  by_cases even : Even d
  · have symmetry : (fun x => f (-x)) = f := by
      funext x
      simp only [f, even.neg_pow, neg_sq]
    rw [symmetry, ← two_mul, show (∫ x in Set.Ioi 0, f x) =
        (2 : ℝ) ^ (-((d : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((d : ℝ) + 1) / 2) by
      simpa only [Real.rpow_natCast, Real.rpow_two, f] using
        (integral_rpow_mul_exp_neg_mul_rpow (b := 2) (p := 2) (q := d)
          (by norm_num) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg d)) (by norm_num))]
    obtain ⟨j, rfl⟩ := even
    have parity : Even (j + j) := ⟨j, rfl⟩
    have half : ((↑(j + j) : ℝ) + 1) / 2 = (j : ℝ) + 1 / 2 := by push_cast; ring
    have castHalf : (j + j) / 2 = j := by omega
    have twoPos : (0 : ℝ) < 2 := by norm_num
    have sqrtPi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have sqrtTwo : 0 < √(2 : ℝ) := Real.sqrt_pos.2 twoPos
    simp only [gaussianMoment, if_pos parity, castHalf, neg_div, half,
      Real.Gamma_nat_add_half]
    rw [Real.rpow_neg twoPos.le, Real.rpow_add twoPos, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, Real.sqrt_div twoPos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      ← pow_mul, pow_mul, two_mul j]
    field_simp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  · have odd := Nat.not_even_iff_odd.mp even
    have symmetry : (fun x => f (-x)) = fun x => -f x := by
      funext x
      simp only [f, odd.neg_pow, neg_sq, neg_mul]
    rw [symmetry, integral_neg, add_neg_cancel, mul_zero, gaussianMoment, if_neg even]

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03942.main := by
  intro n m l k
  dsimp only
  generalize physicistsHermite n * physicistsHermite m * physicistsHermite l *
    physicistsHermite k = p
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum p.support (fun d _ =>
    (integrableMonomial d).const_mul (p.coeff d)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_const_mul, mul_left_comm, normalizedMoment]
