import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1
-- Credit: @adammcarter

/-!
# The degree-8 polynomial 1 + b x^3 + x^4 + x^8 (0 < b < 1) has no admissible cofactor

Reverse both factors: the product of the reversals is the reversal of the product, so it still
has only 0/1 coefficients. The reversed factor is 1 + x^4 + b x^5 + x^8 and the reversed
cofactor has nonnegative coefficients t n with t 0 = 1 (the cofactor is monic). Coefficient n of
the reversed product is t n + t (n - 4) + b t (n - 5) + t (n - 8), and it is 0 or 1:

* t 4 = 0, t 1 = 0, t 5 = 1 - b, t 3 = t 8 = 0, t 9 = b;
* t 2 = t 6 = 0 and t 10 = 1 - b + b^2 (coefficient 10 has the positive part b t 5);
* t 7 = t 11 = 0 and t 15 = 1 - b t 10 (coefficient 15); t 13 = 0;
* t 12 = t 16 = 0 and t 20 = 1 - b t 15 (coefficient 20); t 17 = 1 - b, t 21 = b;
* coefficient 25 is then t 25 + 1 + b t 20 > 1, a contradiction.
-/

open Polynomial

namespace MO339137Quad

lemma quad_core {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (hq0 : q 0 = 1) (hA : ∀ n, n < 4 → q n = 0 ∨ q n = 1)
    (h4 : q 4 + q 0 = 0 ∨ q 4 + q 0 = 1)
    (hB : ∀ n, n < 3 → q (n + 5) + q (n + 1) + b * q n = 0 ∨ q (n + 5) + q (n + 1) + b * q n = 1)
    (hC : ∀ n, q (n + 8) + q (n + 4) + b * q (n + 3) + q n = 0 ∨
      q (n + 8) + q (n + 4) + b * q (n + 3) + q n = 1) : False := by
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 < w ∧ w = 1 - b := ⟨1 - b, by linarith, rfl⟩
  have v4 : q 4 = 0 := by rw [hq0] at h4; rcases h4 with h | h <;> linarith [hq 4]
  have e5 : q 5 + q 1 + b * q 0 = 0 ∨ q 5 + q 1 + b * q 0 = 1 := hB 0 (by norm_num)
  have v1 : q 1 = 0 := by
    rcases hA 1 (by norm_num) with h | h
    · exact h
    · exfalso; rw [h, hq0] at e5; rcases e5 with e | e <;> linarith [hq 5]
  have v5 : q 5 = 1 - b := by rw [v1, hq0] at e5; rcases e5 with e | e <;> linarith [hq 5]
  have e8 : q 8 + q 4 + b * q 3 + q 0 = 0 ∨ q 8 + q 4 + b * q 3 + q 0 = 1 := hC 0
  have h3n := mul_nonneg hb0.le (hq 3)
  have v8 : q 8 = 0 := by rw [v4, hq0] at e8; rcases e8 with e | e <;> linarith [hq 8]
  have hbq3 : b * q 3 = 0 := by rw [v4, hq0] at e8; rcases e8 with e | e <;> linarith [hq 8]
  have v3 : q 3 = 0 := (mul_eq_zero.mp hbq3).resolve_left hb0.ne'
  have e9 : q 9 + q 5 + b * q 4 + q 1 = 0 ∨ q 9 + q 5 + b * q 4 + q 1 = 1 := hC 1
  have v9 : q 9 = b := by rw [v5, v4, v1] at e9; rcases e9 with e | e <;> linarith [hq 9]
  -- coefficients 6 and 10
  have e6 : q 6 + q 2 + b * q 1 = 0 ∨ q 6 + q 2 + b * q 1 = 1 := hB 1 (by norm_num)
  have e10 : q 10 + q 6 + b * q 5 + q 2 = 0 ∨ q 10 + q 6 + b * q 5 + q 2 = 1 := hC 2
  rw [v1, mul_zero, add_zero] at e6
  have p5 : 0 < b * (1 - b) := mul_pos hb0 (by linarith)
  rw [v5] at e10
  have s62 : q 6 + q 2 = 0 := by
    rcases e6 with h | h
    · exact h
    · exfalso; rcases e10 with e | e <;> linarith [hq 10]
  have v6 : q 6 = 0 := by linarith [hq 6, hq 2]
  have v2 : q 2 = 0 := by linarith [hq 6, hq 2]
  have v10 : q 10 = w + b ^ 2 := by
    rw [v6, v2, hw] at *; rcases e10 with e | e <;> nlinarith [hq 10]
  have c10 : 0 < q 10 := by rw [v10]; positivity
  -- coefficients 7, 11 and 15
  have e7 : q 7 + q 3 + b * q 2 = 0 ∨ q 7 + q 3 + b * q 2 = 1 := hB 2 (by norm_num)
  rw [v3, v2, mul_zero, add_zero, add_zero] at e7
  have e11 : q 11 + q 7 + b * q 6 + q 3 = 0 ∨ q 11 + q 7 + b * q 6 + q 3 = 1 := hC 3
  rw [v6, v3, mul_zero, add_zero, add_zero] at e11
  have e15 : q 15 + q 11 + b * q 10 + q 7 = 0 ∨ q 15 + q 11 + b * q 10 + q 7 = 1 := hC 7
  have p10 : 0 < b * q 10 := mul_pos hb0 c10
  have s117 : q 11 + q 7 = 0 := by
    rcases e11 with h | h
    · exact h
    · exfalso; rcases e15 with e | e <;> linarith [hq 15]
  have v7 : q 7 = 0 := by linarith [hq 11, hq 7]
  have v11 : q 11 = 0 := by linarith [hq 11, hq 7]
  have v15 : q 15 = w + b ^ 2 * w := by
    have h : q 15 = 1 - b * q 10 := by
      rw [v11, v7] at e15; rcases e15 with e | e <;> linarith [hq 15]
    rw [h, v10, hw]; ring
  have c15 : 0 < q 15 := by rw [v15]; positivity
  -- coefficient 13
  have e13 : q 13 + q 9 + b * q 8 + q 5 = 0 ∨ q 13 + q 9 + b * q 8 + q 5 = 1 := hC 5
  have v13 : q 13 = 0 := by
    rw [v9, v8, v5] at e13; rcases e13 with e | e <;> linarith [hq 13]
  -- coefficients 12, 16 and 20
  have e12 : q 12 + q 8 + b * q 7 + q 4 = 0 ∨ q 12 + q 8 + b * q 7 + q 4 = 1 := hC 4
  rw [v8, v7, v4, mul_zero, add_zero, add_zero, add_zero] at e12
  have e16 : q 16 + q 12 + b * q 11 + q 8 = 0 ∨ q 16 + q 12 + b * q 11 + q 8 = 1 := hC 8
  rw [v11, v8, mul_zero, add_zero, add_zero] at e16
  have e20 : q 20 + q 16 + b * q 15 + q 12 = 0 ∨ q 20 + q 16 + b * q 15 + q 12 = 1 := hC 12
  have p15 : 0 < b * q 15 := mul_pos hb0 c15
  have s1612 : q 16 + q 12 = 0 := by
    rcases e16 with h | h
    · exact h
    · exfalso; rcases e20 with e | e <;> linarith [hq 20]
  have v16 : q 16 = 0 := by linarith [hq 16, hq 12]
  have v12 : q 12 = 0 := by linarith [hq 16, hq 12]
  have v20 : q 20 = w + b ^ 2 * w + b ^ 4 := by
    have h : q 20 = 1 - b * q 15 := by
      rw [v16, v12] at e20; rcases e20 with e | e <;> linarith [hq 20]
    rw [h, v15, hw]; ring
  have c20 : 0 < q 20 := by rw [v20]; positivity
  -- coefficients 17, 21 and 25
  have e17 : q 17 + q 13 + b * q 12 + q 9 = 0 ∨ q 17 + q 13 + b * q 12 + q 9 = 1 := hC 9
  have v17 : q 17 = 1 - b := by
    rw [v13, v12, v9] at e17; rcases e17 with e | e <;> linarith [hq 17]
  have e21 : q 21 + q 17 + b * q 16 + q 13 = 0 ∨ q 21 + q 17 + b * q 16 + q 13 = 1 := hC 13
  have v21 : q 21 = b := by
    rw [v17, v16, v13] at e21; rcases e21 with e | e <;> linarith [hq 21]
  have e25 : q 25 + q 21 + b * q 20 + q 17 = 0 ∨ q 25 + q 21 + b * q 20 + q 17 = 1 := hC 17
  have p20 : 0 < b * q 20 := mul_pos hb0 c20
  rw [v21, v17] at e25
  rcases e25 with e | e <;> linarith [hq 25]

end MO339137Quad

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro b hb0 hb1 Q hQm hq hq0 _ hR _
  rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff] at hR
  have hdeg : (1 + C b * X ^ 3 + X ^ 4 + X ^ 8 : ℝ[X]).natDegree = 8 := by compute_degree!
  have hrevP : (1 + C b * X ^ 3 + X ^ 4 + X ^ 8 : ℝ[X]).reverse =
      1 + X ^ 4 + C b * X ^ 5 + X ^ 8 := by
    rw [reverse, hdeg]
    simp only [reflect_add, reflect_one, reflect_C_mul_X_pow, reflect_monomial]
    rw [revAt_le (by norm_num : 3 ≤ 8), revAt_le (by norm_num : 4 ≤ 8),
      revAt_le (by norm_num : 8 ≤ 8)]
    norm_num
    ring
  have hT0 : Q.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, hQm.leadingCoeff]
  have hT : ∀ n, 0 ≤ Q.reverse.coeff n := by intro n; rw [coeff_reverse]; exact hq _
  have hRr : ∀ n, ((1 + X ^ 4 + C b * X ^ 5 + X ^ 8) * Q.reverse).coeff n = 0 ∨
      ((1 + X ^ 4 + C b * X ^ 5 + X ^ 8) * Q.reverse).coeff n = 1 := by
    intro n
    rw [← hrevP, ← reverse_mul_of_domain, coeff_reverse]
    exact hR _
  have hcf : ∀ n, ((1 + X ^ 4 + C b * X ^ 5 + X ^ 8) * Q.reverse).coeff n =
      Q.reverse.coeff n + (if 4 ≤ n then Q.reverse.coeff (n - 4) else 0) +
        (if 5 ≤ n then b * Q.reverse.coeff (n - 5) else 0) +
        (if 8 ≤ n then Q.reverse.coeff (n - 8) else 0) := by
    intro n
    simp [add_mul, mul_assoc, coeff_X_pow_mul']
  apply MO339137Quad.quad_core hb0 hb1 Q.reverse.coeff hT hT0
  · intro n hn
    have h := hRr n
    rw [hcf] at h
    interval_cases n <;> simpa using h
  · have h := hRr 4
    rw [hcf] at h
    simpa using h
  · intro n hn
    have h := hRr (n + 5)
    rw [hcf, if_pos (show 4 ≤ n + 5 by omega), if_pos (show 5 ≤ n + 5 by omega),
      if_neg (show ¬ (8 ≤ n + 5) by omega), Nat.add_sub_cancel, add_zero,
      show n + 5 - 4 = n + 1 by omega] at h
    exact h
  · intro n
    have h := hRr (n + 8)
    rw [hcf, if_pos (show 4 ≤ n + 8 by omega), if_pos (show 5 ≤ n + 8 by omega),
      if_pos (show 8 ≤ n + 8 by omega), Nat.add_sub_cancel, show n + 8 - 4 = n + 4 by omega,
      show n + 8 - 5 = n + 3 by omega] at h
    exact h
