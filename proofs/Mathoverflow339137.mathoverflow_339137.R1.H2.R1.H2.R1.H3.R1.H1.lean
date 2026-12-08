import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1
-- Credit: @adammcarter

/-!
# The degree-8 trinomial 1 + b x^3 + x^8 (0 < b < 1) has no admissible cofactor

Write q n for the coefficients of Q. The coefficient n of the product is
q n + b q (n - 3) + q (n - 8), and it is 0 or 1. With q nonnegative and q 0 = 1 this alone is
contradictory (no use of monicity, degree or the internal zero):

* coefficient 8 gives q 5 = q 8 = 0, then coefficient 5 gives q 2 = 0;
* q 3 = 1 - b, q 6 = 1 - b + b^2, q 11 = b, q 14 = b - 2 b^2, so b is at most 1/2;
* for n = 1, 4, 7, 10, 13, 16 the coefficient q n is 0 or 1, and coefficient n + 8 together with
  q (n + 5) > 0 rules out q n = 1;
* after that every coefficient up to 42 is forced (one of the two lower terms is certified
  positive on (0, 1/2] by a Bernstein form in b and 1 - 2b), and coefficient 43 would be
  b q 40 + q 35 + q 43 > 1.
-/

open Polynomial

namespace MO339137Tri

lemma kill3 {b x y z : ℝ} (hb : 0 < b) (hz : 0 ≤ z) (hy : 0 < y) (hx : x = 0 ∨ x = 1)
    (h : z + b * y + x = 0 ∨ z + b * y + x = 1) : x = 0 := by
  rcases hx with hx | hx
  · exact hx
  · exfalso
    have := mul_pos hb hy
    rcases h with h | h <;> linarith

set_option maxHeartbeats 4000000 in
lemma tri_core {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (hq0 : q 0 = 1) (hA : ∀ n, n < 3 → q n = 0 ∨ q n = 1)
    (hB : ∀ n, n < 5 → q (n + 3) + b * q n = 0 ∨ q (n + 3) + b * q n = 1)
    (hC : ∀ n, q (n + 8) + b * q (n + 5) + q n = 0 ∨ q (n + 8) + b * q (n + 5) + q n = 1) :
    False := by
  have v0 : q 0 = 1 := hq0
  have e8 : q 8 + b * q 5 + q 0 = 0 ∨ q 8 + b * q 5 + q 0 = 1 := hC 0
  have h5n := mul_nonneg hb0.le (hq 5)
  have v8 : q 8 = 0 := by rw [v0] at e8; rcases e8 with h | h <;> linarith [hq 8]
  have hbq5 : b * q 5 = 0 := by rw [v0] at e8; rcases e8 with h | h <;> linarith [hq 8]
  have v5 : q 5 = 0 := (mul_eq_zero.mp hbq5).resolve_left hb0.ne'
  have v2 : q 2 = 0 := by
    have e5 : q 5 + b * q 2 = 0 ∨ q 5 + b * q 2 = 1 := hB 2 (by norm_num)
    rcases hA 2 (by norm_num) with h | h
    · exact h
    · rw [v5, h] at e5; rcases e5 with e | e <;> linarith
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 < w ∧ w = 1 - b := ⟨1 - b, by linarith, rfl⟩
  have c0 : 0 < q 0 := by
    rw [v0]
    norm_num
  have v3 : q 3 = 1 - b := by
    have e : q 3 + b * q 0 = 0 ∨ q 3 + b * q 0 = 1 := hB 0 (by norm_num)
    have hs : 0 < b * q 0 := mul_pos hb0 c0
    have h : q 3 = 1 - (b * q 0) := by rcases e with e | e <;> linarith [hq 3]
    rw [h, v0]; ring
  have c3 : 0 < q 3 := by
    rw [v3]
    rw [show 1 - b = w by subst w; ring]
    positivity
  have v6 : q 6 = b^2 - b + 1 := by
    have e : q 6 + b * q 3 = 0 ∨ q 6 + b * q 3 = 1 := hB 3 (by norm_num)
    have hs : 0 < b * q 3 := mul_pos hb0 c3
    have h : q 6 = 1 - (b * q 3) := by rcases e with e | e <;> linarith [hq 6]
    rw [h, v3]; ring
  have v11 : q 11 = b := by
    have e : q 11 + b * q 8 + q 3 = 0 ∨ q 11 + b * q 8 + q 3 = 1 := hC 3
    have hs : 0 < b * q 8 + q 3 := by linarith [mul_nonneg hb0.le (hq 8), c3]
    have h : q 11 = 1 - (b * q 8 + q 3) := by rcases e with e | e <;> linarith [hq 11]
    rw [h, v8, v3]; ring
  have c11 : 0 < q 11 := by
    rw [v11]
    positivity
  have v14 : q 14 = -2*b^2 + b := by
    have e : q 14 + b * q 11 + q 6 = 0 ∨ q 14 + b * q 11 + q 6 = 1 := hC 6
    have hs : 0 < b * q 11 + q 6 := by linarith [mul_pos hb0 c11, hq 6]
    have h : q 14 = 1 - (b * q 11 + q 6) := by rcases e with e | e <;> linarith [hq 14]
    rw [h, v11, v6]; ring
  have hhalf : 0 ≤ 1 - 2 * b := by
    have h14 := hq 14
    rw [v14] at h14
    by_contra hc
    push Not at hc
    nlinarith
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ u = 1 - 2 * b := ⟨1 - 2 * b, hhalf, rfl⟩
  have z1 : q 1 = 0 ∨ q 1 = 1 := hA 1 (by norm_num)
  have c6 : 0 < q 6 := by
    rw [v6]
    rw [show b^2 - b + 1 = u ^ 2 + 3 * b * u + 3 * b ^ 2 by subst u; ring]
    positivity
  have v1 : q 1 = 0 := by
    have e : q 9 + b * q 6 + q 1 = 0 ∨ q 9 + b * q 6 + q 1 = 1 := hC 1
    exact kill3 hb0 (hq 9) c6 z1 e
  have v9 : q 9 = -b^3 + b^2 - b + 1 := by
    have e : q 9 + b * q 6 + q 1 = 0 ∨ q 9 + b * q 6 + q 1 = 1 := hC 1
    have hs : 0 < b * q 6 + q 1 := by linarith [mul_pos hb0 c6, hq 1]
    have h : q 9 = 1 - (b * q 6 + q 1) := by rcases e with e | e <;> linarith [hq 9]
    rw [h, v6, v1]; ring
  have z4 : q 4 = 0 ∨ q 4 = 1 := by
    have e : q 4 + b * q 1 = 0 ∨ q 4 + b * q 1 = 1 := hB 1 (by norm_num)
    rw [v1, mul_zero, add_zero] at e; exact e
  have c9 : 0 < q 9 := by
    rw [v9]
    rw [show -b^3 + b^2 - b + 1 = u ^ 3 + 5 * b * u ^ 2 + 9 * b ^ 2 * u + 5 * b ^ 3 by subst u; ring]
    positivity
  have v4 : q 4 = 0 := by
    have e : q 12 + b * q 9 + q 4 = 0 ∨ q 12 + b * q 9 + q 4 = 1 := hC 4
    exact kill3 hb0 (hq 12) c9 z4 e
  have v12 : q 12 = b^4 - b^3 + b^2 - b + 1 := by
    have e : q 12 + b * q 9 + q 4 = 0 ∨ q 12 + b * q 9 + q 4 = 1 := hC 4
    have hs : 0 < b * q 9 + q 4 := by linarith [mul_pos hb0 c9, hq 4]
    have h : q 12 = 1 - (b * q 9 + q 4) := by rcases e with e | e <;> linarith [hq 12]
    rw [h, v9, v4]; ring
  have z7 : q 7 = 0 ∨ q 7 = 1 := by
    have e : q 7 + b * q 4 = 0 ∨ q 7 + b * q 4 = 1 := hB 4 (by norm_num)
    rw [v4, mul_zero, add_zero] at e; exact e
  have c12 : 0 < q 12 := by
    rw [v12]
    rw [show b^4 - b^3 + b^2 - b + 1 = u ^ 4 + 7 * b * u ^ 3 + 19 * b ^ 2 * u ^ 2 + 23 * b ^ 3 * u + 11 * b ^ 4 by subst u; ring]
    positivity
  have v7 : q 7 = 0 := by
    have e : q 15 + b * q 12 + q 7 = 0 ∨ q 15 + b * q 12 + q 7 = 1 := hC 7
    exact kill3 hb0 (hq 15) c12 z7 e
  have v15 : q 15 = -b^5 + b^4 - b^3 + b^2 - b + 1 := by
    have e : q 15 + b * q 12 + q 7 = 0 ∨ q 15 + b * q 12 + q 7 = 1 := hC 7
    have hs : 0 < b * q 12 + q 7 := by linarith [mul_pos hb0 c12, hq 7]
    have h : q 15 = 1 - (b * q 12 + q 7) := by rcases e with e | e <;> linarith [hq 15]
    rw [h, v12, v7]; ring
  have z10 : q 10 = 0 ∨ q 10 = 1 := by
    have e : q 10 + b * q 7 + q 2 = 0 ∨ q 10 + b * q 7 + q 2 = 1 := hC 2
    rw [v7, v2, mul_zero, add_zero, add_zero] at e; exact e
  have c15 : 0 < q 15 := by
    rw [v15]
    rw [show -b^5 + b^4 - b^3 + b^2 - b + 1 = u ^ 5 + 9 * b * u ^ 4 + 33 * b ^ 2 * u ^ 3 + 61 * b ^ 3 * u ^ 2 + 57 * b ^ 4 * u + 21 * b ^ 5 by subst u; ring]
    positivity
  have v10 : q 10 = 0 := by
    have e : q 18 + b * q 15 + q 10 = 0 ∨ q 18 + b * q 15 + q 10 = 1 := hC 10
    exact kill3 hb0 (hq 18) c15 z10 e
  have v18 : q 18 = b^6 - b^5 + b^4 - b^3 + b^2 - b + 1 := by
    have e : q 18 + b * q 15 + q 10 = 0 ∨ q 18 + b * q 15 + q 10 = 1 := hC 10
    have hs : 0 < b * q 15 + q 10 := by linarith [mul_pos hb0 c15, hq 10]
    have h : q 18 = 1 - (b * q 15 + q 10) := by rcases e with e | e <;> linarith [hq 18]
    rw [h, v15, v10]; ring
  have z13 : q 13 = 0 ∨ q 13 = 1 := by
    have e : q 13 + b * q 10 + q 5 = 0 ∨ q 13 + b * q 10 + q 5 = 1 := hC 5
    rw [v10, v5, mul_zero, add_zero, add_zero] at e; exact e
  have c18 : 0 < q 18 := by
    rw [v18]
    rw [show b^6 - b^5 + b^4 - b^3 + b^2 - b + 1 = u ^ 6 + 11 * b * u ^ 5 + 51 * b ^ 2 * u ^ 4 + 127 * b ^ 3 * u ^ 3 + 179 * b ^ 4 * u ^ 2 + 135 * b ^ 5 * u + 43 * b ^ 6 by subst u; ring]
    positivity
  have v13 : q 13 = 0 := by
    have e : q 21 + b * q 18 + q 13 = 0 ∨ q 21 + b * q 18 + q 13 = 1 := hC 13
    exact kill3 hb0 (hq 21) c18 z13 e
  have v21 : q 21 = -b^7 + b^6 - b^5 + b^4 - b^3 + b^2 - b + 1 := by
    have e : q 21 + b * q 18 + q 13 = 0 ∨ q 21 + b * q 18 + q 13 = 1 := hC 13
    have hs : 0 < b * q 18 + q 13 := by linarith [mul_pos hb0 c18, hq 13]
    have h : q 21 = 1 - (b * q 18 + q 13) := by rcases e with e | e <;> linarith [hq 21]
    rw [h, v18, v13]; ring
  have z16 : q 16 = 0 ∨ q 16 = 1 := by
    have e : q 16 + b * q 13 + q 8 = 0 ∨ q 16 + b * q 13 + q 8 = 1 := hC 8
    rw [v13, v8, mul_zero, add_zero, add_zero] at e; exact e
  have c21 : 0 < q 21 := by
    rw [v21]
    rw [show -b^7 + b^6 - b^5 + b^4 - b^3 + b^2 - b + 1 = u ^ 7 + 13 * b * u ^ 6 + 73 * b ^ 2 * u ^ 5 + 229 * b ^ 3 * u ^ 4 + 433 * b ^ 4 * u ^ 3 + 493 * b ^ 5 * u ^ 2 + 313 * b ^ 6 * u + 85 * b ^ 7 by subst u; ring]
    positivity
  have v16 : q 16 = 0 := by
    have e : q 24 + b * q 21 + q 16 = 0 ∨ q 24 + b * q 21 + q 16 = 1 := hC 16
    exact kill3 hb0 (hq 24) c21 z16 e
  have v24 : q 24 = b^8 - b^7 + b^6 - b^5 + b^4 - b^3 + b^2 - b + 1 := by
    have e : q 24 + b * q 21 + q 16 = 0 ∨ q 24 + b * q 21 + q 16 = 1 := hC 16
    have hs : 0 < b * q 21 + q 16 := by linarith [mul_pos hb0 c21, hq 16]
    have h : q 24 = 1 - (b * q 21 + q 16) := by rcases e with e | e <;> linarith [hq 24]
    rw [h, v21, v16]; ring
  have v17 : q 17 = 3*b^3 - 2*b^2 + b := by
    have e : q 17 + b * q 14 + q 9 = 0 ∨ q 17 + b * q 14 + q 9 = 1 := hC 9
    have hs : 0 < b * q 14 + q 9 := by linarith [mul_nonneg hb0.le (hq 14), c9]
    have h : q 17 = 1 - (b * q 14 + q 9) := by rcases e with e | e <;> linarith [hq 17]
    rw [h, v14, v9]; ring
  have v19 : q 19 = 1 - b := by
    have e : q 19 + b * q 16 + q 11 = 0 ∨ q 19 + b * q 16 + q 11 = 1 := hC 11
    have hs : 0 < b * q 16 + q 11 := by linarith [mul_nonneg hb0.le (hq 16), c11]
    have h : q 19 = 1 - (b * q 16 + q 11) := by rcases e with e | e <;> linarith [hq 19]
    rw [h, v16, v11]; ring
  have c17 : 0 < q 17 := by
    rw [v17]
    rw [show 3*b^3 - 2*b^2 + b = b * u ^ 2 + 2 * b ^ 2 * u + 3 * b ^ 3 by subst u; ring]
    positivity
  have v20 : q 20 = -4*b^4 + 3*b^3 - 2*b^2 + b := by
    have e : q 20 + b * q 17 + q 12 = 0 ∨ q 20 + b * q 17 + q 12 = 1 := hC 12
    have hs : 0 < b * q 17 + q 12 := by linarith [mul_pos hb0 c17, hq 12]
    have h : q 20 = 1 - (b * q 17 + q 12) := by rcases e with e | e <;> linarith [hq 20]
    rw [h, v17, v12]; ring
  have c19 : 0 < q 19 := by
    rw [v19]
    rw [show 1 - b = u + b by subst u; ring]
    positivity
  have v22 : q 22 = 3*b^2 - 2*b + 1 := by
    have e : q 22 + b * q 19 + q 14 = 0 ∨ q 22 + b * q 19 + q 14 = 1 := hC 14
    have hs : 0 < b * q 19 + q 14 := by linarith [mul_pos hb0 c19, hq 14]
    have h : q 22 = 1 - (b * q 19 + q 14) := by rcases e with e | e <;> linarith [hq 22]
    rw [h, v19, v14]; ring
  have c20 : 0 < q 20 := by
    rw [v20]
    rw [show -4*b^4 + 3*b^3 - 2*b^2 + b = b * u ^ 3 + 4 * b ^ 2 * u ^ 2 + 7 * b ^ 3 * u + 2 * b ^ 4 by subst u; ring]
    positivity
  have v23 : q 23 = 5*b^5 - 4*b^4 + 3*b^3 - 2*b^2 + b := by
    have e : q 23 + b * q 20 + q 15 = 0 ∨ q 23 + b * q 20 + q 15 = 1 := hC 15
    have hs : 0 < b * q 20 + q 15 := by linarith [mul_pos hb0 c20, hq 15]
    have h : q 23 = 1 - (b * q 20 + q 15) := by rcases e with e | e <;> linarith [hq 23]
    rw [h, v20, v15]; ring
  have c22 : 0 < q 22 := by
    rw [v22]
    rw [show 3*b^2 - 2*b + 1 = u ^ 2 + 2 * b * u + 3 * b ^ 2 by subst u; ring]
    positivity
  have v25 : q 25 = -6*b^3 + 4*b^2 - 2*b + 1 := by
    have e : q 25 + b * q 22 + q 17 = 0 ∨ q 25 + b * q 22 + q 17 = 1 := hC 17
    have hs : 0 < b * q 22 + q 17 := by linarith [mul_pos hb0 c22, hq 17]
    have h : q 25 = 1 - (b * q 22 + q 17) := by rcases e with e | e <;> linarith [hq 25]
    rw [h, v22, v17]; ring
  have c23 : 0 < q 23 := by
    rw [v23]
    rw [show 5*b^5 - 4*b^4 + 3*b^3 - 2*b^2 + b = b * u ^ 4 + 6 * b ^ 2 * u ^ 3 + 15 * b ^ 3 * u ^ 2 + 16 * b ^ 4 * u + 9 * b ^ 5 by subst u; ring]
    positivity
  have v26 : q 26 = -6*b^6 + 5*b^5 - 4*b^4 + 3*b^3 - 2*b^2 + b := by
    have e : q 26 + b * q 23 + q 18 = 0 ∨ q 26 + b * q 23 + q 18 = 1 := hC 18
    have hs : 0 < b * q 23 + q 18 := by linarith [mul_pos hb0 c23, hq 18]
    have h : q 26 = 1 - (b * q 23 + q 18) := by rcases e with e | e <;> linarith [hq 26]
    rw [h, v23, v18]; ring
  have v27 : q 27 = -b^9 + b^8 - b^7 + b^6 - b^5 + b^4 - b^3 + b^2 := by
    have e : q 27 + b * q 24 + q 19 = 0 ∨ q 27 + b * q 24 + q 19 = 1 := hC 19
    have hs : 0 < b * q 24 + q 19 := by linarith [mul_nonneg hb0.le (hq 24), c19]
    have h : q 27 = 1 - (b * q 24 + q 19) := by rcases e with e | e <;> linarith [hq 27]
    rw [h, v24, v19]; ring
  have c25 : 0 < q 25 := by
    rw [v25]
    rw [show -6*b^3 + 4*b^2 - 2*b + 1 = u ^ 3 + 4 * b * u ^ 2 + 8 * b ^ 2 * u + 2 * b ^ 3 by subst u; ring]
    positivity
  have v28 : q 28 = 10*b^4 - 7*b^3 + 4*b^2 - 2*b + 1 := by
    have e : q 28 + b * q 25 + q 20 = 0 ∨ q 28 + b * q 25 + q 20 = 1 := hC 20
    have hs : 0 < b * q 25 + q 20 := by linarith [mul_pos hb0 c25, hq 20]
    have h : q 28 = 1 - (b * q 25 + q 20) := by rcases e with e | e <;> linarith [hq 28]
    rw [h, v25, v20]; ring
  have c26 : 0 < q 26 := by
    rw [v26]
    rw [show -6*b^6 + 5*b^5 - 4*b^4 + 3*b^3 - 2*b^2 + b = b * u ^ 5 + 8 * b ^ 2 * u ^ 4 + 27 * b ^ 3 * u ^ 3 + 46 * b ^ 4 * u ^ 2 + 41 * b ^ 5 * u + 12 * b ^ 6 by subst u; ring]
    positivity
  have v29 : q 29 = 7*b^7 - 6*b^6 + 5*b^5 - 4*b^4 + 3*b^3 - 2*b^2 + b := by
    have e : q 29 + b * q 26 + q 21 = 0 ∨ q 29 + b * q 26 + q 21 = 1 := hC 21
    have hs : 0 < b * q 26 + q 21 := by linarith [mul_pos hb0 c26, hq 21]
    have h : q 29 = 1 - (b * q 26 + q 21) := by rcases e with e | e <;> linarith [hq 29]
    rw [h, v26, v21]; ring
  have v30 : q 30 = b^10 - b^9 + b^8 - b^7 + b^6 - b^5 + b^4 - b^3 - 3*b^2 + 2*b := by
    have e : q 30 + b * q 27 + q 22 = 0 ∨ q 30 + b * q 27 + q 22 = 1 := hC 22
    have hs : 0 < b * q 27 + q 22 := by linarith [mul_nonneg hb0.le (hq 27), c22]
    have h : q 30 = 1 - (b * q 27 + q 22) := by rcases e with e | e <;> linarith [hq 30]
    rw [h, v27, v22]; ring
  have c28 : 0 < q 28 := by
    rw [v28]
    rw [show 10*b^4 - 7*b^3 + 4*b^2 - 2*b + 1 = u ^ 4 + 6 * b * u ^ 3 + 16 * b ^ 2 * u ^ 2 + 17 * b ^ 3 * u + 12 * b ^ 4 by subst u; ring]
    positivity
  have v31 : q 31 = -15*b^5 + 11*b^4 - 7*b^3 + 4*b^2 - 2*b + 1 := by
    have e : q 31 + b * q 28 + q 23 = 0 ∨ q 31 + b * q 28 + q 23 = 1 := hC 23
    have hs : 0 < b * q 28 + q 23 := by linarith [mul_pos hb0 c28, hq 23]
    have h : q 31 = 1 - (b * q 28 + q 23) := by rcases e with e | e <;> linarith [hq 31]
    rw [h, v28, v23]; ring
  have c24 : 0 < q 24 := by
    rw [v24]
    rw [show b^8 - b^7 + b^6 - b^5 + b^4 - b^3 + b^2 - b + 1 = u ^ 8 + 15 * b * u ^ 7 + 99 * b ^ 2 * u ^ 6 + 375 * b ^ 3 * u ^ 5 + 891 * b ^ 4 * u ^ 4 + 1359 * b ^ 5 * u ^ 3 + 1299 * b ^ 6 * u ^ 2 + 711 * b ^ 7 * u + 171 * b ^ 8 by subst u; ring]
    positivity
  have v32 : q 32 = -8*b^8 + 7*b^7 - 6*b^6 + 5*b^5 - 4*b^4 + 3*b^3 - 2*b^2 + b := by
    have e : q 32 + b * q 29 + q 24 = 0 ∨ q 32 + b * q 29 + q 24 = 1 := hC 24
    have hs : 0 < b * q 29 + q 24 := by linarith [mul_nonneg hb0.le (hq 29), c24]
    have h : q 32 = 1 - (b * q 29 + q 24) := by rcases e with e | e <;> linarith [hq 32]
    rw [h, v29, v24]; ring
  have v33 : q 33 = -b^11 + b^10 - b^9 + b^8 - b^7 + b^6 - b^5 + b^4 + 9*b^3 - 6*b^2 + 2*b := by
    have e : q 33 + b * q 30 + q 25 = 0 ∨ q 33 + b * q 30 + q 25 = 1 := hC 25
    have hs : 0 < b * q 30 + q 25 := by linarith [mul_nonneg hb0.le (hq 30), c25]
    have h : q 33 = 1 - (b * q 30 + q 25) := by rcases e with e | e <;> linarith [hq 33]
    rw [h, v30, v25]; ring
  have c31 : 0 < q 31 := by
    rw [v31]
    rw [show -15*b^5 + 11*b^4 - 7*b^3 + 4*b^2 - 2*b + 1 = u ^ 5 + 8 * b * u ^ 4 + 28 * b ^ 2 * u ^ 3 + 49 * b ^ 3 * u ^ 2 + 47 * b ^ 4 * u + 11 * b ^ 5 by subst u; ring]
    positivity
  have v34 : q 34 = 21*b^6 - 16*b^5 + 11*b^4 - 7*b^3 + 4*b^2 - 2*b + 1 := by
    have e : q 34 + b * q 31 + q 26 = 0 ∨ q 34 + b * q 31 + q 26 = 1 := hC 26
    have hs : 0 < b * q 31 + q 26 := by linarith [mul_pos hb0 c31, hq 26]
    have h : q 34 = 1 - (b * q 31 + q 26) := by rcases e with e | e <;> linarith [hq 34]
    rw [h, v31, v26]; ring
  have c27 : 0 < q 27 := by
    rw [v27]
    rw [show -b^9 + b^8 - b^7 + b^6 - b^5 + b^4 - b^3 + b^2 = b ^ 2 * u ^ 7 + 13 * b ^ 3 * u ^ 6 + 73 * b ^ 4 * u ^ 5 + 229 * b ^ 5 * u ^ 4 + 433 * b ^ 6 * u ^ 3 + 493 * b ^ 7 * u ^ 2 + 313 * b ^ 8 * u + 85 * b ^ 9 by subst u; ring]
    positivity
  have v35 : q 35 = 9*b^9 - 8*b^8 + 7*b^7 - 6*b^6 + 5*b^5 - 4*b^4 + 3*b^3 - 2*b^2 + 1 := by
    have e : q 35 + b * q 32 + q 27 = 0 ∨ q 35 + b * q 32 + q 27 = 1 := hC 27
    have hs : 0 < b * q 32 + q 27 := by linarith [mul_nonneg hb0.le (hq 32), c27]
    have h : q 35 = 1 - (b * q 32 + q 27) := by rcases e with e | e <;> linarith [hq 35]
    rw [h, v32, v27]; ring
  have v36 : q 36 = b^12 - b^11 + b^10 - b^9 + b^8 - b^7 + b^6 - b^5 - 19*b^4 + 13*b^3 - 6*b^2 + 2*b := by
    have e : q 36 + b * q 33 + q 28 = 0 ∨ q 36 + b * q 33 + q 28 = 1 := hC 28
    have hs : 0 < b * q 33 + q 28 := by linarith [mul_nonneg hb0.le (hq 33), c28]
    have h : q 36 = 1 - (b * q 33 + q 28) := by rcases e with e | e <;> linarith [hq 36]
    rw [h, v33, v28]; ring
  have c29 : 0 < q 29 := by
    rw [v29]
    rw [show 7*b^7 - 6*b^6 + 5*b^5 - 4*b^4 + 3*b^3 - 2*b^2 + b = b * u ^ 6 + 10 * b ^ 2 * u ^ 5 + 43 * b ^ 3 * u ^ 4 + 100 * b ^ 4 * u ^ 3 + 133 * b ^ 5 * u ^ 2 + 94 * b ^ 6 * u + 31 * b ^ 7 by subst u; ring]
    positivity
  have v37 : q 37 = -28*b^7 + 22*b^6 - 16*b^5 + 11*b^4 - 7*b^3 + 4*b^2 - 2*b + 1 := by
    have e : q 37 + b * q 34 + q 29 = 0 ∨ q 37 + b * q 34 + q 29 = 1 := hC 29
    have hs : 0 < b * q 34 + q 29 := by linarith [mul_nonneg hb0.le (hq 34), c29]
    have h : q 37 = 1 - (b * q 34 + q 29) := by rcases e with e | e <;> linarith [hq 37]
    rw [h, v34, v29]; ring
  have c30 : 0 < q 30 := by
    rw [v30]
    rw [show b^10 - b^9 + b^8 - b^7 + b^6 - b^5 + b^4 - b^3 - 3*b^2 + 2*b = 2 * b * u ^ 9 + 33 * b ^ 2 * u ^ 8 + 239 * b ^ 3 * u ^ 7 + 995 * b ^ 4 * u ^ 6 + 2615 * b ^ 5 * u ^ 5 + 4475 * b ^ 6 * u ^ 4 + 4943 * b ^ 7 * u ^ 3 + 3347 * b ^ 8 * u ^ 2 + 1223 * b ^ 9 * u + 171 * b ^ 10 by subst u; ring]
    positivity
  have v38 : q 38 = -10*b^10 + 9*b^9 - 8*b^8 + 7*b^7 - 6*b^6 + 5*b^5 - 4*b^4 + 3*b^3 + 3*b^2 - 3*b + 1 := by
    have e : q 38 + b * q 35 + q 30 = 0 ∨ q 38 + b * q 35 + q 30 = 1 := hC 30
    have hs : 0 < b * q 35 + q 30 := by linarith [mul_nonneg hb0.le (hq 35), c30]
    have h : q 38 = 1 - (b * q 35 + q 30) := by rcases e with e | e <;> linarith [hq 38]
    rw [h, v35, v30]; ring
  have v39 : q 39 = -b^13 + b^12 - b^11 + b^10 - b^9 + b^8 - b^7 + b^6 + 34*b^5 - 24*b^4 + 13*b^3 - 6*b^2 + 2*b := by
    have e : q 39 + b * q 36 + q 31 = 0 ∨ q 39 + b * q 36 + q 31 = 1 := hC 31
    have hs : 0 < b * q 36 + q 31 := by linarith [mul_nonneg hb0.le (hq 36), c31]
    have h : q 39 = 1 - (b * q 36 + q 31) := by rcases e with e | e <;> linarith [hq 39]
    rw [h, v36, v31]; ring
  have c32 : 0 < q 32 := by
    rw [v32]
    rw [show -8*b^8 + 7*b^7 - 6*b^6 + 5*b^5 - 4*b^4 + 3*b^3 - 2*b^2 + b = b * u ^ 7 + 12 * b ^ 2 * u ^ 6 + 63 * b ^ 3 * u ^ 5 + 186 * b ^ 4 * u ^ 4 + 333 * b ^ 5 * u ^ 3 + 360 * b ^ 6 * u ^ 2 + 219 * b ^ 7 * u + 54 * b ^ 8 by subst u; ring]
    positivity
  have v40 : q 40 = 36*b^8 - 29*b^7 + 22*b^6 - 16*b^5 + 11*b^4 - 7*b^3 + 4*b^2 - 2*b + 1 := by
    have e : q 40 + b * q 37 + q 32 = 0 ∨ q 40 + b * q 37 + q 32 = 1 := hC 32
    have hs : 0 < b * q 37 + q 32 := by linarith [mul_nonneg hb0.le (hq 37), c32]
    have h : q 40 = 1 - (b * q 37 + q 32) := by rcases e with e | e <;> linarith [hq 40]
    rw [h, v37, v32]; ring
  have c33 : 0 < q 33 := by
    rw [v33]
    rw [show -b^11 + b^10 - b^9 + b^8 - b^7 + b^6 - b^5 + b^4 + 9*b^3 - 6*b^2 + 2*b = 2 * b * u ^ 10 + 34 * b ^ 2 * u ^ 9 + 261 * b ^ 3 * u ^ 8 + 1201 * b ^ 4 * u ^ 7 + 3709 * b ^ 5 * u ^ 6 + 8137 * b ^ 6 * u ^ 5 + 12997 * b ^ 7 * u ^ 4 + 15025 * b ^ 8 * u ^ 3 + 12013 * b ^ 9 * u ^ 2 + 5945 * b ^ 10 * u + 1365 * b ^ 11 by subst u; ring]
    positivity
  have v41 : q 41 = 11*b^11 - 10*b^10 + 9*b^9 - 8*b^8 + 7*b^7 - 6*b^6 + 5*b^5 - 4*b^4 - 12*b^3 + 9*b^2 - 3*b + 1 := by
    have e : q 41 + b * q 38 + q 33 = 0 ∨ q 41 + b * q 38 + q 33 = 1 := hC 33
    have hs : 0 < b * q 38 + q 33 := by linarith [mul_nonneg hb0.le (hq 38), c33]
    have h : q 41 = 1 - (b * q 38 + q 33) := by rcases e with e | e <;> linarith [hq 41]
    rw [h, v38, v33]; ring
  have c34 : 0 < q 34 := by
    rw [v34]
    rw [show 21*b^6 - 16*b^5 + 11*b^4 - 7*b^3 + 4*b^2 - 2*b + 1 = u ^ 6 + 10 * b * u ^ 5 + 44 * b ^ 2 * u ^ 4 + 105 * b ^ 3 * u ^ 3 + 145 * b ^ 4 * u ^ 2 + 104 * b ^ 5 * u + 41 * b ^ 6 by subst u; ring]
    positivity
  have v42 : q 42 = b^14 - b^13 + b^12 - b^11 + b^10 - b^9 + b^8 - b^7 - 55*b^6 + 40*b^5 - 24*b^4 + 13*b^3 - 6*b^2 + 2*b := by
    have e : q 42 + b * q 39 + q 34 = 0 ∨ q 42 + b * q 39 + q 34 = 1 := hC 34
    have hs : 0 < b * q 39 + q 34 := by linarith [mul_nonneg hb0.le (hq 39), c34]
    have h : q 42 = 1 - (b * q 39 + q 34) := by rcases e with e | e <;> linarith [hq 42]
    rw [h, v39, v34]; ring
  have hfin : 1 < b * q 40 + q 35 := by
    rw [v40, v35]
    have hp : 0 < 45*b^9 - 37*b^8 + 29*b^7 - 22*b^6 + 16*b^5 - 11*b^4 + 7*b^3 - 4*b^2 + b := by
      rw [show 45*b^9 - 37*b^8 + 29*b^7 - 22*b^6 + 16*b^5 - 11*b^4 + 7*b^3 - 4*b^2 + b = b * u ^ 8 + 12 * b ^ 2 * u ^ 7 + 63 * b ^ 3 * u ^ 6 + 185 * b ^ 4 * u ^ 5 + 326 * b ^ 5 * u ^ 4 + 338 * b ^ 6 * u ^ 3 + 185 * b ^ 7 * u ^ 2 + 23 * b ^ 8 * u + 7 * b ^ 9 by subst u; ring]
      positivity
    linarith
  have e : q 43 + b * q 40 + q 35 = 0 ∨ q 43 + b * q 40 + q 35 = 1 := hC 35
  rcases e with e | e <;> linarith [hq 43]

end MO339137Tri

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro b hb0 hb1 Q _ hq hq0 _ hR _
  rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff] at hR
  have hcf : ∀ n, ((1 + C b * X ^ 3 + X ^ 8) * Q).coeff n =
      Q.coeff n + (if 3 ≤ n then b * Q.coeff (n - 3) else 0) +
        (if 8 ≤ n then Q.coeff (n - 8) else 0) := by
    intro n
    simp [add_mul, mul_assoc, coeff_X_pow_mul']
  apply MO339137Tri.tri_core hb0 hb1 Q.coeff hq hq0
  · intro n hn
    have h := hR n
    rw [hcf] at h
    interval_cases n <;> simpa using h
  · intro n hn
    have h := hR (n + 3)
    rw [hcf, if_pos (show 3 ≤ n + 3 by omega), if_neg (show ¬ (8 ≤ n + 3) by omega),
      Nat.add_sub_cancel, add_zero] at h
    exact h
  · intro n
    have h := hR (n + 8)
    rw [hcf, if_pos (show 3 ≤ n + 8 by omega), if_pos (show 8 ≤ n + 8 by omega),
      Nat.add_sub_cancel, show n + 8 - 3 = n + 5 by omega] at h
    exact h
