import OMAStatements.S_mo_431657
import Mathlib

/-!
Take k = l = 2, n = 5 with value x y = (1 - x0 y1)^2 + (1 - x1 y0)^2 + (x1 y1)^2.
This value is never zero (x1 y1 = 0 contradicts x0 y1 = 1 or x1 y0 = 1), but with
u = v = (1/w, w) it equals w^4, which can be made smaller than any positive number.
-/

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_431657.main := by
  refine ⟨2, 2, 5, ![!![0, 1; 0, 0], !![0, 0; 1, 0], !![0, 0; 0, 1], 0, 0],
    ![1, 1, 0, 0, 0], by norm_num, ?_⟩
  rintro ⟨x, y, h⟩
  have val : ∀ u v : Fin 2 → ℝ,
      ∑ i, ((![1, 1, 0, 0, 0] : Fin 5 → ℝ) i -
        u ⬝ᵥ ((![!![0, 1; 0, 0], !![0, 0; 1, 0], !![0, 0; 0, 1], 0, 0] :
          Fin 5 → Matrix (Fin 2) (Fin 2) ℝ) i *ᵥ v)) ^ 2 =
        (1 - u 0 * v 1) ^ 2 + (1 - u 1 * v 0) ^ 2 + (u 1 * v 1) ^ 2 := by
    intro u v
    simp [Fin.sum_univ_succ, Matrix.mulVec, dotProduct]
    ring
  set V := (1 - x 0 * y 1) ^ 2 + (1 - x 1 * y 0) ^ 2 + (x 1 * y 1) ^ 2 with hVdef
  have hV : 0 < V := by
    by_contra hc
    have hc' := not_lt.mp hc
    have h1 : (1 - x 0 * y 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0 * y 1), sq_nonneg (1 - x 1 * y 0), sq_nonneg (x 1 * y 1)]
    have h2 : (1 - x 1 * y 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0 * y 1), sq_nonneg (1 - x 1 * y 0), sq_nonneg (x 1 * y 1)]
    have h3 : (x 1 * y 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0 * y 1), sq_nonneg (1 - x 1 * y 0), sq_nonneg (x 1 * y 1)]
    have e1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    have e2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    have e3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
    rcases mul_eq_zero.mp e3 with h0 | h0
    · rw [h0] at e2
      norm_num at e2
    · rw [h0] at e1
      norm_num at e1
  set w := V / (V + 1) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w < 1 := by rw [hw, div_lt_one (by linarith)]; linarith
  have hwV : w < V := by
    rw [hw, div_lt_iff₀ (by linarith)]
    nlinarith
  have key := h ![1 / w, w] ![1 / w, w]
  rw [val, val] at key
  have hne : w ≠ 0 := hw0.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key
  rw [one_div_mul_cancel hne, mul_one_div_cancel hne] at key
  rw [← hVdef] at key
  have hww : w * w < w := by nlinarith
  nlinarith [mul_pos hw0 hw0]
