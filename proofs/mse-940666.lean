import OMAStatements.S_mse_940666
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_940666.main := by
  intro f
  constructor
  · intro h
    have h0 : f 0 = 0 := by
      have := h 0 0
      rw [add_zero, sub_zero] at this
      linarith
    have hn : ∀ x : ℚ, ∀ n : ℕ, f (n * x) = n ^ 2 * f x ∧ f ((n + 1) * x) = (n + 1) ^ 2 * f x := by
      intro x n
      induction n with
      | zero => simp [h0]
      | succ k ih =>
        push_cast
        refine ⟨ih.2, ?_⟩
        have := h ((k + 1) * x) x
        rw [show ((k : ℚ) + 1) * x + x = ((k : ℚ) + 1 + 1) * x by ring,
          show ((k : ℚ) + 1) * x - x = (k : ℚ) * x by ring, ih.1, ih.2] at this
        linarith
    have heven : ∀ y : ℚ, f (-y) = f y := by
      intro y
      have := h 0 y
      rw [zero_add, zero_sub, h0] at this
      linarith
    refine ⟨f 1, fun q => ?_⟩
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hp : f (q.num : ℚ) = (q.num : ℚ) ^ 2 * f 1 := by
      rcases Int.natAbs_eq q.num with h' | h'
      · rw [h']
        push_cast
        simpa using (hn 1 q.num.natAbs).1
      · rw [h']
        push_cast
        rw [heven]
        first | simpa using (hn 1 q.num.natAbs).1 | (rw [neg_sq]; simpa using (hn 1 q.num.natAbs).1)
    have hdq : f ((q.den : ℚ) * q) = (q.den : ℚ) ^ 2 * f q := (hn q q.den).1
    have e : (q.den : ℚ) * q = q.num := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num q
    rw [e, hp] at hdq
    have hq2 : (q.num : ℚ) = q * q.den := by rw [← e, mul_comm]
    rw [hq2] at hdq
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination -hdq
  · rintro ⟨c, hc⟩ x y
    rw [hc, hc, hc, hc]
    ring
