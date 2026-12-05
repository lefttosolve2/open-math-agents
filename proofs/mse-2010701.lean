import OMAStatements.S_mse_2010701
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2010701.main := by
  have half : ∀ t : ℝ, t * (1 - t) = 1 / 4 → t = 1 / 2 := by
    intro t ht
    have h : (t - 1 / 2) ^ 2 = 0 := by linarith
    have := (pow_eq_zero_iff two_ne_zero).mp h
    linarith
  have core : ∀ a b c : ℕ, 0 < a → 0 < c → ∀ x y : ℝ, x ≠ y → 0 < x → x < 1 → 0 < y → y < 1 → (a : ℝ) * x ^ 2 - b * x + c = 0 → (a : ℝ) * y ^ 2 - b * y + c = 0 → 5 ≤ a ∧ 5 ≤ b := by
    intro a b c ha hc x y hxy hx0 hx1 hy0 hy1 ex ey
    have hA : (0 : ℝ) < a := by exact_mod_cast ha
    have hsum : (a : ℝ) * (x + y) = b := by
      have h := sub_ne_zero.mpr hxy
      apply mul_left_cancel₀ h
      linear_combination ex - ey
    have hprod : (a : ℝ) * (x * y) = c := by linear_combination -ex + x * hsum
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hQ : (a : ℝ) - b + c = a * ((1 - x) * (1 - y)) := by linear_combination hsum - hprod
    have hQpos : (0 : ℝ) < (a : ℝ) - b + c := by
      rw [hQ]
      exact mul_pos hA (mul_pos (by linarith) (by linarith))
    have hz : (0 : ℤ) < (a : ℤ) - b + c := by exact_mod_cast hQpos
    have hz1 : (1 : ℤ) ≤ (a : ℤ) - b + c := hz
    have hd : (1 : ℝ) ≤ (a : ℝ) - b + c := by exact_mod_cast hz1
    have key : (a : ℝ) ^ 2 * (x * (1 - x) * (y * (1 - y))) = c * ((a : ℝ) - b + c) := by
      linear_combination ((a : ℝ) * ((1 - x) * (1 - y))) * hprod - (c : ℝ) * hQ
    have hge : 1 ≤ (a : ℝ) ^ 2 * (x * (1 - x) * (y * (1 - y))) := by
      rw [key]
      have := mul_le_mul hc1 hd (by norm_num) (by linarith)
      linarith
    have p1 : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
    have p2 : 0 < y * (1 - y) := mul_pos hy0 (by linarith)
    have q1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have q2 : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
    have hlt : x * (1 - x) * (y * (1 - y)) < 1 / 16 := by
      rcases lt_or_eq_of_le q1 with h1 | h1
      · nlinarith [mul_lt_mul_of_pos_right h1 p2]
      · have hx := half x h1
        have hy : y * (1 - y) < 1 / 4 := by
          rcases lt_or_eq_of_le q2 with h2 | h2
          · exact h2
          · exact absurd (hx.trans (half y h2).symm) hxy
        rw [h1]
        nlinarith
    have ha16 : (16 : ℝ) < (a : ℝ) ^ 2 := by
      have := mul_lt_mul_of_pos_left hlt (pow_pos hA 2)
      linarith
    have ha5 : 5 ≤ a := by
      by_contra h
      push_neg at h
      have h4 : (a : ℝ) ≤ 4 := by exact_mod_cast (by omega : a ≤ 4)
      nlinarith
    refine ⟨ha5, ?_⟩
    have ha5r : (5 : ℝ) ≤ a := by exact_mod_cast ha5
    have hsq : 0 < (x - y) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hxy)))
    have hdisc : (4 : ℝ) * a * c < (b : ℝ) ^ 2 := by
      rw [← hsum, ← hprod]
      have := mul_pos (pow_pos hA 2) hsq
      nlinarith
    have h20 : (20 : ℝ) ≤ 4 * a * c := by nlinarith
    by_contra h
    push_neg at h
    have hb4 : (b : ℝ) ≤ 4 := by exact_mod_cast (by omega : b ≤ 4)
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hslt : Real.sqrt 5 < 5 := by nlinarith
  have wit : ∃ x y : ℝ, x ≠ y ∧ 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ ((5 : ℕ) : ℝ) * x ^ 2 - ((5 : ℕ) : ℝ) * x + ((1 : ℕ) : ℝ) = 0 ∧ ((5 : ℕ) : ℝ) * y ^ 2 - ((5 : ℕ) : ℝ) * y + ((1 : ℕ) : ℝ) = 0 := by
    refine ⟨(5 - Real.sqrt 5) / 10, (5 + Real.sqrt 5) / 10, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · push_cast
      linear_combination hs5 / 20
    · push_cast
      linear_combination hs5 / 20
  refine ⟨⟨⟨by norm_num, 5, 1, by norm_num, by norm_num, wit⟩, ?_⟩, ⟨by norm_num, 5, 1, by norm_num, by norm_num, wit⟩, ?_⟩
  · rintro a ⟨ha, b, c, _, hc, x, y, hxy, hx0, hx1, hy0, hy1, ex, ey⟩
    exact (core a b c ha hc x y hxy hx0 hx1 hy0 hy1 ex ey).1
  · rintro b ⟨_, a, c, ha, hc, x, y, hxy, hx0, hx1, hy0, hy1, ex, ey⟩
    exact (core a b c ha hc x y hxy hx0 hx1 hy0 hy1 ex ey).2
