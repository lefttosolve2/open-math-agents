import OMAStatements.S_mo_425498

-- Problem: mo-425498
-- Credit: @zimmmo
-- Write c = a x + b y. On the diagonal u = v = t the form takes the values (a + b) t, on the
-- antidiagonal (t, 1 - t) the values b + (a - b) t. With u = 2x - 1 and v = 2y - 1 in [-1, 1],
--   4 c (a + b - c)   = a^2 (1 - u^2) + b^2 (1 - v^2) + 2 a b (1 - u v),
--   4 (a - c) (c - b) = a^2 (1 - u^2) + b^2 (1 - v^2) - 2 a b (1 + u v),
-- so the first is nonnegative when a b >= 0 and the second when a b < 0. In the first case c
-- lies between 0 and a + b (diagonal), in the second between a and b (antidiagonal).

/-- If t (1 - t) is nonnegative then t lies in the unit interval. -/
theorem OMA.unit_of_mul (t : ℝ) (h : 0 ≤ t * (1 - t)) : 0 ≤ t ∧ t ≤ 1 := by
  constructor
  · by_contra hc
    have ht : t < 0 := not_le.mp hc
    nlinarith [mul_pos (neg_pos.mpr ht) (show (0 : ℝ) < 1 - t by linarith)]
  · by_contra hc
    have ht : 1 < t := not_le.mp hc
    nlinarith [mul_pos (sub_pos.mpr ht) (show (0 : ℝ) < t by linarith)]

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  refine ⟨?_, ?_⟩
  · intro a b x y hx0 hx1 hy0 hy1
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = a * x + b * y := ⟨_, rfl⟩
    have hu : 0 ≤ 1 - (2 * x - 1) ^ 2 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hv : 0 ≤ 1 - (2 * y - 1) ^ 2 := by nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy1)]
    have huv1 : 0 ≤ 1 - (2 * x - 1) * (2 * y - 1) := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy1), mul_nonneg hy0 (sub_nonneg.mpr hx1)]
    have huv2 : 0 ≤ 1 + (2 * x - 1) * (2 * y - 1) := by
      nlinarith [mul_nonneg hx0 hy0, mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]
    have t1 := mul_nonneg (sq_nonneg a) hu
    have t2 := mul_nonneg (sq_nonneg b) hv
    have key : 4 * (c * (a + b - c)) = a ^ 2 * (1 - (2 * x - 1) ^ 2) +
        b ^ 2 * (1 - (2 * y - 1) ^ 2) + 2 * (a * b * (1 - (2 * x - 1) * (2 * y - 1))) := by
      rw [hc]; ring
    have key2 : 4 * ((a - c) * (c - b)) = a ^ 2 * (1 - (2 * x - 1) ^ 2) +
        b ^ 2 * (1 - (2 * y - 1) ^ 2) + 2 * (-(a * b) * (1 + (2 * x - 1) * (2 * y - 1))) := by
      rw [hc]; ring
    by_cases hd : 0 ≤ c * (a + b - c)
    · -- the diagonal
      by_cases hab0 : a + b = 0
      · have h0 : c * c ≤ 0 := by
          have h1 : a + b - c = -c := by linarith
          rw [h1] at hd
          linarith
        have hc0 : c = 0 := mul_self_eq_zero.mp (le_antisymm h0 (mul_self_nonneg c))
        exact ⟨0, 0, le_refl _, zero_le_one, le_refl _, zero_le_one, Or.inl rfl, by linarith⟩
      · obtain ⟨t, htd⟩ : ∃ t : ℝ, t = c / (a + b) := ⟨_, rfl⟩
        have ht : t * (a + b) = c := by rw [htd]; exact div_mul_cancel₀ c hab0
        have h1 : t * (1 - t) * ((a + b) * (a + b)) = c * (a + b - c) := by
          rw [← ht]; ring
        have h2 : 0 ≤ t * (1 - t) :=
          nonneg_of_mul_nonneg_left (by rw [h1]; exact hd) (mul_self_pos.mpr hab0)
        obtain ⟨ht0, ht1⟩ := OMA.unit_of_mul t h2
        exact ⟨t, t, ht0, ht1, ht0, ht1, Or.inl rfl, by linarith⟩
    · -- the antidiagonal
      have hd' : c * (a + b - c) < 0 := not_le.mp hd
      have habneg : a * b < 0 := by
        by_contra h
        have hab : 0 ≤ a * b := not_lt.mp h
        have t3 := mul_nonneg hab huv1
        linarith
      have t4 := mul_nonneg (neg_nonneg.mpr habneg.le) huv2
      have hanti : 0 ≤ (a - c) * (c - b) := by linarith
      have hne : a - b ≠ 0 := by
        intro h
        have hab : a = b := by linarith
        rw [hab] at habneg
        nlinarith [mul_self_nonneg b]
      obtain ⟨e, hed⟩ : ∃ e : ℝ, e = (c - b) / (a - b) := ⟨_, rfl⟩
      have he : e * (a - b) = c - b := by rw [hed]; exact div_mul_cancel₀ (c - b) hne
      have h1 : e * (1 - e) * ((a - b) * (a - b)) = (a - c) * (c - b) := by
        calc e * (1 - e) * ((a - b) * (a - b))
            = (e * (a - b)) * ((a - b) - e * (a - b)) := by ring
          _ = (c - b) * ((a - b) - (c - b)) := by rw [he]
          _ = (a - c) * (c - b) := by ring
      have h2 : 0 ≤ e * (1 - e) :=
        nonneg_of_mul_nonneg_left (by rw [h1]; exact hanti) (mul_self_pos.mpr hne)
      obtain ⟨he0, he1⟩ := OMA.unit_of_mul e h2
      exact ⟨e, 1 - e, he0, he1, by linarith, by linarith, Or.inr (by ring), by linarith⟩
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
