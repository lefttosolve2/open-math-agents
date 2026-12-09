import OMAStatements.S_mse_2504019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2504019.main := by
  intro f h1 hnn hsup x hx
  obtain ⟨hx0, hx1⟩ := hx
  have mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → f u ≤ f v := by
    intro u v hu huv hv
    have h2 := hsup u (v - u) hu (by linarith) (by linarith)
    have h3 := hnn (v - u) ⟨by linarith, by linarith⟩
    rw [show u + (v - u) = v by ring] at h2
    linarith
  have half : ∀ n : ℕ, f ((1 / 2 : ℝ) ^ n) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      have hp : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
      have hp1 : (1 / 2 : ℝ) ^ (n + 1) + (1 / 2) ^ (n + 1) = (1 / 2) ^ n := by ring
      have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 := hsup _ _ hp hp (by rw [hp1]; exact hle)
      rw [hp1] at h2
      linarith
  rcases hx0.eq_or_lt with h0 | h0
  · subst h0
    have h2 := hsup 0 0 le_rfl le_rfl (by norm_num)
    rw [add_zero] at h2
    linarith
  · have P : ∀ n : ℕ, ∀ y : ℝ, (1 / 2 : ℝ) ^ (n + 1) < y → y ≤ 1 → f y ≤ 2 * y := by
      intro n
      induction n with
      | zero =>
        intro y hy hy1
        have hq : (0 : ℝ) ≤ (1 / 2) ^ (0 + 1) := by positivity
        have h2 := mono y 1 (by linarith) hy1 le_rfl
        norm_num at hy
        linarith
      | succ n ih =>
        intro y hy hy1
        by_cases hc : (1 / 2 : ℝ) ^ (n + 1) < y
        · exact ih y hc hy1
        · push_neg at hc
          have hp : (0 : ℝ) ≤ (1 / 2) ^ (n + 1 + 1) := by positivity
          have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h3 := mono y _ (by linarith) hc hle
          have h4 := half (n + 1)
          have e : (1 / 2 : ℝ) ^ (n + 1 + 1) = (1 / 2) ^ (n + 1) / 2 := by ring
          linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (by norm_num : (1 / 2 : ℝ) < 1)
    have e : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by ring
    have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
    exact P n x (by linarith) hx1
