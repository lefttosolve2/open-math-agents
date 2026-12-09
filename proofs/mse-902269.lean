import OMAStatements.S_mse_902269
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_902269.main := by
  intro m hm
  have hm0 := hm.ne'
  have low : ∀ x y : ℝ, 0 < x → 0 < y → m * x + y = 1 → (1 + 2 * m) ^ 2 ≤ (1 + 1 / x) * (1 + m / y) := by
    intro x y hx hy h
    have hx0 := hx.ne'
    have hy0 := hy.ne'
    have e : (1 + 1 / x) * (1 + m / y) = ((x + 1) * (y + m)) / (x * y) := by field_simp <;> ring
    rw [e, le_div_iff₀ (mul_pos hx hy)]
    have hy' : y = 1 - m * x := by linarith
    subst hy'
    nlinarith [mul_nonneg hm.le (sq_nonneg (2 * m * x - 1)), sq_nonneg (2 * m * x - 1)]
  constructor
  · rintro ⟨⟨x, y, hx, hy, h, hv⟩, hl⟩
    have h1 : (1 + 2 * m) ^ 2 ≤ 81 := by rw [hv]; exact low x y hx hy h
    have attain : (1 + 2 * m) ^ 2 ∈ {v : ℝ | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ m * x + y = 1 ∧ v = (1 + 1 / x) * (1 + m / y)} :=
      ⟨1 / (2 * m), 1 / 2, by positivity, by norm_num, by field_simp <;> ring, by field_simp <;> ring⟩
    have h2 : 81 ≤ (1 + 2 * m) ^ 2 := hl attain
    nlinarith
  · rintro rfl
    refine ⟨⟨1 / 8, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    rintro v ⟨x, y, hx, hy, h, rfl⟩
    exact (show (81:ℝ) = (1 + 2 * 4) ^ 2 by norm_num).trans_le (low x y hx hy h)
