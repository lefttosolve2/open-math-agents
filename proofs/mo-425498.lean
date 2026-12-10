import OMAStatements.S_mo_425498
import Mathlib

theorem m425498_d1 (a b c s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hs : (a + b) * s = c) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ (u = v ∨ u + v = 1) ∧ a*u+b*v = c :=
  ⟨s, s, h0, h1, h0, h1, Or.inl rfl, by rw [← hs]; ring⟩

theorem m425498_d2 (a b c s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hs : b + (a - b) * s = c) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ (u = v ∨ u + v = 1) ∧ a*u+b*v = c :=
  ⟨s, 1 - s, h0, h1, by linarith, by linarith, Or.inr (by ring), by rw [← hs]; ring⟩

theorem m425498_same (a b c : ℝ) (hab : 0 ≤ a * b) (h0 : 0 ≤ c * (a + b))
    (h1 : c * (a + b) ≤ (a + b) ^ 2) (hz : a + b = 0 → c = 0) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ (u = v ∨ u + v = 1) ∧ a*u+b*v = c := by
  by_cases h : a + b = 0
  · exact m425498_d1 a b c 0 le_rfl zero_le_one (by rw [h, hz h]; ring)
  · have hp : 0 < (a + b) ^ 2 := by positivity
    refine m425498_d1 a b c (c * (a + b) / (a + b) ^ 2) (div_nonneg h0 hp.le)
      ((div_le_one hp).mpr h1) ?_
    field_simp

theorem m425498_aux (a b x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ (u = v ∨ u + v = 1) ∧ a*u+b*v = a*x+b*y := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · apply m425498_same a b _ (mul_nonneg ha hb)
    · have : 0 ≤ a * x + b * y := by positivity
      positivity
    · have : a * x + b * y ≤ a + b := by nlinarith
      have : 0 ≤ a * x + b * y := by positivity
      nlinarith
    · intro h; have : a = 0 := by linarith
      have : b = 0 := by linarith
      subst a; subst b; ring
  · -- a ≥ 0 ≥ b : c between b and a
    by_cases hab : a = b
    · have h1 : a = 0 := by linarith
      have h2 : b = 0 := by linarith
      exact m425498_d1 a b _ 0 le_rfl zero_le_one (by rw [h1, h2]; ring)
    · have hp : 0 < a - b := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr hab))
      refine m425498_d2 a b _ ((a * x + b * y - b) / (a - b)) ?_ ?_ ?_
      · apply div_nonneg _ hp.le; nlinarith
      · rw [div_le_one hp]; nlinarith
      · field_simp; ring
  · by_cases hab : a = b
    · have h1 : a = 0 := by linarith
      have h2 : b = 0 := by linarith
      exact m425498_d1 a b _ 0 le_rfl zero_le_one (by rw [h1, h2]; ring)
    · have hp : a - b < 0 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hab)
      refine m425498_d2 a b _ ((a * x + b * y - b) / (a - b)) ?_ ?_ ?_
      · apply div_nonneg_of_nonpos _ hp.le; nlinarith
      · rw [div_le_one_of_neg hp]; nlinarith
      · field_simp; ring
  · apply m425498_same a b _ (mul_nonneg_of_nonpos_of_nonpos ha hb)
    · have : a * x + b * y ≤ 0 := by nlinarith
      nlinarith
    · have : a + b ≤ a * x + b * y := by nlinarith
      have : a * x + b * y ≤ 0 := by nlinarith
      nlinarith
    · intro h; have : a = 0 := by linarith
      have : b = 0 := by linarith
      subst a; subst b; ring

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  refine ⟨fun a b x y hx0 hx1 hy0 hy1 => m425498_aux a b x y hx0 hx1 hy0 hy1, ?_⟩
  have h : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith
