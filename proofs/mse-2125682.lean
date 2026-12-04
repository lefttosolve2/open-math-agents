import OMAStatements.S_mse_2125682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2125682.main := by
  intro A h
  have L : ∀ x : ℝ, Real.sin x ≠ 0 → Real.cos x ≠ 0 → Real.tan x = Real.cot x - 2 * Real.cot (2 * x) := by
    intro x hs hc
    rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin x, Real.cot_eq_cos_div_sin (2 * x), Real.sin_two_mul, Real.cos_two_mul']
    field_simp
    ring
  have split : ∀ y : ℝ, Real.sin (2 * y) ≠ 0 → Real.sin y ≠ 0 ∧ Real.cos y ≠ 0 := by
    intro y hy
    rw [Real.sin_two_mul] at hy
    exact ⟨fun h0 => hy (by rw [h0]; ring), fun h0 => hy (by rw [h0]; ring)⟩
  have e8 : 8 * A = 2 * (4 * A) := by ring
  have e4 : 4 * A = 2 * (2 * A) := by ring
  rw [e8] at h
  obtain ⟨s4, c4⟩ := split _ h
  rw [e4] at s4
  obtain ⟨s2, c2⟩ := split _ s4
  obtain ⟨s1, c1⟩ := split _ s2
  rw [← e4] at s4
  rw [L A s1 c1, L (2 * A) s2 c2, ← e4, L (4 * A) s4 c4, ← e8]
  ring
