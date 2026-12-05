import OMAStatements.S_mo_401877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401877.main := by
  intro X R a h0 hR
  refine ⟨fun ha => ⟨?_, ?_⟩, fun ha => ⟨?_, ?_⟩⟩
  · rintro ⟨K, hK⟩
    refine ⟨K * (1 - 2 * a), fun x => ?_⟩
    have h1 := hK x 1 zero_le_one
    rw [hR x 1 zero_le_one] at h1
    have hpos : (0:ℝ) < 1 - 2 * a * 1 := by linarith
    rw [one_mul, div_le_iff₀ hpos] at h1
    linarith
  · rintro ⟨C, hC⟩
    refine ⟨max C 0 / (-2 * a), fun x t ht => ?_⟩
    rw [hR x t ht]
    have hna : (0:ℝ) < -2 * a := by linarith
    have hpos : (0:ℝ) < 1 - 2 * a * t := by nlinarith
    have hC' : R x 0 ≤ max C 0 := le_trans (hC x) (le_max_left _ _)
    have hC0 : (0:ℝ) ≤ max C 0 := le_max_right _ _
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    have hK : max C 0 / (-2 * a) * (1 - 2 * a * t) = max C 0 / (-2 * a) + max C 0 * t := by
      have hane : a ≠ 0 := ha.ne
      field_simp
      ring
    rw [hK]
    have h1 : 0 ≤ max C 0 / (-2 * a) := div_nonneg hC0 hna.le
    have h2 : t * R x 0 ≤ t * max C 0 := mul_le_mul_of_nonneg_left hC' ht
    linarith
  · intro h
    obtain ⟨x, t, ht, hlt⟩ := h 0
    refine ⟨x, ?_⟩
    have e : R x t = R x 0 := by
      rw [hR x t ht, ha]
      simp
    rw [e] at hlt
    rcases (h0 x).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at hlt
      exact absurd hlt (lt_irrefl _)
  · rintro ⟨x, hx⟩ K
    have ht : (0:ℝ) ≤ |K| / R x 0 + 1 := by positivity
    refine ⟨x, |K| / R x 0 + 1, ht, ?_⟩
    have e : R x (|K| / R x 0 + 1) = R x 0 := by
      rw [hR x _ ht, ha]
      simp
    rw [e]
    have h1 : (|K| / R x 0 + 1) * R x 0 = |K| + R x 0 := by
      field_simp
    rw [h1]
    have h2 := le_abs_self K
    linarith
