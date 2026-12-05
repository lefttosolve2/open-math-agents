import OMAStatements.S_mo_401877
import Mathlib

/-!
For a < 0 the denominator 1 - 2 a t is at least 1, so t R x t is bounded by R x 0 / (-2a),
and evaluating at t = 1 bounds R x 0. For a = 0 the curvature is constant in time, so
t R x t is unbounded exactly when some R x 0 is positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401877.main := by
  intro X R a h00 hR
  refine ⟨fun ha => ⟨?_, ?_⟩, fun ha => ?_⟩
  · rintro ⟨K, hK⟩
    have hpos : (0 : ℝ) < 1 - 2 * a * 1 := by linarith
    refine ⟨K * (1 - 2 * a * 1), fun x => ?_⟩
    have h1 := hK x 1 zero_le_one
    rw [hR x 1 zero_le_one, one_mul, div_le_iff₀ hpos] at h1
    exact h1
  · rintro ⟨C, hC⟩
    have hneg : (0 : ℝ) < -(2 * a) := by linarith
    refine ⟨max C 0 / (-(2 * a)), fun x t ht => ?_⟩
    have hden : (0 : ℝ) < 1 - 2 * a * t := by nlinarith
    have hM : R x 0 ≤ max C 0 := le_trans (hC x) (le_max_left C 0)
    have hM0 : (0 : ℝ) ≤ max C 0 := le_max_right C 0
    rw [hR x t ht, ← mul_div_assoc, div_le_div_iff₀ hden hneg]
    nlinarith [mul_nonneg (mul_nonneg ht (neg_nonneg.mpr ha.le)) (sub_nonneg.mpr hM)]
  · subst ha
    have h0 : ∀ x t, 0 ≤ t → R x t = R x 0 := by
      intro x t ht
      rw [hR x t ht]
      simp
    constructor
    · intro h
      obtain ⟨x, t, ht, hlt⟩ := h 0
      rw [h0 x t ht] at hlt
      refine ⟨x, ?_⟩
      rcases (h00 x).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hlt
        exact absurd hlt (lt_irrefl 0)
    · rintro ⟨x, hx⟩ K
      have ht : (0 : ℝ) ≤ (|K| + 1) / R x 0 := div_nonneg (by positivity) hx.le
      refine ⟨x, (|K| + 1) / R x 0, ht, ?_⟩
      rw [h0 x _ ht, div_mul_cancel₀ _ hx.ne']
      linarith [le_abs_self K]
