import OMAStatements.S_arxiv_2407_16358
import Mathlib

/-!
If g * v = r * v with v nonzero then g equals the real number r, which has absolute value one,
so g is 1 or -1. Conversely, for g = 1 or g = -1 the vector v = 1 works with r = 1 or r = -1.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16358.main := by
  intro G
  constructor
  · rintro ⟨v, hv, h⟩ g hg
    obtain ⟨r, hr⟩ := h g hg
    have h1 : (g : ℂ) = (r : ℂ) := mul_right_cancel₀ hv hr
    have h2 : |r| = 1 := by
      have := Circle.norm_coe g
      rw [h1, Complex.norm_real, Real.norm_eq_abs] at this
      exact this
    rcases (abs_eq zero_le_one).mp h2 with h3 | h3
    · left
      apply Circle.ext
      rw [h1, h3, Circle.coe_one, Complex.ofReal_one]
    · right
      apply Circle.ext
      rw [h1, h3, Circle.coe_neg, Circle.coe_one, Complex.ofReal_neg, Complex.ofReal_one]
  · intro h
    refine ⟨1, one_ne_zero, fun g hg => ?_⟩
    rcases h g hg with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
