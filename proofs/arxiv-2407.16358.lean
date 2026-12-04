import OMAStatements.S_arxiv_2407_16358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16358.main := by
  intro G
  constructor
  · rintro ⟨v, hv, h⟩ g hg
    obtain ⟨r, hr⟩ := h g hg
    have hgr : (g : ℂ) = (r : ℂ) := mul_right_cancel₀ hv hr
    have hn : Complex.normSq (g : ℂ) = 1 := Circle.normSq_coe g
    rw [hgr, Complex.normSq_ofReal] at hn
    have hr2 : r = 1 ∨ r = -1 := by
      have : (r - 1) * (r + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · left; linarith
      · right; linarith
    rcases hr2 with h1 | h1
    · left; ext <;> simp [hgr, h1]
    · right; ext <;> simp [hgr, h1]
  · intro h
    refine ⟨1, one_ne_zero, fun g hg => ?_⟩
    rcases h g hg with h1 | h1
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨-1, by simp [h1, Circle.coe_neg]⟩
