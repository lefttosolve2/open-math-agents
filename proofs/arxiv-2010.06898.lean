import OMAStatements.S_arxiv_2010_06898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06898.main := by
  intro a b c d hdet hc hD x
  set s := Real.sqrt ((d - a)^2 + 4 * b * c) with hs
  have hss : discrim c (d - a) (-b) = s * s := by
    rw [hs, ← sq, Real.sq_sqrt hD.le]; unfold discrim; ring
  have hq := quadratic_eq_zero_iff hc hss x
  have hne : ∀ y : ℝ, c * (y * y) + (d - a) * y + -b = 0 → c * y + d ≠ 0 := by
    intro y hy h0
    have hy' : y = -d / c := by field_simp; linarith
    rw [hy'] at hy
    field_simp at hy
    have h3 : a * d - b * c = 0 := by linear_combination hy
    linarith
  constructor
  · rintro ⟨h1, h2⟩
    have : c * (x * x) + (d - a) * x + -b = 0 := by
      rw [div_eq_iff h1] at h2; linear_combination (-1 : ℝ) * h2
    have := hq.mp this
    simpa [neg_sub] using this
  · intro h
    have h' : c * (x * x) + (d - a) * x + -b = 0 := by
      apply hq.mpr; simpa [neg_sub] using h
    have h1 := hne x h'
    refine ⟨h1, ?_⟩
    rw [div_eq_iff h1]; linarith
