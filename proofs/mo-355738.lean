import OMAStatements.S_mo_355738
import Mathlib
open Filter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355738.main) := by
  intro H
  let F : ℝ × ℝ → ℝ := fun p => p.1 + |p.2|
  have hc : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro p hp q hq a b ha hb hab
    change a*p.1+b*q.1+|a*p.2+b*q.2| ≤ a*(p.1+|p.2|)+b*(q.1+|q.2|)
    have h := abs_add_le (a*p.2) (b*q.2)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
    linarith
  have hs : ∀ p, ∃ a b : ℝ, ∀ q : ℝ × ℝ, F p + a*(q.1-p.1) + b*(q.2-p.2) ≤ F q := by
    intro p
    by_cases h : 0 ≤ p.2
    · refine ⟨1,1, fun q => ?_⟩
      dsimp [F]; rw [abs_of_nonneg h]; linarith [le_abs_self q.2]
    · refine ⟨1,-1, fun q => ?_⟩
      dsimp [F]; rw [abs_of_neg (lt_of_not_ge h)]; linarith [neg_le_abs q.2]
  obtain ⟨g,hg,hd⟩ := H F hc hs (by simp [F])
    (by simpa [F] using hasDerivAt_id' (0:ℝ)) (by
      intro y
      refine ⟨-|y|, by simp [F], ?_⟩
      intro x hx
      change x + |y| = 0 at hx
      linarith)
  have he : abs =ᶠ[nhds (0:ℝ)] fun y => -g y := by
    filter_upwards [hg] with y hy
    change g y + |y| = 0 at hy
    linarith
  rcases hd with h | ⟨s,hs'⟩
  · exact not_differentiableAt_abs_zero (h.neg.congr_of_eventuallyEq he)
  · have h0 := he.eq_of_nhds
    simp only [abs_zero] at h0
    have hh : ∀ᶠ y in nhds (0:ℝ), s*y ≤ -|y| := by
      filter_upwards [he, hs'] with y hy hz
      linarith
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hh
    have hp := hr' (y := r/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
    have hm := hr' (y := -(r/2)) (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos (show 0 < r/2 by positivity)]; linarith)
    simp only [abs_neg,abs_of_pos (show 0 < r/2 by positivity)] at hp hm
    linarith
