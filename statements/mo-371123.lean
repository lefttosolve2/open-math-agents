import Mathlib

open Set

namespace OMA.S_mo_371123

def admissible (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc 0 1) ∧ StrictMonoOn g (Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 1

def slow (g : ℝ → ℝ) (s t : ℝ) : Prop :=
  ∃ x ∈ Icc 0 (1 - s), g (x + s) - g x < t

/-- At t=s, no finite transcript of evaluation and inverse-evaluation
queries can certify that the identity has no slow-growth point. Every such
transcript is also realized by a strictly increasing continuous map that has
a slow-growth point. This applies to adaptive strategies, since the same
replies produce the same successive queries. -/
theorem main :
    ∀ s : ℝ, 0 < s → s < 1 →
      ∃ g : ℝ → ℝ, admissible g ∧ ¬ slow g s s ∧
        ∀ X Y : Finset ℝ, ∃ h : ℝ → ℝ, admissible h ∧ slow h s s ∧
          (∀ x ∈ X, h x = g x) ∧
          (∀ y ∈ Y, ∀ x ∈ Icc (0 : ℝ) 1, h x = y ↔ g x = y) := by
  sorry

end OMA.S_mo_371123
