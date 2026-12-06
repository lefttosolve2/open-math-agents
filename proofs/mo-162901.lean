import OMAStatements.S_mo_162901
import Mathlib

namespace P11j0T162901
open OMA.S_mo_162901


theorem mainP :
    ∀ (X : Type) (d d₀ : X → X → ℝ) (α β : ℝ), IsMetric d → IsMetric d₀ → Related d d₀ α β →
      (∀ x y, α * d₀ x y ≤ d x y ∧ d x y ≤ β * d₀ x y) ∧
        ∀ x y z, defect d x y z = 0 ↔ defect d₀ x y z = 0 := by
  intro X d d₀ α β ⟨h0, hs, ht⟩ ⟨h0', hs', ht'⟩ ⟨hα, hαβ, hr⟩
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · obtain ⟨h1, h2⟩ := hr x y x
    have e1 : d x x = 0 := (h0 x x).mpr rfl
    have e2 : d₀ x x = 0 := (h0' x x).mpr rfl
    have e3 := hs y x
    have e4 := hs' y x
    simp only [defect, e1, e2, e3, e4] at h1 h2
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hr x y z
    have n0 : 0 ≤ defect d₀ x y z := by unfold defect; linarith [ht' x y z]
    have n1 : 0 ≤ defect d x y z := by unfold defect; linarith [ht x y z]
    constructor
    · intro h
      rw [h] at h1
      apply le_antisymm _ n0
      by_contra hc
      push Not at hc
      nlinarith
    · intro h
      rw [h, mul_zero] at h2
      exact le_antisymm h2 n1

end P11j0T162901

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := P11j0T162901.mainP
