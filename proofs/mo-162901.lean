import OMAStatements.S_mo_162901
import Mathlib

namespace OMA.S_mo_162901

private theorem w_main :
    ∀ (X : Type) (d d₀ : X → X → ℝ) (α β : ℝ), IsMetric d → IsMetric d₀ → Related d d₀ α β →
      (∀ x y, α * d₀ x y ≤ d x y ∧ d x y ≤ β * d₀ x y) ∧
        ∀ x y z, defect d x y z = 0 ↔ defect d₀ x y z = 0 := by
  intro X d d₀ α β hd hd₀ hrel
  obtain ⟨hα, hαβ, hdef⟩ := hrel
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  constructor
  · intro x y
    have h := hdef x y x
    simp only [defect, (hd.1 x x).mpr rfl, (hd₀.1 x x).mpr rfl, hd.2.1 y x, hd₀.2.1 y x,
      sub_zero] at h
    constructor <;> linarith
  · intro x y z
    have h := hdef x y z
    have hnn : 0 ≤ defect d x y z := by
      unfold defect
      linarith [hd.2.2 x y z]
    have hnn₀ : 0 ≤ defect d₀ x y z := by
      unfold defect
      linarith [hd₀.2.2 x y z]
    constructor
    · intro h0
      rw [h0] at h
      nlinarith
    · intro h0
      rw [h0] at h
      nlinarith

end OMA.S_mo_162901

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := OMA.S_mo_162901.w_main
