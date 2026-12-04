import OMAStatements.S_mo_466573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466573.main := by
  intro N M _ _ _ _ _ _ _ _ φ ω ⟨⟨hpos, h1⟩, hnorm⟩
  have hm : Monotone φ := OrderHomClass.mono φ
  have hms : Monotone φ.symm := OrderHomClass.mono φ.symm
  have key : ∀ y, (ω ∘ₗ (φ : N →⋆ₐ[ℂ] M).toLinearMap) y = ω (φ y) := fun y => rfl
  refine ⟨⟨fun x hx => ?_, ?_⟩, ?_⟩
  · rw [key]; exact hpos _ (by simpa using hm hx)
  · rw [key, map_one]; exact h1
  · intro ι _ _ _ x a hsa hmono hlub
    simp only [key]
    refine hnorm ι (fun i => φ (x i)) (φ a) (fun i => (hsa i).map φ) (hm.comp hmono) ?_
    constructor
    · rintro _ ⟨i, rfl⟩
      exact hm (hlub.1 ⟨i, rfl⟩)
    · intro b hb
      have : a ≤ φ.symm b := hlub.2 (by
        rintro _ ⟨i, rfl⟩
        have := hms (hb ⟨i, rfl⟩)
        simpa using this)
      simpa using hm this
