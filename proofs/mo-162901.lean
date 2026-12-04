import OMAStatements.S_mo_162901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by

  intro X d d₀ α β hd hd₀ hR
  obtain ⟨hd1, hd2, hd3⟩ := hd
  obtain ⟨h01, h02, h03⟩ := hd₀
  obtain ⟨hα, hαβ, hR⟩ := hR
  have dxx : ∀ x, d x x = 0 := fun x => (hd1 x x).mpr rfl
  have d0xx : ∀ x, d₀ x x = 0 := fun x => (h01 x x).mpr rfl
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · have h := hR x y x
    simp only [OMA.S_mo_162901.defect] at h
    rw [dxx, d0xx, hd2 y x, h02 y x] at h
    constructor
    · linarith [h.1]
    · linarith [h.2]
  · have h := hR x y z
    have t0 := h03 x y z
    simp only [OMA.S_mo_162901.defect] at h ⊢
    constructor
    · intro e
      have h1 : α * (d₀ x y + d₀ y z - d₀ x z) ≤ 0 := by linarith [h.1]
      have hD : d₀ x y + d₀ y z - d₀ x z ≤ 0 := by
        by_contra hc
        have hc' := lt_of_not_ge hc
        have := mul_pos hα hc'
        linarith
      linarith
    · intro e
      rw [e] at h
      simp only [mul_zero] at h
      linarith [h.1, h.2]
