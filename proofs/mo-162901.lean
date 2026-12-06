import OMAStatements.S_mo_162901
import Mathlib

open OMA.S_mo_162901 in
theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d0 α β hd hd0 hR
  obtain ⟨hz, hs, ht⟩ := hd
  obtain ⟨hz0, hs0, ht0⟩ := hd0
  obtain ⟨hα, hαβ, hr⟩ := hR
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · have h1 := hr x y x
    have e1 : d x x = 0 := (hz x x).2 rfl
    have e2 : d0 x x = 0 := (hz0 x x).2 rfl
    have e3 := hs y x
    have e4 := hs0 y x
    unfold defect at h1
    rw [e1, e2, e3, e4] at h1
    obtain ⟨a, b⟩ := h1
    constructor <;> linarith
  · have h1 := hr x y z
    have t := ht x y z
    have t0 := ht0 x y z
    unfold defect at h1 ⊢
    obtain ⟨a, b⟩ := h1
    constructor
    · intro h
      apply le_antisymm
      · by_contra hc
        push_neg at hc
        have : 0 < α * (d0 x y + d0 y z - d0 x z) := mul_pos hα hc
        linarith
      · linarith
    · intro h
      rw [h, mul_zero] at b
      linarith
