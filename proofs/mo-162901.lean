import OMAStatements.S_mo_162901
import Mathlib

open OMA.S_mo_162901

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  rintro X d d₀ α β ⟨hd, hsym, htri⟩ ⟨h₀, hsym₀, htri₀⟩ ⟨hα, _, hrel⟩
  constructor
  · intro x y
    obtain ⟨hl, hu⟩ := hrel x y x
    simp only [defect, hsym y x, hsym₀ y x, (hd x x).2 rfl, (h₀ x x).2 rfl, sub_zero] at hl hu
    exact ⟨by linarith, by linarith⟩
  · intro x y z
    obtain ⟨hl, hu⟩ := hrel x y z
    constructor
    · intro h
      rw [h] at hl
      have hz := nonpos_of_mul_nonpos_right hl hα
      exact le_antisymm hz (sub_nonneg.2 (htri₀ x y z))
    · intro h
      rw [h, mul_zero] at hl hu
      exact le_antisymm hu hl
