import OMAStatements.S_mo_449316
import Mathlib

open OMA.S_mo_449316 in
theorem OMA.solution : type_of% @OMA.S_mo_449316.main := by
  intro G _ H f
  constructor
  · intro hf
    refine ⟨fun g => f g * g⁻¹, fun g h hh => ?_, fun g => by simp⟩
    show f (g * h) * (g * h)⁻¹ = f g * g⁻¹
    rw [hf g h hh, mul_inv_rev]
    group
  · rintro ⟨F, hF1, hF2⟩ g h hh
    rw [hF2 (g * h), hF1 g h hh, hF2 g, mul_assoc]
