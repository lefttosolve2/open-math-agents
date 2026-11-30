import OMAStatements.S_mo_449316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449316.main := by
  intro G _ H f
  unfold OMA.S_mo_449316.RightEquivariant
  constructor
  · intro hf
    refine ⟨fun g => f g * g⁻¹, ?_, ?_⟩
    · intro g h hh
      simp only [hf g h hh, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    · intro g
      simp
  · rintro ⟨F, hF, hf⟩ g h hh
    rw [hf, hf g, hF g h hh, mul_assoc]
