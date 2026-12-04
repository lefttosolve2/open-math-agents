import OMAStatements.S_mo_449316
import Mathlib

open OMA.S_mo_449316 in
-- Take F g = f g * g⁻¹; equivariance of f is exactly coset-invariance of F.
theorem OMA.solution : type_of% @OMA.S_mo_449316.main := by
  intro G _ H f
  constructor
  · intro hf
    refine ⟨fun g => f g * g⁻¹, ?_, ?_⟩
    · intro g h hh
      show f (g * h) * (g * h)⁻¹ = f g * g⁻¹
      rw [hf g h hh]
      group
    · intro g
      simp
  · rintro ⟨F, hF, hfF⟩ g h hh
    rw [hfF, hfF, hF g h hh, mul_assoc]
