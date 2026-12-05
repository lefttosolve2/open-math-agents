import OMAStatements.S_mo_304469
import Mathlib

/-!
A measure preserving measurable equivalence transports integrals:
the integral of f ∘ φ against μ is the integral of f against ν.
The total masses agree too, since μ (φ ⁻¹' univ) = ν univ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ hφ f
  rw [hφ.integral_comp' f, ← hφ.measure_preimage_equiv Set.univ, Set.preimage_univ]
