import OMAStatements.S_mo_441060
import Mathlib

open Set
open OMA.S_mo_441060 in
theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  have hsat : ∀ U : Set X, hit R U = Quotient.mk R ⁻¹' (Quotient.mk R '' U) := by
    intro U; ext x
    constructor
    · rintro ⟨u, hu, h⟩; exact ⟨u, hu, Quotient.sound (Setoid.symm h)⟩
    · rintro ⟨u, hu, h⟩; exact ⟨u, hu, Setoid.symm (Quotient.exact h)⟩
  have hq : Topology.IsQuotientMap (Quotient.mk R) := isQuotientMap_quotient_mk'
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h U hU
      rw [← hq.isOpen_preimage, ← hsat]; exact h U hU
    · intro h U hU
      rw [hsat, hq.isOpen_preimage]; exact h U hU
  · constructor
    · intro h U hU
      rw [← hq.isClosed_preimage, ← hsat]; exact h U hU
    · intro h U hU
      rw [hsat, hq.isClosed_preimage]; exact h U hU
  · intro _ h
    refine ⟨fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | h x =>
      have e : ({Quotient.mk R x} : Set (Quotient R)) = Quotient.mk R '' {x} := by simp
      rw [e, ← hq.isClosed_preimage, ← hsat]
      exact h {x} isClosed_singleton
