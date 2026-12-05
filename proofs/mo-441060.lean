import OMAStatements.S_mo_441060
import Mathlib

theorem OMA.aux_hit {X : Type} (R : Setoid X) (U : Set X) :
    OMA.S_mo_441060.hit R U = Quotient.mk R ⁻¹' (Quotient.mk R '' U) := by
  ext x
  simp only [OMA.S_mo_441060.hit, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, Quotient.sound (R.symm h)⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, R.symm (Quotient.exact h)⟩

theorem OMA.aux_qm {X : Type} [TopologicalSpace X] (R : Setoid X) :
    Topology.IsQuotientMap (Quotient.mk R) := isQuotientMap_quot_mk

theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  have hq := OMA.aux_qm R
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h U hU
      rw [← hq.isOpen_preimage, ← OMA.aux_hit]
      exact h U hU
    · intro h U hU
      rw [OMA.aux_hit, hq.isOpen_preimage]
      exact h U hU
  · constructor
    · intro h C hC
      rw [← hq.isClosed_preimage, ← OMA.aux_hit]
      exact h C hC
    · intro h C hC
      rw [OMA.aux_hit, hq.isClosed_preimage]
      exact h C hC
  · intro _ h
    refine ⟨fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | _ x =>
      rw [← hq.isClosed_preimage]
      have hx : Quotient.mk R ⁻¹' {Quotient.mk R x} = OMA.S_mo_441060.hit R {x} := by
        rw [OMA.aux_hit, Set.image_singleton]
      rw [hx]
      exact h _ isClosed_singleton
