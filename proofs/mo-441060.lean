import OMAStatements.S_mo_441060
import Mathlib
theorem OMA.hit_eq {X : Type} (R : Setoid X) (U : Set X) :
    OMA.S_mo_441060.hit R U = Quotient.mk R ⁻¹' (Quotient.mk R '' U) := by
  ext x
  simp only [OMA.S_mo_441060.hit, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, Quotient.sound (R.symm h)⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, R.symm (Quotient.exact h)⟩

theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  have hq : Topology.IsQuotientMap (Quotient.mk R) := isQuotientMap_quotient_mk'
  have hC : (∀ C : Set X, IsClosed C → IsClosed (OMA.S_mo_441060.hit R C)) ↔
      IsClosedMap (Quotient.mk R) := by
    constructor
    · intro h C hc
      rw [← hq.isClosed_preimage, ← OMA.hit_eq]
      exact h C hc
    · intro h C hc
      rw [OMA.hit_eq, hq.isClosed_preimage]
      exact h C hc
  refine ⟨?_, hC, ?_⟩
  · constructor
    · intro h U hu
      rw [← hq.isOpen_preimage, ← OMA.hit_eq]
      exact h U hu
    · intro h U hu
      rw [OMA.hit_eq, hq.isOpen_preimage]
      exact h U hu
  · intro _ h
    refine ⟨fun q => ?_⟩
    induction q using Quotient.ind with
    | _ x =>
      have : Quotient.mk R '' {x} = {Quotient.mk R x} := Set.image_singleton
      rw [← this]
      exact hC.mp h _ isClosed_singleton
