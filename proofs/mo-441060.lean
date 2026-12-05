import OMAStatements.S_mo_441060
import Mathlib

/-!
The saturation hit R U equals the preimage of the image of U under the quotient map. Since the
quotient map is coinducing, a set of the quotient is open (closed) iff its preimage is, which gives
the two equivalences. For T1: singletons of the quotient are images of closed singletons.
-/

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  have key : ∀ U : Set X,
      OMA.S_mo_441060.hit R U = Quotient.mk R ⁻¹' (Quotient.mk R '' U) := by
    intro U
    ext x
    constructor
    · rintro ⟨u, hu, hxu⟩
      exact ⟨u, hu, Quotient.sound (R.iseqv.symm hxu)⟩
    · rintro ⟨u, hu, hux⟩
      exact ⟨u, hu, R.iseqv.symm (Quotient.exact hux)⟩
  have hq : IsCoinducing (Quotient.mk R) := isQuotientMap_quotient_mk'.isCoinducing
  have hC : (∀ C : Set X, IsClosed C → IsClosed (OMA.S_mo_441060.hit R C)) ↔
      IsClosedMap (Quotient.mk R) := by
    constructor
    · intro h C hC
      rw [← hq.isClosed_preimage, ← key]
      exact h C hC
    · intro h C hC
      rw [key]
      exact hq.isClosed_preimage.mpr (h C hC)
  refine ⟨?_, hC, ?_⟩
  · constructor
    · intro h U hU
      rw [← hq.isOpen_preimage, ← key]
      exact h U hU
    · intro h U hU
      rw [key]
      exact hq.isOpen_preimage.mpr (h U hU)
  · intro _ h
    refine ⟨fun a => ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    have hx := hC.mp h {x} isClosed_singleton
    rwa [Set.image_singleton] at hx
