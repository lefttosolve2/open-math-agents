import OMAStatements.S_mo_439588
import Mathlib.SetTheory.Cardinal.Aleph

open OMA.S_mo_439588

theorem OMA.solution : type_of% @OMA.S_mo_439588.main := by
  intro I _
  constructor
  · intro hwf
    have : WellFoundedLT I := ⟨hwf⟩
    let c : I → Cardinal.{0} := fun i => Cardinal.aleph (Ordinal.typein ((· < ·) : I → I → Prop) i)
    refine ⟨fun i => Quotient.out (c i), fun i j hij => ?_⟩
    rw [Cardinal.mk_out, Cardinal.mk_out]
    exact Cardinal.aleph_lt_aleph.mpr (Ordinal.typein_lt_typein (· < ·) |>.mpr hij)
  · rintro ⟨X, hX⟩
    have hwf : WellFounded (InvImage (· < ·) (fun i => Cardinal.mk (X i))) :=
      InvImage.wf (fun i => Cardinal.mk (X i)) wellFounded_lt
    exact Subrelation.wf (fun hij => hX _ _ hij) hwf
