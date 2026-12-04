import OMAStatements.S_mo_173281
import Mathlib

open OMA.S_mo_173281 in
-- Part 1 is a group identity.
theorem OMA.conj_solves.{u} (G : Type u) [Group G] (u v : G) :
    solves (MulAut.conj u) (MulAut.conj u) u v (u * v) := by
  simp only [solves, MulAut.conj_apply]
  group

open OMA.S_mo_173281 in
-- Part 2 instantiates it in the free group, where the generators do not commute.
theorem OMA.solution : type_of% @OMA.S_mo_173281.main := by
  refine ⟨fun G _ u v => OMA.conj_solves G u v, ?_⟩
  refine ⟨MulAut.conj (FreeGroup.of true), MulAut.conj (FreeGroup.of true), FreeGroup.of true,
    FreeGroup.of false, FreeGroup.of true * FreeGroup.of false, Commute.refl _,
    OMA.conj_solves _ _ _, ?_⟩
  intro h
  have h2 := congrArg (FreeGroup.lift (fun b : Bool =>
    if b then (Equiv.swap (0 : Fin 3) 1) else (Equiv.swap (1 : Fin 3) 2))) h.eq
  simp only [map_mul, FreeGroup.lift_apply_of] at h2
  revert h2
  decide
