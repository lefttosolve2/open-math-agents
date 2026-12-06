import OMAStatements.S_mo_343787

open OMA.S_mo_343787 CategoryTheory
open scoped DirectSum OMA.S_mo_343787

theorem OMA.solution : type_of% @OMA.S_mo_343787.main := by
  intro A _ F _ C _ φ
  classical
  let H := relationSubgroup F
  let i (a : A) := DirectSum.of (Fiber F) a
  let q := QuotientAddGroup.mk' H
  let f := DirectSum.toAddMonoid φ
  have hfi (a : A) (t : Fiber F a) : f (i a t) = φ a t :=
    DirectSum.toAddMonoid_of φ a t
  have hrel (a b : A) (t : Fiber F (a+b)) :
      i (a+b) t - (i a (split F a b t).1 + i b (split F a b t).2) ∈ H :=
    AddSubgroup.subset_closure ⟨a,b,t,rfl⟩
  have hinc (a : A) (t : Fiber F a) : inclusion F a t = q (i a t) := rfl
  constructor
  · intro h
    have hker : H ≤ f.ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨a,b,t,rfl⟩
      change f (i (a+b) t - (i a (split F a b t).1 + i b (split F a b t).2)) = 0
      rw [map_sub, map_add, hfi, hfi, hfi, h, sub_self]
    let L := QuotientAddGroup.lift H f hker
    have hL (a : A) (t : Fiber F a) : L (inclusion F a t) = φ a t := by
      rw [hinc]
      exact (QuotientAddGroup.lift_mk' H hker _).trans (hfi a t)
    refine ⟨L, hL, fun T hT => ?_⟩
    have he : T.comp q = L.comp q := by
      apply DirectSum.addHom_ext
      intro a t
      change T (q (i a t)) = L (q (i a t))
      rw [← hinc, hT, hL]
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective H x
    exact DFunLike.congr_fun he z
  · rintro ⟨L,hL,_⟩ a b t
    have hz := (QuotientAddGroup.eq_zero_iff _).mpr (hrel a b t)
    change q (i (a+b) t - (i a (split F a b t).1 + i b (split F a b t).2)) = 0 at hz
    rw [map_sub, sub_eq_zero, map_add, ← hinc, ← hinc, ← hinc] at hz
    simpa only [map_add, hL] using congrArg L hz
