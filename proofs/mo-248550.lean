import OMAStatements.S_mo_248550
import Mathlib
open CategoryTheory CategoryTheory.Limits

universe u v w

namespace OMA.X_mo_248550

theorem p1 (C : Type u) [Category.{v} C] :
      Small.{w} (Skeleton C) ↔
        (∃ (ι : Type w) (X : ι → C), ∀ Y : C, ∃ i, Nonempty (X i ≅ Y)) := by
  constructor
  · intro h
    obtain ⟨ι, ⟨e⟩⟩ := h.equiv_small
    refine ⟨ι, fun i => (fromSkeleton C).obj (e.symm i), fun Y => ⟨e (toSkeleton Y), ?_⟩⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨fromSkeletonToSkeletonIso Y⟩
  · rintro ⟨ι, X, hX⟩
    refine small_of_surjective (f := fun i => toSkeleton (X i)) ?_
    intro s
    obtain ⟨i, ⟨φ⟩⟩ := hX ((fromSkeleton C).obj s)
    exact ⟨i, (congr_toSkeleton_of_iso φ).trans (toSkeleton_fromSkeleton_obj s)⟩

theorem p2 (C : Type u) [Category.{v} C] :
      Small.{w} C ↔ Small.{w} (Skeleton C) ∧
        ∀ Y : C, Small.{w} {X : C // Nonempty (X ≅ Y)} := by
  constructor
  · intro h
    refine ⟨small_of_surjective (f := fun X : C => toSkeleton X) ?_, fun Y => inferInstance⟩
    intro s; exact ⟨_, toSkeleton_fromSkeleton_obj s⟩
  · rintro ⟨h1, h2⟩
    have : Small.{w} (Σ s : Skeleton C, {X : C // Nonempty (X ≅ (fromSkeleton C).obj s)}) :=
      inferInstance
    refine small_of_surjective (f := fun p : (Σ s : Skeleton C, {X : C // Nonempty (X ≅ (fromSkeleton C).obj s)}) => p.2.1) ?_
    intro X
    exact ⟨⟨toSkeleton X, X, ⟨(fromSkeletonToSkeletonIso X).symm⟩⟩, rfl⟩

theorem p3a : LocallySmall.{w} Ordinal.{w} := inferInstance

theorem p3b : HasPullbacks Ordinal.{w} := by
  exact ⟨fun F => (Preorder.hasLimit_iff_hasGLB F).mpr ⟨_, isGLB_csInf (Set.range_nonempty _) (OrderBot.bddBelow _)⟩⟩

theorem p3c : ¬ Small.{w} (Skeleton Ordinal.{w}) := by
  intro h
  apply not_small_ordinal.{w, w}
  refine small_of_injective (f := fun a : Ordinal.{w} => toSkeleton a) ?_
  intro a b hab
  obtain ⟨φ⟩ := toSkeleton_eq_toSkeleton_iff.mp hab
  exact le_antisymm φ.hom.le φ.inv.le

end OMA.X_mo_248550

theorem OMA.solution : type_of% @OMA.S_mo_248550.main :=
  ⟨fun C _ _ => OMA.X_mo_248550.p1 C, fun C _ => OMA.X_mo_248550.p2 C,
    OMA.X_mo_248550.p3a, OMA.X_mo_248550.p3b, OMA.X_mo_248550.p3c⟩
