import OMAStatements.S_mo_248550
import Mathlib

namespace OMA.S_mo_248550.Proof

open CategoryTheory CategoryTheory.Limits

universe u v w

/-!
Proof of `OMA.S_mo_248550.main`: universe-smallness characterizations for the
skeleton and object type of a category, together with the ordinal category
counterexample (`Ordinal.{w}`).
-/

private lemma main_proof :
    (∀ (C : Type u) [Category.{v} C] [LocallySmall.{w} C],
      Small.{w} (Skeleton C) ↔
        (∃ (ι : Type w) (X : ι → C), ∀ Y : C, ∃ i, Nonempty (X i ≅ Y))) ∧
    (∀ (C : Type u) [Category.{v} C],
      Small.{w} C ↔ Small.{w} (Skeleton C) ∧
        ∀ Y : C, Small.{w} {X : C // Nonempty (X ≅ Y)}) ∧
    (LocallySmall.{w} Ordinal.{w} ∧ HasPullbacks Ordinal.{w} ∧
      ¬ Small.{w} (Skeleton Ordinal.{w})) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _
    constructor
    · intro hSk
      refine ⟨Shrink.{w} (Skeleton C),
        fun i => (fromSkeleton C).obj ((equivShrink.{w} (Skeleton C)).symm i),
        fun Y => ?_⟩
      refine ⟨equivShrink.{w} (Skeleton C) (toSkeleton Y), ⟨?_⟩⟩
      simpa using fromSkeletonToSkeletonIso Y
    · rintro ⟨ι, X, h⟩
      refine small_of_surjective (f := fun i => toSkeleton (X i)) fun q => ?_
      obtain ⟨i, ⟨e⟩⟩ := h ((fromSkeleton C).obj q)
      exact ⟨i, (congr_toSkeleton_of_iso e).trans (toSkeleton_fromSkeleton_obj q)⟩
  · intro C _
    constructor
    · intro hC
      exact ⟨small_of_surjective (f := toSkeleton) fun q =>
          ⟨(fromSkeleton C).obj q, toSkeleton_fromSkeleton_obj q⟩,
        fun Y => small_of_injective Subtype.coe_injective⟩
    · rintro ⟨hSk, hFib⟩
      have : Small.{w} (Skeleton C) := hSk
      have : ∀ q : Skeleton C,
          Small.{w} {X : C // Nonempty (X ≅ (fromSkeleton C).obj q)} :=
        fun q => hFib ((fromSkeleton C).obj q)
      let g : C → Σ q : Skeleton C, {X : C // Nonempty (X ≅ (fromSkeleton C).obj q)} :=
        fun X => ⟨toSkeleton X, ⟨X, ⟨(fromSkeletonToSkeletonIso X).symm⟩⟩⟩
      exact small_of_injective (f := g)
        (Function.LeftInverse.injective
          (g := fun p : Σ q : Skeleton C, {X : C // Nonempty (X ≅ (fromSkeleton C).obj q)} =>
            p.2.1)
          fun _ => rfl)
  · refine ⟨⟨fun _ _ => small_subsingleton _⟩, ?_, ?_⟩
    · refine @hasPullbacks_of_hasLimit_cospan Ordinal.{w} _ fun {X Y Z} f g => HasLimit.mk ?_
      refine
        { cone := PullbackCone.mk (homOfLE (min_le_left X Y)) (homOfLE (min_le_right X Y))
            (Subsingleton.elim _ _)
          isLimit := PullbackCone.isLimitAux' _ fun s =>
            ⟨homOfLE (le_min (leOfHom s.fst) (leOfHom s.snd)),
              Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }
    · intro hSk
      have : Small.{w} (Skeleton Ordinal.{w}) := hSk
      have hinj : Function.Injective (toSkeleton : Ordinal.{w} → Skeleton Ordinal.{w}) := by
        intro α β h
        obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp h
        exact le_antisymm (leOfHom e.hom) (leOfHom e.inv)
      exact not_small_ordinal.{w, w} (small_of_injective hinj)

end OMA.S_mo_248550.Proof

theorem OMA.solution : type_of% @OMA.S_mo_248550.main :=
  OMA.S_mo_248550.Proof.main_proof
