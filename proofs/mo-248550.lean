import OMAStatements.S_mo_248550

open OMA.S_mo_248550
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_248550.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _
    constructor
    · intro h
      refine ⟨Shrink (Skeleton C), fun i => (fromSkeleton C).obj ((equivShrink _).symm i), ?_⟩
      intro Y
      refine ⟨equivShrink _ (toSkeleton Y), ?_⟩
      simpa using (toSkeleton_eq_iff (X := Y) (Y := toSkeleton Y)).mp rfl |>.map Iso.symm
    · rintro ⟨ι, X, hX⟩
      apply small_of_surjective (f := fun i : ι => toSkeleton (X i))
      intro Y
      obtain ⟨i, ⟨e⟩⟩ := hX ((fromSkeleton C).obj Y)
      exact ⟨i, (congr_toSkeleton_of_iso e).trans (toSkeleton_fromSkeleton_obj Y)⟩
  · intro C _
    constructor
    · intro h
      refine ⟨small_of_surjective (f := toSkeleton) ?_, fun Y =>
        small_of_injective (f := Subtype.val) Subtype.val_injective⟩
      intro Z
      exact ⟨(fromSkeleton C).obj Z, toSkeleton_fromSkeleton_obj Z⟩
    · rintro ⟨hq, hc⟩
      have hf (Z : Skeleton C) : Small {X : C // toSkeleton X = Z} := by
        have := hc ((fromSkeleton C).obj Z)
        apply small_of_injective (f := fun X : {X : C // toSkeleton X = Z} =>
          (⟨X.val, toSkeleton_eq_iff.mp X.property⟩ :
            {X : C // Nonempty (X ≅ (fromSkeleton C).obj Z)}))
        intro X Y he
        exact Subtype.ext (congrArg (fun P : {X : C // Nonempty (X ≅ (fromSkeleton C).obj Z)} => P.val) he)
      exact small_of_injective (Equiv.sigmaFiberEquiv (@toSkeleton C _)).symm.injective
  · refine ⟨inferInstance, ?_, ?_⟩
    · refine @hasPullbacks_of_hasLimit_cospan _ _ ?_
      intro X Y Z f g
      let fst : min X Y ⟶ X := homOfLE (min_le_left _ _)
      let snd : min X Y ⟶ Y := homOfLE (min_le_right _ _)
      have eq : fst ≫ f = snd ≫ g := Subsingleton.elim _ _
      exact ⟨⟨PullbackCone.mk fst snd eq, PullbackCone.IsLimit.mk eq
        (fun s => homOfLE (le_min (leOfHom s.fst) (leOfHom s.snd)))
        (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
        (fun _ _ _ _ => Subsingleton.elim _ _)⟩⟩
    · intro h
      apply not_small_ordinal
      apply small_of_injective (f := toSkeleton)
      intro X Y eq
      obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp eq
      exact le_antisymm (leOfHom e.hom) (leOfHom e.inv)
