import OMAStatements.S_mo_248550

-- Problem: mo-248550
-- Credit: @akeybl (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_248550.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C _ _
    constructor
    · intro hs
      refine ⟨Shrink (Skeleton C),
        fun i => (fromSkeleton C).obj ((equivShrink (Skeleton C)).symm i), ?_⟩
      intro Y
      refine ⟨equivShrink (Skeleton C) (toSkeleton Y), ?_⟩
      show Nonempty ((fromSkeleton C).obj
        ((equivShrink (Skeleton C)).symm (equivShrink (Skeleton C) (toSkeleton Y))) ≅ Y)
      rw [Equiv.symm_apply_apply]
      exact ⟨fromSkeletonToSkeletonIso Y⟩
    · rintro ⟨ι, X, hX⟩
      refine small_of_surjective (f := fun i : ι => toSkeleton (X i)) ?_
      intro s
      obtain ⟨i, ⟨e⟩⟩ := hX ((fromSkeleton C).obj s)
      exact ⟨i, (congr_toSkeleton_of_iso e).trans (toSkeleton_fromSkeleton_obj s)⟩
  · intro C _
    constructor
    · intro hs
      exact ⟨small_of_surjective (f := fun Y : C => toSkeleton Y)
        (fun s => ⟨_, toSkeleton_fromSkeleton_obj s⟩), fun Y => inferInstance⟩
    · rintro ⟨hs, hY⟩
      refine small_of_surjective
        (α := Σ s : Skeleton C, {X : C // Nonempty (X ≅ (fromSkeleton C).obj s)})
        (f := fun p => p.2.1) ?_
      intro Y
      exact ⟨⟨toSkeleton Y, Y, ⟨(fromSkeletonToSkeletonIso Y).symm⟩⟩, rfl⟩
  · exact ⟨fun X Y => inferInstance⟩
  · have hlim : ∀ {X Y Z : Ordinal} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) := by
      intro X Y Z f g
      exact HasLimit.mk ⟨_, PullbackCone.IsLimit.mk
        (fst := homOfLE (min_le_left X Y)) (snd := homOfLE (min_le_right X Y))
        (Subsingleton.elim _ _)
        (fun s => homOfLE (le_min (leOfHom s.fst) (leOfHom s.snd)))
        (fun s => Subsingleton.elim _ _) (fun s => Subsingleton.elim _ _)
        (fun s m _ _ => Subsingleton.elim _ _)⟩
    exact @hasPullbacks_of_hasLimit_cospan _ _ hlim
  · intro hs
    have hinj : Function.Injective (fun a : Ordinal => toSkeleton a) := by
      intro a b hab
      obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp hab
      exact le_antisymm (leOfHom e.hom) (leOfHom e.inv)
    have hsm := small_of_injective hinj
    exact not_small_ordinal.{_, 0} hsm
