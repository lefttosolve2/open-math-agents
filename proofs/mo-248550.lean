import OMAStatements.S_mo_248550

namespace OMA.P_mo_248550

open OMA.S_mo_248550 CategoryTheory CategoryTheory.Limits

theorem solution : type_of% @OMA.S_mo_248550.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Small.{w} (Skeleton C) ↔ ∃ (ι : Type w) (X : ι → C), ∀ Y, ∃ i, Nonempty (X i ≅ Y)
    intro C _ _
    constructor
    · intro hsmall
      obtain ⟨ι, ⟨e⟩⟩ := hsmall
      let X : ι → C := fun i => (Quotient.out (e.symm i : Quotient (isIsomorphicSetoid C)))
      refine ⟨ι, X, fun Y => ?_⟩
      let sY : Skeleton C := Quotient.mk (isIsomorphicSetoid C) Y
      refine ⟨e sY, ?_⟩
      have hq : Quotient.mk (isIsomorphicSetoid C) (X (e sY)) =
          Quotient.mk (isIsomorphicSetoid C) Y := by
        dsimp only [X]
        rw [e.symm_apply_apply]
        exact Quotient.out_eq (sY : Quotient (isIsomorphicSetoid C))
      exact Quotient.exact hq
    · rintro ⟨ι, X, hsurj⟩
      let f : ι → Skeleton C := fun i => Quotient.mk (isIsomorphicSetoid C) (X i)
      have hf : Function.Surjective f := fun s => by
        induction s using Quotient.inductionOn with
        | h Y =>
          obtain ⟨i, hi⟩ := hsurj Y
          exact ⟨i, Quotient.sound hi⟩
      exact small_of_surjective hf
  · -- Part 2: Small.{w} C ↔ Small.{w} (Skeleton C) ∧ ∀ Y, Small.{w} {X : C // Nonempty (X ≅ Y)}
    intro C _
    constructor
    · intro hsmall
      refine ⟨small_of_surjective (f := fun X : C => (Quotient.mk (isIsomorphicSetoid C) X : Skeleton C))
        Quotient.mk_surjective, fun Y => inferInstance⟩
    · rintro ⟨hskel, hfiber⟩
      let e : C ≃ Σ s : Skeleton C,
          {X : C // Nonempty (X ≅ Quotient.out (s : Quotient (isIsomorphicSetoid C)))} :=
        { toFun := fun X =>
            ⟨(Quotient.mk (isIsomorphicSetoid C) X : Skeleton C),
              ⟨X, (Quotient.exact (Quotient.out_eq (Quotient.mk (isIsomorphicSetoid C) X)).symm :
                Nonempty (X ≅ _))⟩⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨s, ⟨X, hX⟩⟩ => by
            have hs : (Quotient.mk (isIsomorphicSetoid C) X : Skeleton C) = s := by
              rw [← Quotient.out_eq (s : Quotient (isIsomorphicSetoid C))]
              exact Quotient.sound hX
            subst hs
            rfl }
      let _ : ∀ s : Skeleton C,
          Small.{_} {X : C // Nonempty (X ≅ Quotient.out (s : Quotient (isIsomorphicSetoid C)))} :=
        fun s => hfiber (Quotient.out (s : Quotient (isIsomorphicSetoid C)))
      exact small_of_injective e.injective
  · -- Part 3: Ordinal.{w} is locally small, has pullbacks, and ¬ Small.{w} (Skeleton Ordinal.{w})
    refine ⟨inferInstance, ?_, ?_⟩
    · let _ : ∀ {X Y Z : Ordinal} (f : X ⟶ Z) (g : Y ⟶ Z), HasLimit (cospan f g) := fun {X Y Z} f g =>
        ⟨⟨⟨PullbackCone.mk (W := min X Y) (homOfLE (min_le_left X Y)) (homOfLE (min_le_right X Y))
            (Subsingleton.elim _ _),
          PullbackCone.IsLimit.mk _
            (fun s => homOfLE (le_min (leOfHom s.fst) (leOfHom s.snd)))
            (fun _ => Subsingleton.elim _ _)
            (fun _ => Subsingleton.elim _ _)
            (fun _ _ _ _ => Subsingleton.elim _ _)⟩⟩⟩
      exact hasPullbacks_of_hasLimit_cospan Ordinal
    · intro hsmall
      have hinj : Function.Injective
          (fun a => (Quotient.mk (isIsomorphicSetoid Ordinal) a : Skeleton Ordinal)) := by
        intro a b hab
        obtain ⟨iso⟩ := Quotient.exact hab
        exact le_antisymm (leOfHom iso.hom) (leOfHom iso.inv)
      exact not_small_ordinal (@small_of_injective _ _ hsmall _ hinj)

end OMA.P_mo_248550

theorem OMA.solution : type_of% @OMA.S_mo_248550.main :=
  OMA.P_mo_248550.solution
