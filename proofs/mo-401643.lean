import OMAStatements.S_mo_401643

open CategoryTheory OMA.S_mo_401643

universe u v w

private theorem directed_hom (A B : FOneAlg.{v}) :
    Nonempty (A ⟶ B) ∨ Nonempty (B ⟶ A) := by
  classical
  rcases subsingleton_or_nontrivial A.carrier with h | h
  · let _inst := h
    right
    refine ⟨{ toFun := fun _ => (1 : A.carrier)
              map_zero' := Subsingleton.elim _ _
              map_one' := rfl
              map_mul' := by intros; simp }⟩
  · let _inst := h
    left
    refine ⟨{ toFun := fun x => if IsUnit x then (1 : B.carrier) else 0
              map_zero' := by rw [if_neg not_isUnit_zero]
              map_one' := by rw [if_pos isUnit_one]
              map_mul' := ?_ }⟩
    intro x y
    by_cases hx : IsUnit x <;> by_cases hy : IsUnit y <;> simp [IsUnit.mul_iff, hx, hy]

private theorem no_full_functor {C : Type u} [Category.{w} C] {A B : C}
    (hab : (A ⟶ B) → False) (hba : (B ⟶ A) → False) :
    ¬ ∃ F : C ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful := by
  rintro ⟨F, ⟨hF⟩⟩
  rcases directed_hom (F.obj A) (F.obj B) with hf | hg
  · obtain ⟨f⟩ := hf
    exact hab (hF.preimage f)
  · obtain ⟨g⟩ := hg
    exact hba (hF.preimage g)

private theorem contradict_cast {A B : Type u} [Semiring A] [Semiring B] (f : A →+* B)
    (n : ℕ) (hzero : (n : A) = 0) (hnonzero : (n : B) ≠ 0) : False := by
  apply hnonzero
  rw [← map_natCast f n, hzero, map_zero]

private theorem no_two_to_three (f : ULift.{u} (ZMod 2) →+* ULift.{u} (ZMod 3)) : False :=
  contradict_cast f 2 (by decide) (by decide)

private theorem no_three_to_two (f : ULift.{u} (ZMod 3) →+* ULift.{u} (ZMod 2)) : False :=
  contradict_cast f 3 (by decide) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_401643.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact no_full_functor (A := RingCat.of (ULift (ZMod 2))) (B := RingCat.of (ULift (ZMod 3)))
      (fun f => no_two_to_three f.hom) (fun f => no_three_to_two f.hom)
  · exact no_full_functor (A := SemiRingCat.of (ULift (ZMod 2))) (B := SemiRingCat.of (ULift (ZMod 3)))
      (fun f => no_two_to_three f.hom) (fun f => no_three_to_two f.hom)
  · exact no_full_functor (A := CommRingCat.of (ULift (ZMod 2))) (B := CommRingCat.of (ULift (ZMod 3)))
      (fun f => no_two_to_three f.hom) (fun f => no_three_to_two f.hom)
  · exact no_full_functor (A := CommSemiRingCat.of (ULift (ZMod 2)))
      (B := CommSemiRingCat.of (ULift (ZMod 3)))
      (fun f => no_two_to_three f.hom) (fun f => no_three_to_two f.hom)
