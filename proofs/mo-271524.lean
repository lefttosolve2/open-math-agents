import OMAStatements.S_mo_271524

namespace OMA.P_mo_271524

open OMA.S_mo_271524 NumberField IntermediateField

variable {K : Type} [Field K] [NumberField K] {I : Subgroup (Ideals K)}
    (A : ArtinMaps K I)

private theorem kernel_order {L M : A.eligible} :
    L.val ≤ M.val ↔ (A.artin M).ker ≤ (A.artin L).ker := by
  constructor
  · intro h a ha
    rw [MonoidHom.mem_ker] at ha ⊢
    ext x
    have hM (y : M.val) : ((A.artin M a y : M.val) : AlgebraicClosure K) =
        (1 : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) y := by simp [ha]
    simpa using A.restricts h 1 a hM x
  · intro h
    let T : A.eligible := ⟨L.val ⊔ M.val, A.compositum L M⟩
    have hfix : M.val.fixingSubgroup ≤ L.val.fixingSubgroup := by
      intro σ hσ
      have : IsGalois K T.val := A.galois T
      obtain ⟨a, ha⟩ := A.surjective T (AlgEquiv.restrictNormalHom T.val σ)
      have hT (x : T.val) : ((A.artin T a x : T.val) : AlgebraicClosure K) = σ x := by
        rw [ha, AlgEquiv.restrictNormalHom_apply]
      have hmT : M.val ≤ T.val := le_sup_right
      have hlT : L.val ≤ T.val := le_sup_left
      have haM : a ∈ (A.artin M).ker := by
        rw [MonoidHom.mem_ker]
        ext x
        exact (A.restricts hmT σ a hT x).trans
          ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x x.property)
      have haL := MonoidHom.mem_ker.mp (h haM)
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h' := A.restricts hlT σ a hT ⟨x, hx⟩
      simpa [haL] using h'.symm
    simpa only [InfiniteGalois.fixedField_fixingSubgroup] using
      (IntermediateField.fixedField_antitone hfix)

theorem solve (P : Subgroup I)
    (hTakagi : ∀ H : Congruence P, ∃ L : Admitted A P, (A.artin L.val).ker = H.val) :
    (∀ L M : Admitted A P, L.val.val ≤ M.val.val ↔
      (A.artin M.val).ker ≤ (A.artin L.val).ker) ∧
    Function.Bijective (fun L : Admitted A P => (⟨(A.artin L.val).ker, L.property⟩ : Congruence P)) := by
  refine ⟨fun _ _ => kernel_order A, ?_, ?_⟩
  · intro L M h
    apply Subtype.ext
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    exact le_antisymm ((kernel_order A).mpr h'.ge) ((kernel_order A).mpr h'.le)
  · intro H
    obtain ⟨L, hL⟩ := hTakagi H
    exact ⟨L, Subtype.ext hL⟩

end OMA.P_mo_271524

theorem OMA.solution : type_of% @OMA.S_mo_271524.main := by
  intro K _ _ I A P hTakagi
  exact OMA.P_mo_271524.solve A P hTakagi
