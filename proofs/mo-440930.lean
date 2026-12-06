import OMAStatements.S_mo_440930

/-!
Proof of `OMA.S_mo_440930.main`:
Take `C := ModuleCat.{0} ℚ`, which is a bicomplete closed symmetric monoidal category
(`SymmetricCategory`, `MonoidalClosed`, `HasLimits`, `HasColimits`).
Choose `a` to be the standard monoidal associator `(A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)` and
`u` to be the left unitor `𝟙_ C ⊗ M ≅ M` composed with `-𝟙 M`.
Taking `A := 𝟙_ C` and `M := ModuleCat.of ℚ ℚ`, the triangle identity turns the left-hand
side of the right-unit diagram into `-((ρ_ A).hom ▷ M)`, which cannot equal `(ρ_ A).hom ▷ M`
since `-1 ≠ 1` in `ℚ`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.Proof_mo_440930

private noncomputable def stdAssoc :
    leftAssocTensor (ModuleCat.{0} ℚ) ≅ rightAssocTensor (ModuleCat.{0} ℚ) :=
  NatIso.ofComponents
    (fun X => α_ X.1 X.2.1 X.2.2)
    (fun {X Y} f => by
      dsimp [leftAssocTensor, rightAssocTensor]
      simp)

private noncomputable def negLeftUnitor :
    tensorUnitLeft (ModuleCat.{0} ℚ) ≅ 𝟭 (ModuleCat.{0} ℚ) :=
  NatIso.ofComponents
    (fun M =>
      { hom := (λ_ M).hom ≫ (-𝟙 M)
        inv := (-𝟙 M) ≫ (λ_ M).inv
        hom_inv_id := by simp
        inv_hom_id := by simp })
    (fun {M N} f => by
      dsimp [tensorUnitLeft]
      simp)

end OMA.Proof_mo_440930

theorem OMA.solution : type_of% @OMA.S_mo_440930.main := by
  refine ⟨ModuleCat.{0} ℚ, inferInstance, inferInstance,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ?_⟩
  let A : ModuleCat.{0} ℚ := 𝟙_ (ModuleCat.{0} ℚ)
  let M : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  refine ⟨OMA.Proof_mo_440930.stdAssoc, OMA.Proof_mo_440930.negLeftUnitor, A, M, ?_⟩
  intro heq
  have hlhs :
      OMA.Proof_mo_440930.stdAssoc.hom.app (A, 𝟙_ (ModuleCat.{0} ℚ), M) ≫
        (A ◁ OMA.Proof_mo_440930.negLeftUnitor.hom.app M) =
      -((ρ_ A).hom ▷ M) := by
    change (α_ A (𝟙_ (ModuleCat.{0} ℚ)) M).hom ≫ (A ◁ ((λ_ M).hom ≫ (-𝟙 M))) = -((ρ_ A).hom ▷ M)
    have hwneg : A ◁ (-𝟙 M) = -𝟙 (A ⊗ M) := by
      apply ModuleCat.hom_ext
      ext x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a m =>
          simp
          first
          | exact TensorProduct.tmul_neg a m
          | exact (TensorProduct.tmul_neg a m).trans (TensorProduct.neg_tmul a m).symm
      | add x y hx hy => simp [hx, hy, add_comm]
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, MonoidalCategory.triangle,
      hwneg, Preadditive.comp_neg, Category.comp_id]
  rw [hlhs] at heq
  have hneg_id : -𝟙 (A ⊗ M) = 𝟙 (A ⊗ M) := by
    let f : (A ⊗ 𝟙_ (ModuleCat.{0} ℚ)) ⊗ M ≅ A ⊗ M := asIso ((ρ_ A).hom ▷ M)
    have hf : (-f.hom) = f.hom := heq
    have := congrArg (fun g => f.inv ≫ g) hf
    simpa [f] using this
  have hneg_M : -𝟙 M = 𝟙 M := by
    have := congrArg (fun g => (λ_ M).inv ≫ g ≫ (λ_ M).hom) hneg_id
    simpa [A] using this
  have hval : (-1 : ℚ) = 1 := by
    have h1 := congrArg (fun (g : M ⟶ M) => g (1 : ℚ)) hneg_M
    simpa [M] using h1
  norm_num at hval
