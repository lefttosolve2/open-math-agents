import OMAStatements.S_mo_321209
import Mathlib

/-!
# Proof for mo-321209: Eight invariant tensors in the adjoint tensor cube

Takes the two-dimensional abelian complex Lie algebra `L = Fin 2 → ℂ` with zero bracket.
Because `L` is nonzero and every Lie ideal of `L` is abelian, `LieAlgebra.IsSemisimple ℂ L` fails
immediately (no atomic ideal can be non-abelian, and without atomic ideals `sSup ∅ = ⊥ ≠ ⊤`).
Meanwhile the diagonal adjoint action on `L ⊗[ℂ] (L ⊗[ℂ] L)` vanishes identically, so
`LieModule.maxTrivSubmodule ℂ L (L ⊗[ℂ] (L ⊗[ℂ] L)) = ⊤`, which has dimension `2 * (2 * 2) = 8`.
-/

open scoped TensorProduct

/-- Proof of `OMA.S_mo_321209.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by
  let L := Fin 2 → ℂ
  let lieRing : LieRing L :=
    { bracket := fun _ _ => 0
      add_lie := fun _ _ _ => (add_zero 0).symm
      lie_add := fun _ _ _ => (add_zero 0).symm
      lie_self := fun _ => rfl
      leibniz_lie := fun _ _ _ => by simp }
  let _instLR : LieRing L := lieRing
  let lieAlgebra : LieAlgebra ℂ L :=
    { lie_smul := fun _ _ _ => (smul_zero _).symm }
  let _instLA : LieAlgebra ℂ L := lieAlgebra
  refine ⟨L, lieRing, lieAlgebra, inferInstance, ?_, ?_⟩
  · intro hss
    by_cases hex : ∃ I : LieIdeal ℂ L, IsAtom I
    · obtain ⟨I, hI⟩ := hex
      have hnonab := hss.non_abelian_of_isAtom I hI
      have habel : IsLieAbelian I :=
        ⟨fun a b => Subtype.ext (by change (0 : L) = 0; rfl)⟩
      exact hnonab habel
    · have hempty : {I : LieIdeal ℂ L | IsAtom I} = ∅ := by
        ext I
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hI
        exact hex ⟨I, hI⟩
      have htop : (⊤ : LieIdeal ℂ L) = ⊥ := by
        rw [← hss.sSup_atoms_eq_top, hempty, sSup_empty]
      have hne : (fun _ : Fin 2 => (1 : ℂ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      have hmem : (fun _ : Fin 2 => (1 : ℂ)) ∈ (⊥ : LieIdeal ℂ L) := by
        rw [← htop]; trivial
      exact hne hmem
  · have htriv : ∀ (x : L) (t : L ⊗[ℂ] (L ⊗[ℂ] L)), ⁅x, t⁆ = 0 := by
      intro x t
      induction t using TensorProduct.induction_on with
      | zero => exact lie_zero x
      | add t₁ t₂ ht₁ ht₂ => rw [lie_add, ht₁, ht₂, add_zero]
      | tmul a bc =>
        induction bc using TensorProduct.induction_on with
        | zero => simp
        | add bc₁ bc₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add, lie_add, h₁, h₂, add_zero]
        | tmul b c =>
          change ⁅x, a⁆ ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c) + a ⊗ₜ[ℂ] (⁅x, b⁆ ⊗ₜ[ℂ] c + b ⊗ₜ[ℂ] ⁅x, c⁆) = 0
          have hx : ∀ y : L, ⁅x, y⁆ = 0 := fun _ => rfl
          simp [hx]
    let invSub := LieModule.maxTrivSubmodule ℂ L (L ⊗[ℂ] (L ⊗[ℂ] L))
    let eInv : ↥invSub ≃ₗ[ℂ] (L ⊗[ℂ] (L ⊗[ℂ] L)) :=
      { toFun := Subtype.val
        invFun := fun t => ⟨t, fun x => htriv x t⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eInv.finrank_eq, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      Module.finrank_fin_fun]
