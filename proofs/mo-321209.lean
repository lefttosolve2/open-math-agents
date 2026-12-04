import OMAStatements.S_mo_321209
import Mathlib

open scoped TensorProduct

private abbrev L2 := Fin 2 → ℂ

private instance instLieRingL2 : LieRing L2 := LieRing.ofAssociativeRing

private instance : IsLieAbelian L2 :=
  isMulCommutative_iff_isLieAbelian.mp ⟨⟨mul_comm⟩⟩

private theorem lie_tensor_zero {M N : Type} [AddCommGroup M] [Module ℂ M] [LieRingModule L2 M]
    [LieModule ℂ L2 M] [AddCommGroup N] [Module ℂ N] [LieRingModule L2 N] [LieModule ℂ L2 N]
    (hM : ∀ (x : L2) (m : M), ⁅x, m⁆ = 0) (hN : ∀ (x : L2) (n : N), ⁅x, n⁆ = 0)
    (x : L2) (t : M ⊗[ℂ] N) : ⁅x, t⁆ = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => simp [TensorProduct.LieModule.lie_tmul_right, hM, hN]
  | add a b ha hb => simp [lie_add, ha, hb]

private theorem triv1 (x m : L2) : ⁅x, m⁆ = 0 := LieModule.IsTrivial.trivial x m

private theorem triv3 (x : L2) (t : L2 ⊗[ℂ] (L2 ⊗[ℂ] L2)) : ⁅x, t⁆ = 0 :=
  lie_tensor_zero triv1 (lie_tensor_zero triv1 triv1) x t

private theorem notSS : ¬ LieAlgebra.IsSemisimple ℂ L2 := by
  intro h
  have := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian (R := ℂ) (L := L2)
  exact not_subsingleton L2 this

private theorem rank8 :
    Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ L2 (L2 ⊗[ℂ] (L2 ⊗[ℂ] L2))) = 8 := by
  have htop : LieModule.maxTrivSubmodule ℂ L2 (L2 ⊗[ℂ] (L2 ⊗[ℂ] L2)) = ⊤ := by
    rw [← LieModule.isTrivial_iff_max_triv_eq_top]
    exact ⟨triv3⟩
  rw [htop]
  have h1 : Module.finrank ℂ (⊤ : LieSubmodule ℂ L2 (L2 ⊗[ℂ] (L2 ⊗[ℂ] L2))) =
      Module.finrank ℂ (⊤ : Submodule ℂ (L2 ⊗[ℂ] (L2 ⊗[ℂ] L2))) := rfl
  rw [h1, finrank_top, Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_fin_fun]

theorem OMA.solution : type_of% @OMA.S_mo_321209.main :=
  ⟨L2, inferInstance, inferInstance, inferInstance, notSS, rank8⟩
