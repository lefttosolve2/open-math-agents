import OMAStatements.S_mo_321209
open OMA.S_mo_321209
open scoped TensorProduct
namespace OMAAux_S_mo_321209
open scoped TensorProduct
theorem main_aux :
    ∃ (L : Type) (lieRing : LieRing L),
      letI : LieRing L := lieRing
      ∃ lieAlgebra : LieAlgebra ℂ L,
        letI : LieAlgebra ℂ L := lieAlgebra
        Module.Finite ℂ L ∧ ¬ LieAlgebra.IsSemisimple ℂ L ∧
          Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ L (L ⊗[ℂ] (L ⊗[ℂ] L))) = 8  := by
  refine ⟨ℂ × ℂ, LieRing.ofAssociativeRing, ?_⟩
  letI : LieRing (ℂ × ℂ) := LieRing.ofAssociativeRing
  refine ⟨LieAlgebra.ofAssociativeAlgebra, ?_⟩
  letI : LieAlgebra ℂ (ℂ × ℂ) := LieAlgebra.ofAssociativeAlgebra
  have hz : ∀ x y : ℂ × ℂ, ⁅x, y⁆ = 0 := by
    intro x y
    rw [Ring.lie_def, mul_comm, sub_self]
  refine ⟨inferInstance, ?_, ?_⟩
  · intro hs
    have h1 : LieAlgebra.center ℂ (ℂ × ℂ) = ⊥ := LieAlgebra.center_eq_bot ℂ (ℂ × ℂ)
    have h2 : ((1, 0) : ℂ × ℂ) ∈ LieAlgebra.center ℂ (ℂ × ℂ) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro x
      exact hz _ _
    rw [h1] at h2
    have h3 := congrArg Prod.fst ((LieSubmodule.mem_bot _).1 h2)
    exact one_ne_zero (α := ℂ) h3
  · have h2 : ∀ (x : ℂ × ℂ) (m : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)), ⁅x, m⁆ = 0 := by
      intro x m
      induction m using TensorProduct.induction_on with
      | zero => exact lie_zero _
      | tmul a b => rw [TensorProduct.LieModule.lie_tmul_right, hz, hz, TensorProduct.zero_tmul,
          TensorProduct.tmul_zero, add_zero]
      | add a b ha hb => rw [lie_add, ha, hb, add_zero]
    have h3 : ∀ (x : ℂ × ℂ) (m : (ℂ × ℂ) ⊗[ℂ] ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ))), ⁅x, m⁆ = 0 := by
      intro x m
      induction m using TensorProduct.induction_on with
      | zero => exact lie_zero _
      | tmul a b => rw [TensorProduct.LieModule.lie_tmul_right, hz, h2, TensorProduct.zero_tmul,
          TensorProduct.tmul_zero, add_zero]
      | add a b ha hb => rw [lie_add, ha, hb, add_zero]
    have h4 : LieModule.maxTrivSubmodule ℂ (ℂ × ℂ)
        ((ℂ × ℂ) ⊗[ℂ] ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ))) = ⊤ := by
      rw [eq_top_iff]
      intro m _
      rw [LieModule.mem_maxTrivSubmodule]
      exact fun x => h3 x m
    rw [h4]
    show Module.finrank ℂ (⊤ : Submodule ℂ ((ℂ × ℂ) ⊗[ℂ] ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)))) = 8
    rw [finrank_top, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      Module.finrank_prod, Module.finrank_self]
end OMAAux_S_mo_321209

theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by exact @OMAAux_S_mo_321209.main_aux
