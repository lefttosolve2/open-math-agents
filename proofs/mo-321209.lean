import OMAStatements.S_mo_321209
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by
  letI lr : LieRing (ℂ × ℂ) := LieRing.ofAssociativeRing
  letI la : LieAlgebra ℂ (ℂ × ℂ) := LieAlgebra.ofAssociativeAlgebra
  have hab : IsLieAbelian (ℂ × ℂ) := ⟨fun x y => by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]⟩
  refine ⟨ℂ × ℂ, lr, la, inferInstance, ?_, ?_⟩
  · intro hss
    haveI := hss
    have hsub : Subsingleton (ℂ × ℂ) :=
      LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian ℂ (ℂ × ℂ)
    exact absurd (Subsingleton.elim ((1 : ℂ), (0 : ℂ)) (0, 0)) (by simp)
  · have h2 : LieModule.IsTrivial (ℂ × ℂ) ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) := by
      refine ⟨fun x m => ?_⟩
      induction m using TensorProduct.induction_on with
      | zero => exact lie_zero x
      | tmul a b =>
        rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero, trivial_lie_zero,
          TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
      | add a b ha hb => rw [lie_add, ha, hb, add_zero]
    have h3 : LieModule.IsTrivial (ℂ × ℂ) ((ℂ × ℂ) ⊗[ℂ] ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ))) := by
      refine ⟨fun x m => ?_⟩
      induction m using TensorProduct.induction_on with
      | zero => exact lie_zero x
      | tmul a b =>
        rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero, trivial_lie_zero,
          TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
      | add a b ha hb => rw [lie_add, ha, hb, add_zero]
    rw [(LieModule.isTrivial_iff_max_triv_eq_top ℂ (ℂ × ℂ) _).mp h3]
    have key : Module.finrank ℂ ((ℂ × ℂ) ⊗[ℂ] ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ))) = 8 := by
      rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_prod,
        Module.finrank_self]
    rw [← key]
    exact (LinearEquiv.finrank_eq (Submodule.topEquiv (R := ℂ)
      (M := (ℂ × ℂ) ⊗[ℂ] ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)))))
