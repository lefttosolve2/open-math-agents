import OMAStatements.S_mo_46950
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_46950.main := by
  refine ⟨?_, ?_⟩
  · intro R G H _ _ _
    exact ⟨(MonoidAlgebra.mapDomainRingEquiv R (MulEquiv.prodComm (M := G) (N := H))).trans
      MonoidAlgebra.curryRingEquiv⟩
  · intro R G H _ _ _
    refine ⟨(Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
      (MonoidAlgebra.tensorEquiv R (M := G) (N := H)) ?_ ?_).symm⟩
    · intro a₁ a₂ b₁ b₂
      induction a₁ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [add_mul, mul_add, tmul_add, add_tmul, map_add, hx, hy]
      | single g₁ r₁ =>
        induction a₂ using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => simp only [add_mul, mul_add, tmul_add, add_tmul, map_add, hx, hy]
        | single g₂ r₂ =>
          induction b₁ using MonoidAlgebra.induction_linear with
          | zero => simp
          | add x y hx hy => simp only [add_mul, mul_add, tmul_add, add_tmul, map_add, hx, hy]
          | single h₁ s₁ =>
            induction b₂ using MonoidAlgebra.induction_linear with
            | zero => simp
            | add x y hx hy => simp only [add_mul, mul_add, tmul_add, add_tmul, map_add, hx, hy]
            | single h₂ s₂ =>
              simp only [MonoidAlgebra.single_mul_single,
                MonoidAlgebra.tensorEquiv_single_tmul_single, Prod.mk_mul_mk]
              congr 1
              ring
    · have : (1 : MonoidAlgebra R G) = MonoidAlgebra.single 1 1 := rfl
      have h2 : (1 : MonoidAlgebra R H) = MonoidAlgebra.single 1 1 := rfl
      have h3 : (1 : MonoidAlgebra R (G × H)) = MonoidAlgebra.single 1 1 := rfl
      rw [this, h2, h3, MonoidAlgebra.tensorEquiv_single_tmul_single, mul_one]
      rfl
