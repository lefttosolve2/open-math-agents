import OMAStatements.S_mo_46950
import Mathlib

open TensorProduct

theorem OMA.mo46950_tensor_mul (R G H : Type) [CommRing R] [Group G] [Group H]
    (x y : TensorProduct R (MonoidAlgebra R G) (MonoidAlgebra R H)) :
    MonoidAlgebra.tensorEquiv R (x * y) =
      MonoidAlgebra.tensorEquiv R x * MonoidAlgebra.tensorEquiv R y := by
  have key : ∀ (a c : MonoidAlgebra R G) (b d : MonoidAlgebra R H),
      MonoidAlgebra.tensorEquiv R ((a ⊗ₜ[R] b) * (c ⊗ₜ[R] d)) =
        MonoidAlgebra.tensorEquiv R (a ⊗ₜ[R] b) * MonoidAlgebra.tensorEquiv R (c ⊗ₜ[R] d) := by
    intro a c b d
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a1 a2 h1 h2 => simp only [add_mul, TensorProduct.add_tmul, map_add, h1, h2]
    | single g1 r1 =>
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add c1 c2 h1 h2 => simp only [mul_add, TensorProduct.add_tmul, map_add, h1, h2]
      | single g2 r2 =>
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add b1 b2 h1 h2 => simp only [add_mul, TensorProduct.tmul_add, map_add, h1, h2]
        | single k1 s1 =>
          induction d using MonoidAlgebra.induction_linear with
          | zero => simp
          | add d1 d2 h1 h2 => simp only [mul_add, TensorProduct.tmul_add, map_add, h1, h2]
          | single k2 s2 =>
            simp only [MonoidAlgebra.single_mul_single, MonoidAlgebra.tensorEquiv_single_tmul_single,
              Prod.mk_mul_mk]
            congr 1
            ring
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x1 x2 h1 h2 => simp only [add_mul, map_add, h1, h2]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y1 y2 h1 h2 => simp only [mul_add, map_add, h1, h2]
    | tmul c d => exact key a c b d

theorem OMA.solution : type_of% @OMA.S_mo_46950.main := by
  refine ⟨fun R G H _ _ _ => ?_, fun R G H _ _ _ => ?_⟩
  · exact ⟨(MonoidAlgebra.mapDomainRingEquiv R (MulEquiv.prodComm (M := G) (N := H))).trans
      MonoidAlgebra.curryRingEquiv⟩
  · refine ⟨(AlgEquiv.ofLinearEquiv (MonoidAlgebra.tensorEquiv R) ?_ ?_).symm⟩
    · rw [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def, MonoidAlgebra.one_def,
        MonoidAlgebra.tensorEquiv_single_tmul_single, MonoidAlgebra.one_def, mul_one]
      rfl
    · exact OMA.mo46950_tensor_mul R G H
