import OMAStatements.S_arxiv_1912_08783
import Mathlib

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace OMA.S_arxiv_1912_08783

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

lemma smulRight_conv_id (z c : H) :
    (toConv ((counit : H →ₗ[k] k).smulRight z) * toConv (LinearMap.id : H →ₗ[k] H)) c = z * c := by
  rw [LinearMap.convMul_apply]
  simp only [ofConv_toConv]
  have key : ∀ t : H ⊗[k] H, LinearMap.mul' k H (TensorProduct.map ((counit : H →ₗ[k] k).smulRight z)
      LinearMap.id t) = z * TensorProduct.lid k H ((counit : H →ₗ[k] k).rTensor H t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [smul_mul_assoc, mul_smul_comm]
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  rw [key, rTensor_counit_comul]
  simp

lemma mulLeft_conv_antipode (z c : H) :
    (toConv (LinearMap.mulLeft k z) * toConv (antipode k : H →ₗ[k] H)) c =
      z * (toConv (LinearMap.id : H →ₗ[k] H) * toConv (antipode k : H →ₗ[k] H)) c := by
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply]
  simp only [ofConv_toConv]
  induction comul (R := k) c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

end OMA.S_arxiv_1912_08783

open OMA.S_arxiv_1912_08783 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main := by
  intro k H _ _ _ z
  rw [Semigroup.mem_center_iff]
  constructor
  · intro h g
    have hA : toConv (LinearMap.mulRight k z) * toConv (antipode k : H →ₗ[k] H) =
        toConv ((counit : H →ₗ[k] k).smulRight z) := by
      ext c
      have := h c
      unfold adjointAction at this
      rw [this]
      simp
    have hassoc : toConv (LinearMap.mulRight k z) =
        toConv ((counit : H →ₗ[k] k).smulRight z) * toConv (LinearMap.id : H →ₗ[k] H) := by
      rw [← hA, mul_assoc, LinearMap.antipode_mul_id, mul_one]
    have := congrArg (fun F : WithConv (H →ₗ[k] H) => F g) hassoc
    simp only at this
    rw [smulRight_conv_id] at this
    simpa using this
  · intro hz h
    unfold adjointAction
    have hlr : LinearMap.mulRight k z = LinearMap.mulLeft k z := by
      ext c; simp [hz c]
    rw [hlr, mulLeft_conv_antipode, LinearMap.id_mul_antipode, LinearMap.convOne_apply]
    simp [Algebra.smul_def, Algebra.commutes]
