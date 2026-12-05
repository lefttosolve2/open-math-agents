import OMAStatements.S_arxiv_1912_08783
import Mathlib

open Coalgebra HopfAlgebra WithConv in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main := by
  intro k H _ _ _ z
  constructor
  · intro hz
    have hE : toConv (LinearMap.mulRight k z) * toConv (antipode k (A := H)) =
        toConv ((counit (R := k) (A := H)).smulRight z) := by
      ext h
      exact hz h
    have key : toConv (LinearMap.mulRight k z) =
        toConv ((counit (R := k) (A := H)).smulRight z) * toConv LinearMap.id := by
      rw [← hE, mul_assoc, LinearMap.antipode_mul_id, mul_one]
    rw [Semigroup.mem_center_iff]
    intro g
    have h1 := congrArg (fun F : WithConv (H →ₗ[k] H) => F g) key
    simp only at h1
    rw [(Coalgebra.Repr.arbitrary k g).convMul_apply] at h1
    have h2 : ∑ i ∈ (Coalgebra.Repr.arbitrary k g).index,
        (toConv ((counit (R := k) (A := H)).smulRight z)) ((Coalgebra.Repr.arbitrary k g).left i) *
          (toConv (LinearMap.id : H →ₗ[k] H)) ((Coalgebra.Repr.arbitrary k g).right i) = z * g := by
      conv_rhs => rw [← Coalgebra.sum_counit_smul (Coalgebra.Repr.arbitrary k g)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [smul_mul_assoc, mul_smul_comm]
    rw [h2] at h1
    exact h1
  · intro hz
    rw [Semigroup.mem_center_iff] at hz
    intro h
    unfold OMA.S_arxiv_1912_08783.adjointAction
    rw [(Coalgebra.Repr.arbitrary k h).convMul_apply]
    have := HopfAlgebra.sum_mul_antipode_eq_smul (R := k) (Coalgebra.Repr.arbitrary k h)
    calc ∑ i ∈ (Coalgebra.Repr.arbitrary k h).index,
          (toConv (LinearMap.mulRight k z)) ((Coalgebra.Repr.arbitrary k h).left i) *
            (toConv (antipode k (A := H))) ((Coalgebra.Repr.arbitrary k h).right i)
        = z * ∑ i ∈ (Coalgebra.Repr.arbitrary k h).index,
            (Coalgebra.Repr.arbitrary k h).left i *
              antipode k ((Coalgebra.Repr.arbitrary k h).right i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          show (Coalgebra.Repr.arbitrary k h).left i * z * _ = _
          rw [hz, mul_assoc]
      _ = counit (R := k) h • z := by
          rw [this, mul_smul_comm, mul_one]
