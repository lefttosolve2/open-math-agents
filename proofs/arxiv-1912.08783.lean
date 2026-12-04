import OMAStatements.S_arxiv_1912_08783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main := by
  intro k H _ _ _ z
  rw [Semigroup.mem_center_iff]
  constructor
  · intro hz h
    have h1 : (WithConv.toConv (LinearMap.mulRight k z) * WithConv.toConv (HopfAlgebra.antipode k) :
        WithConv (H →ₗ[k] H)) =
        WithConv.toConv (LinearMap.smulRight (Coalgebra.counit (R := k) (A := H)) z) := by
      apply WithConv.ext
      apply LinearMap.ext
      intro g
      exact hz g
    have key : (WithConv.toConv (LinearMap.mulRight k z) : WithConv (H →ₗ[k] H)) =
        WithConv.toConv (LinearMap.smulRight (Coalgebra.counit (R := k) (A := H)) z) *
          WithConv.toConv LinearMap.id := by
      rw [← h1, mul_assoc, LinearMap.antipode_mul_id, mul_one]
    have h2 : (WithConv.toConv (LinearMap.mulRight k z) : WithConv (H →ₗ[k] H)) h =
        (WithConv.toConv (LinearMap.smulRight (Coalgebra.counit (R := k) (A := H)) z) *
          WithConv.toConv LinearMap.id : WithConv (H →ₗ[k] H)) h := by
      rw [← key]
    rw [(Coalgebra.Repr.arbitrary k h).convMul_apply] at h2
    simp only [WithConv.ofConv_toConv, LinearMap.mulRight_apply, LinearMap.smulRight_apply,
      LinearMap.id_coe, id_eq, smul_mul_assoc] at h2
    rw [h2]
    conv_rhs => rw [← Coalgebra.sum_counit_smul (R := k) (Coalgebra.Repr.arbitrary k h)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm]
  · intro hz h
    unfold OMA.S_arxiv_1912_08783.adjointAction
    rw [(Coalgebra.Repr.arbitrary k h).convMul_apply]
    simp only [WithConv.ofConv_toConv, LinearMap.mulRight_apply]
    have : ∀ i ∈ (Coalgebra.Repr.arbitrary k h).index,
        (Coalgebra.Repr.arbitrary k h).left i * z *
          HopfAlgebra.antipode k ((Coalgebra.Repr.arbitrary k h).right i) =
        z * ((Coalgebra.Repr.arbitrary k h).left i *
          HopfAlgebra.antipode k ((Coalgebra.Repr.arbitrary k h).right i)) := by
      intro i _
      rw [hz, mul_assoc]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, HopfAlgebra.sum_mul_antipode_eq_smul,
      mul_smul_comm, mul_one]
