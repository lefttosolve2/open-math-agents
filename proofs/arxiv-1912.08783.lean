import OMAStatements.S_arxiv_1912_08783
import Mathlib

/-! For Lemma 2.3(ii) of Lachowska and Qi, convolve the invariance equation
on the right with the identity. The counit law turns its right-hand side
into left multiplication by z, while the antipode cancels on the left. -/
open Coalgebra HopfAlgebra WithConv OMA.S_arxiv_1912_08783

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main := by
  intro k H _ _ _ z
  let D : WithConv (H →ₗ[k] H) := toConv LinearMap.id
  let S : WithConv (H →ₗ[k] H) := toConv (antipode k)
  let R : WithConv (H →ₗ[k] H) := toConv (LinearMap.mulRight k z)
  let E : WithConv (H →ₗ[k] H) := toConv ((counit (R := k)).smulRight z)
  have eval (h : H) : (E * D) h = z * h := by
    rw [(ℛ k h).convMul_apply]
    change (∑ i ∈ (ℛ k h).index, (counit (R := k) ((ℛ k h).left i) • z) *
      (ℛ k h).right i) = z * h
    simp_rw [smul_mul_assoc, ← mul_smul_comm]
    rw [← Finset.mul_sum, Coalgebra.sum_counit_smul (ℛ k h)]
  have hs : S * D = 1 := LinearMap.antipode_mul_id
  have hd : D * S = 1 := LinearMap.id_mul_antipode
  rw [Semigroup.mem_center_iff]
  constructor
  · intro inv h
    have eqn : R * S = E := by ext x; exact inv x
    have right : R = E * D := by rw [← eqn, mul_assoc, hs, mul_one]
    exact (congrArg (fun P : WithConv (H →ₗ[k] H) => P h) right).trans (eval h)
  · intro hz h
    have right : R = E * D := by ext x; exact (hz x).trans (eval x).symm
    have eqn : R * S = E := by rw [right, mul_assoc, hd, mul_one]
    exact congrArg (fun P : WithConv (H →ₗ[k] H) => P h) eqn
