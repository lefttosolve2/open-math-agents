import OMAStatements.S_arxiv_1912_08783

namespace OMA.P_arxiv_1912_08783

open OMA.S_arxiv_1912_08783
open Coalgebra HopfAlgebra WithConv

theorem solution :
    ∀ {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (z : H),
    (∀ h, adjointAction (k := k) h z = (counit (R := k) h) • z) ↔
      z ∈ Set.center H := by
  intro k H _ _ _ z
  let Cz : H →ₗ[k] H := (counit (R := k)).smulRight z
  let Rz : H →ₗ[k] H := LinearMap.mulRight k z
  let Lz : H →ₗ[k] H := LinearMap.mulLeft k z
  have hSI : (toConv (antipode k : H →ₗ[k] H) * toConv (LinearMap.id : H →ₗ[k] H) :
      WithConv (H →ₗ[k] H)) = 1 := by
    apply WithConv.ext
    ext h
    change ofConv (toConv (antipode k : H →ₗ[k] H) * toConv (LinearMap.id : H →ₗ[k] H)) h =
      ofConv (1 : WithConv (H →ₗ[k] H)) h
    rw [(Coalgebra.Repr.arbitrary k h).convMul_apply, LinearMap.convOne_apply]
    simpa [Algebra.smul_def] using HopfAlgebra.sum_antipode_mul_eq_smul (Coalgebra.Repr.arbitrary k h)
  have hCz_id : (toConv Cz * toConv (LinearMap.id : H →ₗ[k] H) : WithConv (H →ₗ[k] H)) =
      toConv Lz := by
    apply WithConv.ext
    ext h
    let 𝓡 := Coalgebra.Repr.arbitrary k h
    change ofConv (toConv Cz * toConv (LinearMap.id : H →ₗ[k] H)) h = Lz h
    rw [𝓡.convMul_apply]
    simp only [Cz, Lz, LinearMap.smulRight_apply, LinearMap.id_apply,
      LinearMap.mulLeft_apply]
    calc ∑ i ∈ 𝓡.index, (counit (R := k) (𝓡.left i) • z) * 𝓡.right i
        = ∑ i ∈ 𝓡.index, z * (counit (R := k) (𝓡.left i) • 𝓡.right i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_mul_assoc, mul_smul_comm]
      _ = z * ∑ i ∈ 𝓡.index, counit (R := k) (𝓡.left i) • 𝓡.right i := (Finset.mul_sum _ _ _).symm
      _ = z * h := by rw [Coalgebra.sum_counit_smul 𝓡]
  have hLz_S : (toConv Lz * toConv (antipode k : H →ₗ[k] H) : WithConv (H →ₗ[k] H)) = toConv Cz := by
    apply WithConv.ext
    ext h
    let 𝓡 := Coalgebra.Repr.arbitrary k h
    change ofConv (toConv Lz * toConv (antipode k : H →ₗ[k] H)) h = Cz h
    rw [𝓡.convMul_apply]
    simp only [Lz, Cz, LinearMap.mulLeft_apply, LinearMap.smulRight_apply]
    calc ∑ i ∈ 𝓡.index, (z * 𝓡.left i) * antipode k (𝓡.right i)
        = ∑ i ∈ 𝓡.index, z * (𝓡.left i * antipode k (𝓡.right i)) := by
          refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = z * ∑ i ∈ 𝓡.index, 𝓡.left i * antipode k (𝓡.right i) := (Finset.mul_sum _ _ _).symm
      _ = z * (counit (R := k) h • (1 : H)) := by
          rw [HopfAlgebra.sum_mul_antipode_eq_smul 𝓡]
      _ = counit (R := k) h • z := by rw [mul_smul_comm, mul_one]
  constructor
  · intro hadj
    have heq : (toConv Rz * toConv (antipode k : H →ₗ[k] H) : WithConv (H →ₗ[k] H)) = toConv Cz := by
      apply WithConv.ext
      ext h
      exact hadj h
    have hmul : toConv Rz = toConv Lz := by
      calc toConv Rz = toConv Rz * 1 := (mul_one _).symm
        _ = toConv Rz * (toConv (antipode k : H →ₗ[k] H) * toConv LinearMap.id) := by rw [hSI]
        _ = (toConv Rz * toConv (antipode k : H →ₗ[k] H)) * toConv LinearMap.id := (mul_assoc _ _ _).symm
        _ = toConv Cz * toConv LinearMap.id := by rw [heq]
        _ = toConv Lz := hCz_id
    rw [Set.mem_center_iff]
    exact
      { comm := fun h =>
          (congrFun (congrArg DFunLike.coe (congrArg WithConv.ofConv hmul)) h).symm
        left_assoc := fun a b => (mul_assoc z a b).symm
        right_assoc := fun a b => mul_assoc a b z }
  · intro hz h
    have hRL : Rz = Lz := by
      ext x
      exact ((Set.mem_center_iff.mp hz).comm x).symm
    change ofConv (toConv Rz * toConv (antipode k : H →ₗ[k] H)) h = Cz h
    rw [hRL, hLz_S]

end OMA.P_arxiv_1912_08783

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main := OMA.P_arxiv_1912_08783.solution
