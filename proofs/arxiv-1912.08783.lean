import OMAStatements.S_arxiv_1912_08783

open Coalgebra HopfAlgebra WithConv OMA.S_arxiv_1912_08783

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main := by
  intro k H _ _ _ z
  let Cz : H →ₗ[k] H := (counit (R := k)).smulRight z
  let Rz : H →ₗ[k] H := LinearMap.mulRight k z
  let Lz : H →ₗ[k] H := LinearMap.mulLeft k z
  let S : H →ₗ[k] H := antipode k
  let idH : H →ₗ[k] H := LinearMap.id
  have hS_id : (toConv S * toConv idH : WithConv (H →ₗ[k] H)) = 1 := by
    ext h
    have 𝓡 := Coalgebra.Repr.arbitrary k h
    change (toConv S * toConv idH : WithConv (H →ₗ[k] H)) h = (1 : WithConv (H →ₗ[k] H)) h
    rw [𝓡.convMul_apply, LinearMap.convOne_apply]
    simpa [S, idH] using HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit 𝓡
  have hid_S : (toConv idH * toConv S : WithConv (H →ₗ[k] H)) = 1 := by
    ext h
    have 𝓡 := Coalgebra.Repr.arbitrary k h
    change (toConv idH * toConv S : WithConv (H →ₗ[k] H)) h = (1 : WithConv (H →ₗ[k] H)) h
    rw [𝓡.convMul_apply, LinearMap.convOne_apply]
    simpa [S, idH] using HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit 𝓡
  have hCz_id : (toConv Cz * toConv idH : WithConv (H →ₗ[k] H)) = toConv Lz := by
    ext h
    have 𝓡 := Coalgebra.Repr.arbitrary k h
    change (toConv Cz * toConv idH : WithConv (H →ₗ[k] H)) h = Lz h
    rw [𝓡.convMul_apply]
    have hsum : ∑ i ∈ 𝓡.index, (counit (R := k) (𝓡.left i) • z) * 𝓡.right i =
        z * ∑ i ∈ 𝓡.index, counit (R := k) (𝓡.left i) • 𝓡.right i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm]
    simpa [Cz, idH, Lz] using hsum.trans (congrArg (z * ·) (Coalgebra.sum_counit_smul 𝓡))
  constructor
  · intro hadj
    have heq : (toConv Rz * toConv S : WithConv (H →ₗ[k] H)) = toConv Cz := by
      ext h
      exact hadj h
    have hRL : (toConv Rz : WithConv (H →ₗ[k] H)) = toConv Lz := by
      calc (toConv Rz : WithConv (H →ₗ[k] H))
          = toConv Rz * 1 := (mul_one _).symm
        _ = toConv Rz * (toConv S * toConv idH) := by rw [hS_id]
        _ = (toConv Rz * toConv S) * toConv idH := (mul_assoc _ _ _).symm
        _ = toConv Cz * toConv idH := by rw [heq]
        _ = toConv Lz := hCz_id
    rw [Semigroup.mem_center_iff]
    intro h
    exact LinearMap.congr_fun (congrArg WithConv.ofConv hRL) h
  · intro hz h
    have hRL : (toConv Rz : WithConv (H →ₗ[k] H)) = toConv Lz := by
      ext x
      exact Semigroup.mem_center_iff.mp hz x
    have heq : (toConv Rz * toConv S : WithConv (H →ₗ[k] H)) = toConv Cz := by
      calc (toConv Rz * toConv S : WithConv (H →ₗ[k] H))
          = toConv Lz * toConv S := by rw [hRL]
        _ = (toConv Cz * toConv idH) * toConv S := by rw [← hCz_id]
        _ = toConv Cz * (toConv idH * toConv S) := mul_assoc _ _ _
        _ = toConv Cz * 1 := by rw [hid_S]
        _ = toConv Cz := mul_one _
    exact LinearMap.congr_fun (congrArg WithConv.ofConv heq) h
