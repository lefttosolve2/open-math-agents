import OMAStatements.S_mo_355873

namespace OMA.P_mo_355873

open OMA.S_mo_355873

theorem solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  have hfin : FiniteDimensional K L := B.finite
  let H : Submodule K L := LinearMap.ker (B.basis.coord i)
  have hH_closed : IsClosed (H : Set L) := Submodule.closed_of_finiteDimensional H
  have hbi_not : B.basis i ∉ (H : Set L) := by
    intro hmem
    have h1 : B.basis.coord i (B.basis i) = 0 := hmem
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  have hH_ne : (H : Set L).Nonempty := ⟨0, H.zero_mem⟩
  have hd_pos : 0 < Metric.infDist (B.basis i) (H : Set L) := by
    rw [← hH_closed.notMem_iff_infDist_pos hH_ne]
    exact hbi_not
  refine ⟨hd_pos, fun a => ?_⟩
  set x : L := ∑ j : Fin B.dim, a j • B.gen ^ (j : ℕ)
  by_cases hai : a i = 0
  · rw [hai, norm_zero]
    positivity
  · have hcoord_x : B.basis.coord i x = a i := by
      have hx_eq : x = ∑ j : Fin B.dim, a j • B.basis j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [B.basis_eq_pow]
      rw [hx_eq, map_sum]
      rw [Finset.sum_eq_single i]
      · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro j _ hji
        rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hji.symm, smul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hmemH : B.basis i - (a i)⁻¹ • x ∈ (H : Set L) := by
      show B.basis.coord i (B.basis i - (a i)⁻¹ • x) = 0
      rw [map_sub, map_smul, hcoord_x, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, inv_mul_cancel₀ hai, sub_self]
    have hle : Metric.infDist (B.basis i) (H : Set L) ≤ dist (B.basis i) (B.basis i - (a i)⁻¹ • x) :=
      Metric.infDist_le_dist_of_mem hmemH
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_inv] at hle
    have hai_pos : 0 < ‖a i‖ := norm_pos_iff.mpr hai
    have hmul : Metric.infDist (B.basis i) (H : Set L) * ‖a i‖ ≤ ‖x‖ := by
      have h1 := mul_le_mul_of_nonneg_right hle hai_pos.le
      rwa [mul_comm (‖a i‖⁻¹), mul_assoc, inv_mul_cancel₀ hai_pos.ne', mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hd_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul] at h2

end OMA.P_mo_355873

theorem OMA.solution : type_of% @OMA.S_mo_355873.main :=
  OMA.P_mo_355873.solution
