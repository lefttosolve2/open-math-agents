import OMAStatements.S_mo_355873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  have hfin : Module.Finite K L := B.finite
  have hself : B.basis.coord i (B.basis i) = 1 := by
    rw [B.basis.coord_apply, B.basis.repr_self, Finsupp.single_eq_same]
  have hclosed : IsClosed ((B.basis.coord i).ker : Set L) :=
    Submodule.closed_of_finiteDimensional _
  have hne : ((B.basis.coord i).ker : Set L).Nonempty := ⟨0, Submodule.zero_mem _⟩
  have hnot : B.basis i ∉ ((B.basis.coord i).ker : Set L) := by
    rw [SetLike.mem_coe, LinearMap.mem_ker, hself]
    exact one_ne_zero
  have hpos : 0 < Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) :=
    (hclosed.notMem_iff_infDist_pos hne).mp hnot
  refine ⟨hpos, ?_⟩
  intro a
  have hx : ∑ j, a j • B.gen ^ (j : ℕ) = ∑ j, a j • B.basis j := by
    simp only [PowerBasis.coe_basis]
  rw [hx]
  have hcoord : B.basis.coord i (∑ j, a j • B.basis j) = a i := by
    rw [B.basis.coord_apply, B.basis.repr_sum_self]
  by_cases hai : a i = 0
  · rw [hai, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _)
  · have hmem : B.basis i - (a i)⁻¹ • (∑ j, a j • B.basis j) ∈
        ((B.basis.coord i).ker : Set L) := by
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hcoord, hself, smul_eq_mul,
        inv_mul_cancel₀ hai, sub_self]
    have h1 := Metric.infDist_le_dist_of_mem (x := B.basis i) hmem
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_inv] at h1
    have hpos2 : 0 < ‖a i‖ := norm_pos_iff.mpr hai
    rw [← div_eq_inv_mul, le_div_iff₀ hpos]
    have h2 := mul_le_mul_of_nonneg_left h1 hpos2.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos2.ne', one_mul] at h2
    exact h2
