import OMAStatements.S_mo_355873
import Mathlib

/-!
The kernel of the `i`-th coordinate is a finite-dimensional subspace over a complete field, hence
closed, and it does not contain the `i`-th basis vector, so the distance is positive. If
`a i ≠ 0`, the vector `b i - (a i)⁻¹ • ∑ j, a j • b j` lies in that kernel, so the distance is at
most `‖a i‖⁻¹ * ‖∑ j, a j • b j‖`, which is the claimed bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  have hfin : Module.Finite K L := B.finite
  have hclosed : IsClosed ((B.basis.coord i).ker : Set L) :=
    Submodule.closed_of_finiteDimensional _
  have hne : ((B.basis.coord i).ker : Set L).Nonempty := ⟨0, Submodule.zero_mem _⟩
  have hbi : B.basis.coord i (B.basis i) = 1 := by
    rw [B.basis.coord_apply, B.basis.repr_self, Finsupp.single_eq_same]
  have hnot : B.basis i ∉ ((B.basis.coord i).ker : Set L) := by
    intro hmem
    rw [SetLike.mem_coe, LinearMap.mem_ker, hbi] at hmem
    exact one_ne_zero hmem
  have hpos : 0 < Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) :=
    (hclosed.notMem_iff_infDist_pos hne).mp hnot
  refine ⟨hpos, fun a => ?_⟩
  have hv : ∑ j, a j • B.gen ^ (j : ℕ) = B.basis.equivFun.symm a := by
    rw [B.basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [B.basis_eq_pow]
  have hcoord : B.basis.coord i (∑ j, a j • B.gen ^ (j : ℕ)) = a i := by
    rw [hv, B.basis.coord_equivFun_symm]
  by_cases ha : a i = 0
  · rw [ha, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _)
  · have hai : 0 < ‖a i‖ := norm_pos_iff.mpr ha
    have hw : B.basis i - (a i)⁻¹ • ∑ j, a j • B.gen ^ (j : ℕ) ∈
        ((B.basis.coord i).ker : Set L) := by
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hcoord, hbi, smul_eq_mul,
        inv_mul_cancel₀ ha, sub_self]
    have hd : Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) ≤
        dist (B.basis i) (B.basis i - (a i)⁻¹ • ∑ j, a j • B.gen ^ (j : ℕ)) :=
      Metric.infDist_le_dist_of_mem hw
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_inv, inv_mul_eq_div] at hd
    have h3 := (le_div_iff₀ hai).mp hd
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    linarith
