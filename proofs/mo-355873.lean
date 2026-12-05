import OMAStatements.S_mo_355873
open OMA.S_mo_355873
namespace OMAAux_S_mo_355873

theorem main_aux :
    ∀ (K L : Type) [NontriviallyNormedField K] [CompleteSpace K] [NormedField L]
      [NormedAlgebra K L] (B : PowerBasis K L),
      ∀ i : Fin B.dim,
        0 < Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) ∧
        ∀ a : Fin B.dim → K,
          ‖a i‖ ≤ (Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L))⁻¹ *
            ‖∑ j, a j • B.gen ^ (j : ℕ)‖  := by
  intro K L _ _ _ _ B i
  have : FiniteDimensional K L := B.finite
  set W : Submodule K L := (B.basis.coord i).ker with hW
  have hmem : B.basis i ∉ (W : Set L) := by
    intro h
    have : B.basis.coord i (B.basis i) = 0 := h
    rw [Module.Basis.coord_apply, B.basis.repr_self, Finsupp.single_eq_same] at this
    exact one_ne_zero this
  have hcl : IsClosed (W : Set L) := W.closed_of_finiteDimensional
  have hpos : 0 < Metric.infDist (B.basis i) (W : Set L) :=
    (hcl.notMem_iff_infDist_pos ⟨0, W.zero_mem⟩).mp hmem
  refine ⟨hpos, fun a => ?_⟩
  set x : L := ∑ j, a j • B.gen ^ (j : ℕ) with hx
  rcases eq_or_ne (a i) 0 with h0 | h0
  · rw [h0, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _)
  have hxb : x = ∑ j, a j • B.basis j := by
    rw [hx]; simp [B.basis_eq_pow]
  have hc : B.basis.coord i x = a i := by
    rw [hxb, Module.Basis.coord_apply, B.basis.repr_sum_self]
  have hy : B.basis i - (a i)⁻¹ • x ∈ (W : Set L) := by
    show B.basis.coord i (B.basis i - (a i)⁻¹ • x) = 0
    have h1 : B.basis.coord i (B.basis i) = 1 := by
      rw [Module.Basis.coord_apply, B.basis.repr_self, Finsupp.single_eq_same]
    rw [map_sub, map_smul, hc, h1, smul_eq_mul, inv_mul_cancel₀ h0, sub_self]
  have hd := Metric.infDist_le_dist_of_mem (x := B.basis i) hy
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_inv] at hd
  have ha : 0 < ‖a i‖ := norm_pos_iff.mpr h0
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  rw [inv_mul_eq_div, le_div_iff₀ ha, mul_comm] at hd
  exact hd
end OMAAux_S_mo_355873

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by exact @OMAAux_S_mo_355873.main_aux
