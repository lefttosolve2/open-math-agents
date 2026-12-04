import OMAStatements.S_mo_355873
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  classical
  intro K L _ _ _ _ B i
  letI := B.finite
  let S := (B.basis.coord i).ker
  have hc : IsClosed (S : Set L) := S.closed_of_finiteDimensional
  have hcoord : B.basis.coord i (B.basis i) = 1 := by
    change (B.basis.repr (B.basis i)) i = 1
    rw [B.basis.repr_self, Finsupp.single_eq_same]
  have hn : B.basis i ∉ S := by
    intro h
    have hh : B.basis.coord i (B.basis i) = 0 := h
    rw [hcoord] at hh
    exact one_ne_zero hh
  have hp : 0 < Metric.infDist (B.basis i) (S : Set L) := by
    exact (hc.notMem_iff_infDist_pos ⟨0,S.zero_mem⟩).mp hn
  refine ⟨hp, ?_⟩
  intro a
  let x := ∑ j, a j • B.basis j
  have hx : B.basis.coord i x = a i := by
    have hpow (j : Fin B.dim) : B.basis.repr (B.gen ^ (j : ℕ)) = Finsupp.single j 1 := by
      rw [← B.basis_eq_pow, B.basis.repr_self]
    simp [x, Module.Basis.coord_apply, hpow, Finsupp.single_apply]
  change ‖a i‖ ≤ (Metric.infDist (B.basis i) (S : Set L))⁻¹ * _
  have he : x = ∑ j, a j • B.gen ^ (j : ℕ) := by
    simp [x, B.basis_eq_pow]
  rw [← he, inv_mul_eq_div, le_div_iff₀ hp]
  by_cases ha : a i = 0
  · simp [ha]
  have hm : B.basis i - (a i)⁻¹ • x ∈ S := by
    change B.basis.coord i _ = 0
    rw [map_sub, map_smul, hx, hcoord]
    simp [ha]
  have hd := Metric.infDist_le_dist_of_mem hm (x := B.basis i)
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_inv, inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.mpr ha)] at hd
  linarith
