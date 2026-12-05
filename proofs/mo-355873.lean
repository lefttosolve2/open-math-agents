import OMAStatements.S_mo_355873

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  letI : Module.Finite K L := B.finite
  let c := B.basis.coord i
  let d := Metric.infDist (B.basis i) (c.ker : Set L)
  have hb : c (B.basis i) = 1 := by
    change B.basis.repr (B.basis i) i = 1
    rw [B.basis.repr_self, Finsupp.single_eq_same]
  have hclosed : IsClosed (c.ker : Set L) := by
    exact c.ker.closed_of_finiteDimensional
  have hd : 0 < d := by
    apply (hclosed.notMem_iff_infDist_pos ⟨0, c.ker.zero_mem⟩).1
    intro h
    exact one_ne_zero (hb.symm.trans (LinearMap.mem_ker.mp h))
  refine ⟨hd, fun a => ?_⟩
  let u := ∑ j, a j • B.basis j
  have hu : c u = a i := by
    change (B.basis.repr (∑ j, a j • B.basis j)) i = a i
    rw [B.basis.repr_sum_self]
  rw [show (∑ j, a j • B.gen ^ (j : ℕ)) = u by simp [u, B.basis_eq_pow]]
  change ‖a i‖ ≤ d⁻¹ * ‖u‖
  by_cases ha : a i = 0
  · rw [ha, norm_zero]
    positivity
  let v := B.basis i - (a i)⁻¹ • u
  have hv : v ∈ c.ker := by
    change c (B.basis i - (a i)⁻¹ • u) = 0
    rw [map_sub, map_smul, hb, hu, smul_eq_mul, inv_mul_cancel₀ ha, sub_self]
  have h := Metric.infDist_le_dist_of_mem hv (x := B.basis i)
  rw [dist_eq_norm, show B.basis i - v = (a i)⁻¹ • u by simp [v], norm_smul, norm_inv] at h
  change d ≤ ‖a i‖⁻¹ * ‖u‖ at h
  have hp : 0 < ‖a i‖ := norm_pos_iff.mpr ha
  rw [← div_eq_inv_mul] at h ⊢
  exact (le_div_iff₀ hd).2 (by simpa [mul_comm] using (le_div_iff₀ hp).1 h)
