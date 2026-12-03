import OMAStatements.S_mo_314857

open OMA.S_mo_314857 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hcont hhom x
  by_contra hx
  have hpos : 0 < ‖u x‖ := norm_pos_iff.mpr hx
  have hc0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ • x) atTop (𝓝 (0 : V)) := by
    have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using hinv.smul_const x
  have hu_lim : Tendsto (fun n : ℕ => ‖u (((n + 1 : ℕ) : ℝ)⁻¹ • x)‖) atTop (𝓝 ‖u 0‖) :=
    (hcont.tendsto.comp hc0).norm
  have hnorm_eq : ∀ n : ℕ, ‖u (((n + 1 : ℕ) : ℝ)⁻¹ • x)‖ = ((n + 1 : ℕ) : ℝ) * ‖u x‖ := by
    intro n
    have hcn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    rw [hhom _ hcn x, inv_inv, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp_rw [hnorm_eq] at hu_lim
  have htop : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖u x‖) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hpos
  exact not_tendsto_nhds_of_tendsto_atTop htop ‖u 0‖ hu_lim
