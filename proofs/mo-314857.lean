import OMAStatements.S_mo_314857

namespace OMA.P_mo_314857

open Filter Topology OMA.S_mo_314857

theorem solution : type_of% @OMA.S_mo_314857.main := by
  intro u hcont hhom x
  have hu0 : u 0 = 0 := by
    have h2 := hhom 2 (by norm_num) 0
    rw [smul_zero] at h2
    ext i
    have hi := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  have htend0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using hinv.smul_const x
  have hutend : Tendsto (fun n : ℕ => u (((n : ℝ) + 1)⁻¹ • x)) atTop (𝓝 0) := by
    rw [← hu0]
    exact hcont.tendsto.comp htend0
  have hnorm_tend : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ‖u x‖) atTop (𝓝 0) := by
    have h1 := hutend.norm
    rw [norm_zero] at h1
    refine h1.congr fun n => ?_
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    rw [hhom _ hpos x, inv_inv, norm_smul, Real.norm_of_nonneg (by positivity)]
  by_contra hne
  have hpos : 0 < ‖u x‖ := norm_pos_iff.mpr hne
  have hge : ∀ n : ℕ, ‖u x‖ ≤ ((n : ℝ) + 1) * ‖u x‖ := fun n => by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : ‖u x‖ ≤ 0 := ge_of_tendsto' hnorm_tend hge
  linarith

end OMA.P_mo_314857

theorem OMA.solution : type_of% @OMA.S_mo_314857.main :=
  OMA.P_mo_314857.solution
