import OMAStatements.S_mo_503385

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_503385.main := by
  intro E _ _ _ u x hw hn
  by_cases hx : x = 0
  · subst x
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hn)
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector ℝ x hxnorm.ne'
  change f x = ‖x‖ at hfx
  let v (y : E) : E := ‖y‖⁻¹ • y
  have hv (y : E) (hy : 0 < ‖y‖) : ‖v y‖ = 1 := by
    rw [show v y = ‖y‖⁻¹ • y from rfl, norm_smul_of_nonneg (inv_nonneg.mpr hy.le), inv_mul_cancel₀ hy.ne']
  have hevent : ∀ᶠ n in atTop, 0 < ‖u n‖ := hn.eventually (lt_mem_nhds hxnorm)
  have hfx' : f (v x) = 1 := by
    rw [show v x = ‖x‖⁻¹ • x from rfl, map_smul, smul_eq_mul, hfx, inv_mul_cancel₀ hxnorm.ne']
  have hfconv : Tendsto (fun n => f (v (u n))) atTop (𝓝 1) := by
    have h := (hn.inv₀ hxnorm.ne').mul (hw f)
    simpa [v, hfx, inv_mul_cancel₀ hxnorm.ne'] using h
  have hvconv : Tendsto (fun n => v (u n)) atTop (𝓝 (v x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hconv⟩ := exists_forall_sphere_dist_add_le_two_sub E hε
    have hfhigh : ∀ᶠ n in atTop, 1 - δ < f (v (u n)) :=
      hfconv.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hevent, hfhigh] with n hnpos hnlarge
    rw [dist_eq_norm]
    by_contra! hdist
    have hb := hconv (hv _ hnpos) (hv _ hxnorm) hdist
    have hle : f (v (u n) + v x) ≤ ‖v (u n) + v x‖ := by
      exact (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs, hf] using (f.le_opNorm (v (u n) + v x)))
    rw [map_add, hfx'] at hle
    linarith
  have hscale (y : E) : ‖y‖ • v y = y := by
    by_cases h : y = 0
    · simp [h]
    · rw [show v y = ‖y‖⁻¹ • y from rfl, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  simpa only [hscale] using hn.smul hvconv
