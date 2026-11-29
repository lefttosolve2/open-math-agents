import OMAStatements.S_mo_300299

open Filter MeasureTheory OMA.S_mo_300299
open scoped Topology

private noncomputable def phase (t s : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))

private lemma norm_phase (t s : ℝ) : ‖phase t s‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private lemma phase_add (t x w : ℝ) : phase t (x + w) = phase t x * phase t w := by
  simp [phase, mul_add, Complex.exp_add]

private lemma phase_integral_constant_norm (t : ℝ) (ht : 0 ≤ t) :
    ∃ w k : ℝ, 0 < w ∧ 0 < k ∧ ∀ x : ℝ, ‖∫ s in x..(x+w), phase t s‖ = k := by
  by_cases ht0 : t = 0
  · subst t
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x ↦ ?_⟩
    simp [phase, intervalIntegral.integral_const]
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let w : ℝ := Real.pi / t
  let c : ℂ := (t : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast ht0) Complex.I_ne_zero
  have hw : phase t w = -1 := by
    have htw : c * (w : ℂ) = (Real.pi : ℂ) * Complex.I := by
      dsimp [c, w]
      push_cast
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
      field_simp [htc]
    simpa [phase, c, htw] using Complex.exp_pi_mul_I
  refine ⟨w, 2 / ‖c‖, div_pos Real.pi_pos ht', div_pos (by norm_num) (norm_pos_iff.mpr hc), ?_⟩
  intro x
  change ‖∫ s in x..(x+w), Complex.exp (c * s)‖ = _
  rw [integral_exp_mul_complex hc]
  change ‖(phase t (x+w) - phase t x) / c‖ = _
  rw [phase_add, hw, show phase t x * -1 - phase t x = -2 * phase t x by ring,
    norm_div, norm_mul, norm_phase]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_300299.main := by
  intro lam α hα harg t ht
  rintro ⟨z, hz⟩
  have hlam : lam ≠ 0 := by
    intro h
    simpa [h] using (hα.trans_le harg).ne'
  have hden (s : ℝ) : (Real.exp s : ℂ) - lam ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    rw [← h', Complex.arg_ofReal_of_nonneg (Real.exp_nonneg s), abs_zero] at harg
    linarith
  let D : ℝ → ℂ := fun s ↦ ((Real.exp s : ℂ) - lam)⁻¹ - (-lam)⁻¹
  let F : ℝ → ℂ := integrand lam t
  let H : ℝ → ℂ := fun s ↦ phase t s * D s
  let P : ℝ → ℂ := fun s ↦ (-lam)⁻¹ * phase t s
  have hD : Tendsto D atBot (𝓝 0) := by
    have he : Tendsto (fun s : ℝ ↦ (Real.exp s : ℂ)) atBot (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_atBot
    have h := ((he.sub_const lam).inv₀ (by simpa using hlam)).sub_const ((-lam)⁻¹)
    simpa [D] using h
  have hphase : Continuous (phase t) := by unfold phase; fun_prop
  have hden' : Continuous (fun s : ℝ ↦ (Real.exp s : ℂ) - lam) := by fun_prop
  have hF : Continuous F := by
    change Continuous (fun s : ℝ ↦ phase t s / ((Real.exp s : ℂ) - lam))
    exact hphase.div hden' hden
  have hH : Continuous H := hphase.mul ((hden'.inv₀ hden).sub continuous_const)
  have hP : Continuous P := continuous_const.mul hphase
  obtain ⟨w, k, hw, hk, hosc⟩ := phase_integral_constant_norm t ht
  let K := ‖(-lam)⁻¹‖ * k
  have hK : 0 < K := mul_pos (norm_pos_iff.mpr (inv_ne_zero (neg_ne_zero.mpr hlam))) hk
  have hshift : Tendsto (fun x : ℝ ↦ x + w) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  have hsmallF : Tendsto (fun x : ℝ ↦ ∫ s in x..(x+w), F s) atBot (𝓝 0) := by
    have hlim := hz.sub (hz.comp hshift)
    simp only [sub_self] at hlim
    convert hlim using 1
    funext x
    exact eq_sub_iff_add_eq.mpr (intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable x (x+w)) (hF.intervalIntegrable (x+w) 0))
  have heF := (Metric.tendsto_nhds.mp hsmallF) (K/4) (by positivity)
  have heD := (Metric.tendsto_nhds.mp hD) (K/(4*w)) (by positivity)
  obtain ⟨b, hb⟩ := eventually_atBot.mp heD
  have hb' : ∀ᶠ x : ℝ in atBot, x + w ≤ b := hshift.eventually (eventually_le_atBot b)
  obtain ⟨x, hxF, hx⟩ := (heF.and hb').exists
  have hsmallH : ‖∫ s in x..(x+w), H s‖ ≤ K/4 := by
    calc
      _ ≤ K / (4*w) * |x+w-x| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        rw [Set.uIoc_of_le (by linarith : x ≤ x+w)] at hs
        have hd := hb s (hs.2.trans hx)
        simpa [H, norm_mul, norm_phase, dist_zero_right] using hd.le
      _ = K/4 := by rw [show x+w-x=w by ring, abs_of_pos hw]; field_simp
  have hEq : (∫ s in x..(x+w), F s) =
      (∫ s in x..(x+w), P s) + (∫ s in x..(x+w), H s) := by
    rw [← intervalIntegral.integral_add (hP.intervalIntegrable ..) (hH.intervalIntegrable ..)]
    congr 1
    funext s
    change phase t s / ((Real.exp s : ℂ) - lam) = (-lam)⁻¹ * phase t s + phase t s * D s
    dsimp [D]
    rw [div_eq_mul_inv]
    ring
  have hnormP : ‖∫ s in x..(x+w), P s‖ = K := by
    simp [P, K, intervalIntegral.integral_const_mul, hosc]
  rw [dist_zero_right] at hxF
  have htriangle := norm_sub_le (∫ s in x..(x+w), F s) (∫ s in x..(x+w), H s)
  have he : (∫ s in x..(x+w), F s) - (∫ s in x..(x+w), H s) =
      (∫ s in x..(x+w), P s) := by rw [hEq, add_sub_cancel_right]
  rw [he, hnormP] at htriangle
  linarith
