import OMAStatements.S_mo_284795

open OMA.S_mo_284795
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_284795.main := by
  let X : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.2 ^ 2 = p.1 ^ 3}
  let f : ℂ × ℂ → ℂ := fun p => if p.1 = 0 then 0 else p.2 / p.1
  have hnorm : ∀ p ∈ X, ‖f p‖ = Real.sqrt ‖p.1‖ := by
    intro p hp
    have hp' : p.2 ^ 2 = p.1 ^ 3 := hp
    by_cases h1 : p.1 = 0
    · simp [f, h1]
    · have hn : ‖p.2‖ ^ 2 = ‖p.1‖ ^ 3 := by
        have := congrArg norm hp'
        simpa [norm_pow] using this
      have hpos : 0 < ‖p.1‖ := norm_pos_iff.mpr h1
      have hsq : ‖f p‖ ^ 2 = ‖p.1‖ := by
        simp only [f, h1, if_false, norm_div]
        rw [div_pow, hn]
        field_simp
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p hp
    by_cases h1 : p.1 = 0
    · have hp' : p.2 ^ 2 = p.1 ^ 3 := hp
      have h2 : p.2 = 0 := by
        rw [h1] at hp'
        simpa using hp'
      have hp0 : p = 0 := Prod.ext h1 h2
      subst hp0
      have hf0 : f 0 = 0 := by simp [f]
      show ContinuousWithinAt f X 0
      rw [ContinuousWithinAt, hf0, tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun q : ℂ × ℂ => Real.sqrt ‖q.1‖) (𝓝 0) (𝓝 (Real.sqrt ‖(0 : ℂ × ℂ).1‖)) :=
        (Continuous.tendsto (by fun_prop) _)
      simp only [Prod.fst_zero, norm_zero, Real.sqrt_zero] at hlim
      refine squeeze_zero_norm' ?_ (hlim.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [hnorm q hq, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    · have hopen : IsOpen {q : ℂ × ℂ | q.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
      have hev : f =ᶠ[𝓝 p] fun q : ℂ × ℂ => q.2 / q.1 := by
        filter_upwards [hopen.mem_nhds h1] with q hq
        simp only [f]
        rw [if_neg hq]
      have hc : ContinuousAt (fun q : ℂ × ℂ => q.2 / q.1) p :=
        continuousAt_snd.div continuousAt_fst h1
      exact (hc.congr hev.symm).continuousWithinAt
  · intro p _ hp0
    have h1 : p.1 ≠ 0 := by
      intro h1
      apply hp0
      have hp' : p.2 ^ 2 = p.1 ^ 3 := by assumption
      have h2 : p.2 = 0 := by
        rw [h1] at hp'
        simpa using hp'
      exact Prod.ext h1 h2
    refine ⟨{q : ℂ × ℂ | q.1 ≠ 0}, isOpen_ne_fun continuous_fst continuous_const, h1,
      fun q : ℂ × ℂ => q.2 / q.1, ?_, ?_⟩
    · intro q hq
      have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.2) q := differentiableAt_snd
      have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.1) q := differentiableAt_fst
      have h3 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.2 * (q.1)⁻¹) q := h1.mul (h2.inv hq)
      simpa only [div_eq_mul_inv] using h3.differentiableWithinAt
    · intro q hq
      simp only [f]
      rw [if_neg hq.1]
  · rintro ⟨U, hU, h0U, F, hF, hFeq⟩
    let γ : ℂ → ℂ × ℂ := fun t => (t ^ 2, t ^ 3)
    have hγ : HasDerivAt γ ((0 : ℂ), (0 : ℂ)) 0 := by
      have a1 : HasDerivAt (fun t : ℂ => t ^ 2) (2 * (0 : ℂ) ^ 1) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℂ)
      have a2 : HasDerivAt (fun t : ℂ => t ^ 3) (3 * (0 : ℂ) ^ 2) 0 := by
        simpa using hasDerivAt_pow 3 (0 : ℂ)
      have := a1.prodMk a2
      simpa using this
    have hγ0 : γ 0 = 0 := by simp [γ]
    have hFd : HasFDerivAt F (fderiv ℂ F (γ 0)) (γ 0) := by
      rw [hγ0]
      exact (hF.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
    have hcomp := hFd.comp_hasDerivAt (0 : ℂ) hγ
    have hzero : (fderiv ℂ F (γ 0)) ((0 : ℂ), (0 : ℂ)) = 0 := map_zero _
    rw [hzero] at hcomp
    have hcont : ContinuousAt γ 0 := hγ.continuousAt
    have hUγ : ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ U := by
      apply hcont.preimage_mem_nhds
      rw [hγ0]
      exact hU.mem_nhds h0U
    have heq : (fun t : ℂ => t) =ᶠ[𝓝 0] (F ∘ γ) := by
      filter_upwards [hUγ] with t ht
      have hmem : γ t ∈ X := by
        show (t ^ 3) ^ 2 = (t ^ 2) ^ 3
        ring
      have := hFeq (γ t) ⟨ht, hmem⟩
      show t = F (γ t)
      rw [← this]
      by_cases ht0 : t = 0
      · simp [f, γ, ht0]
      · have : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
        simp only [f, γ, this, if_false]
        field_simp
    have hid : HasDerivAt (F ∘ γ) 1 0 := by
      have : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id' 0
      exact this.congr_of_eventuallyEq heq.symm
    have := hid.unique hcomp
    exact one_ne_zero this
