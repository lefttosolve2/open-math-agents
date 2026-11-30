import OMAStatements.S_mo_303349

open OMA.S_mo_303349 Filter

private noncomputable def parameter (p : Cusp) : ℂ := p.val.2 / p.val.1

private theorem parameter_param (z : ℂ) (hz : param z ∈ Cusp) :
    parameter ⟨param z, hz⟩ = z := by
  by_cases h : z = 0
  · simp [parameter, param, h]
  · dsimp [parameter, param]
    field_simp

private theorem norm_parameter (p : Cusp) : ‖parameter p‖ ^ 2 = ‖p.val.1‖ := by
  obtain ⟨p, ⟨z, rfl⟩⟩ := p
  have h : parameter (⟨param z, ⟨z, rfl⟩⟩ : Cusp) = z := parameter_param z _
  exact (congrArg (fun w : ℂ => ‖w‖ ^ 2) h).trans (norm_pow z 2).symm

private theorem coordinate_ne_zero (p : Cusp) (hp : p ≠ origin) : p.val.1 ≠ 0 := by
  obtain ⟨p, ⟨z, rfl⟩⟩ := p
  intro h
  have hz : z = 0 := by simpa [param] using h
  subst z
  exact hp (Subtype.ext (by simp [param, origin]))

theorem OMA.solution : type_of% @OMA.S_mo_303349.main := by
  refine ⟨parameter, continuous_iff_continuousAt.mpr ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p = origin
    · subst p
      have hparam : parameter origin = 0 := by simp [origin, parameter]
      change Tendsto parameter (nhds origin) (nhds (parameter origin))
      rw [hparam, tendsto_zero_iff_norm_tendsto_zero]
      have hfun : (fun p : Cusp => ‖parameter p‖) = fun p => Real.sqrt ‖p.val.1‖ := by
        funext p
        rw [← norm_parameter, Real.sqrt_sq (norm_nonneg _)]
      rw [hfun]
      have h := ((continuous_fst.comp continuous_subtype_val).norm.sqrt.continuousAt
        (x := origin))
      simpa [ContinuousAt, origin] using h
    · exact continuous_snd.continuousAt.comp continuous_subtype_val.continuousAt
        |>.div (continuous_fst.continuousAt.comp continuous_subtype_val.continuousAt)
          (coordinate_ne_zero p hp)
  · intro p hp
    refine ⟨{q | q.1 ≠ 0}, fun q => q.2 / q.1, ?_, coordinate_ne_zero p hp, ?_, ?_⟩
    · exact isClosed_singleton.isOpen_compl.preimage continuous_fst
    · intro q hq
      have hs : DifferentiableAt ℂ (Prod.snd : ℂ × ℂ → ℂ) q := differentiable_snd.differentiableAt
      have hf : DifferentiableAt ℂ (Prod.fst : ℂ × ℂ → ℂ) q := differentiable_fst.differentiableAt
      apply DifferentiableAt.differentiableWithinAt
      rw [show (fun q : ℂ × ℂ => q.2 / q.1) = Prod.snd * Prod.fst⁻¹ from
        funext fun q => div_eq_mul_inv _ _]
      exact hs.mul (hf.inv hq)
    · intros
      rfl
  · rintro ⟨U, F, hU, h0, hF, hEq⟩
    have hp : HasFDerivAt (𝕜 := ℂ) param 0 0 := by
      have h₂ := (hasDerivAt_id (0 : ℂ)).pow 2
      have h₃ := (hasDerivAt_id (0 : ℂ)).pow 3
      have hz : (0 : ℂ →L[ℂ] ℂ).prod (0 : ℂ →L[ℂ] ℂ) = 0 := by
        ext <;> simp
      change HasFDerivAt (𝕜 := ℂ) (fun z : ℂ => (z ^ 2, z ^ 3)) 0 0
      convert! h₂.hasFDerivAt.prodMk h₃.hasFDerivAt using 1 <;> simp [hz]
    have hF0 := (hF (param 0) (by simpa [param, origin] using h0)).differentiableAt
      (hU.mem_nhds (by simpa [param, origin] using h0))
    have hc := hF0.hasFDerivAt.comp 0 hp
    have hzero : HasDerivAt (F ∘ param) 0 0 := by
      simpa using hc.hasDerivAt
    have hnear : F ∘ param =ᶠ[nhds (0 : ℂ)] id := by
      have hn : ∀ᶠ z in nhds (0 : ℂ), param z ∈ U :=
        hp.continuousAt (hU.mem_nhds (by simpa [param, origin] using h0))
      filter_upwards [hn] with z hz
      have hx : param z ∈ Cusp := ⟨z, rfl⟩
      exact (hEq ⟨param z, hx⟩ hz).trans (parameter_param z hx)
    exact zero_ne_one (hzero.unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hnear))
