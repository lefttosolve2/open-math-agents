import OMAStatements.S_mo_419901

open Filter OMA.S_mo_419901
open scoped Manifold Topology

theorem OMA.solution : type_of% @OMA.S_mo_419901.main := by
  intro E _ _ P _ _ _ X rho γ hγ hLie hzero hFirst hSecond
  let f := rho ∘ γ
  let f₁ := lie X rho ∘ γ
  have hfd : ∀ᶠ t in 𝓝 0, HasDerivAt f (f₁ t) t := by
    filter_upwards [hγ] with t ⟨h₁, h₂, h₃⟩
    have h := h₃.hasMFDerivAt.comp t h₁.hasMFDerivAt
    let l : ℝ →L[ℝ] ℝ := (mfderiv% rho (γ t)).comp (mfderiv% γ t)
    have hh : HasFDerivAt f l t := h.hasFDerivAt
    have hd : HasDerivAt f (l 1) t := hh.hasDerivAt
    have heq : l 1 = f₁ t := by
      change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) rho (γ t)
        (mfderiv (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) γ t 1) = _
      rw [h₂]
      rfl
    rwa [heq] at hd
  obtain ⟨hγ₀, hvel, _⟩ := hγ.self_of_nhds
  have hsd : HasDerivAt f₁ (lie X (lie X rho) (γ 0)) 0 := by
    have h := hLie.hasMFDerivAt.comp (0 : ℝ) hγ₀.hasMFDerivAt
    let l : ℝ →L[ℝ] ℝ := (mfderiv% (lie X rho) (γ 0)).comp (mfderiv% γ 0)
    have hh : HasFDerivAt f₁ l 0 := h.hasFDerivAt
    have hd : HasDerivAt f₁ (l 1) 0 := hh.hasDerivAt
    have heq : l 1 = lie X (lie X rho) (γ 0) := by
      change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) (lie X rho) (γ 0)
        (mfderiv (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) γ 0 1) = _
      rw [hvel]
      rfl
    rwa [heq] at hd
  let c := -(lie X (lie X rho) (γ 0)) / 4
  have hc : 0 < c := by dsimp [c]; linarith
  let g : ℝ → ℝ := fun t => f t + c * t^2
  have hgDeriv : ∀ᶠ t in 𝓝 0, HasDerivAt g (f₁ t + 2*c*t) t := by
    filter_upwards [hfd] with t ht
    have hquad : HasDerivAt (fun t : ℝ => c * t^2) (2*c*t) t := by
      simpa [mul_assoc, mul_left_comm] using (hasDerivAt_pow 2 t).const_mul c
    exact ht.add hquad
  have hg₀ := hgDeriv.self_of_nhds
  have hgFirst : deriv g 0 = 0 := by rw [hg₀.deriv]; simpa [f₁] using hFirst
  have hgd : deriv g =ᶠ[𝓝 0] fun t => f₁ t + 2*c*t :=
    hgDeriv.mono fun _ ht => ht.deriv
  have hsecond := (hsd.add ((hasDerivAt_id (0 : ℝ)).const_mul (2*c))).congr_of_eventuallyEq hgd
  have hgSecond : deriv (deriv g) 0 < 0 := by
    rw [hsecond.deriv]
    dsimp [c]
    linarith
  have hmax := isLocalMax_of_deriv_deriv_neg hgSecond hgFirst hg₀.continuousAt
  have hmax' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t ≤ g 0 := hmax.filter_mono nhdsWithin_le_nhds
  filter_upwards [hmax', self_mem_nhdsWithin] with t ht hne
  have hpos : 0 < c * t^2 := mul_pos hc (sq_pos_of_ne_zero hne)
  change rho (γ t) < 0
  change rho (γ t) + c*t^2 ≤ rho (γ 0) + c*0^2 at ht
  rw [hzero] at ht
  norm_num at ht
  linarith
