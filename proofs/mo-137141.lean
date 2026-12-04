import OMAStatements.S_mo_137141
open Filter Topology OMA.S_mo_137141 in
theorem OMA.solution : type_of% @OMA.S_mo_137141.main := by
  intro f hf h0 hx hy hxx hxy hyy B D hB hD k hlower
  obtain ⟨hBa, hB0, hBe⟩ := hB
  obtain ⟨hDa, hD0, hDe⟩ := hD
  have hfd : Differentiable ℂ f := fun p => (hf p (Set.mem_univ p)).differentiableAt
  -- dy of the shear
  let L : Plane →L[ℂ] Plane :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ + ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hshear : ∀ p : Plane, dy (shear f) p = dy f (p.1, p.2 + p.1) := by
    intro p
    have e : shear f = f ∘ L := by funext q; rfl
    unfold dy
    rw [e, fderiv_comp p (hfd _) L.differentiableAt, ContinuousLinearMap.fderiv]
    simp [L]
  -- g = dy f is analytic, hence strictly differentiable at 0
  have hga : AnalyticAt ℂ (dy f) 0 := by
    have h1 : AnalyticAt ℂ (fderiv ℂ f) 0 := (hf 0 (Set.mem_univ 0)).fderiv
    exact (ContinuousLinearMap.apply ℂ ℂ ((0, 1) : Plane)).analyticAt _ |>.comp h1
  have hs := hga.hasStrictFDerivAt
  have hc : fderiv ℂ (dy f) 0 (0, 1) ≠ 0 := hyy
  set g' := fderiv ℂ (dy f) 0 with hg'
  have hlo := hs.isLittleO
  have hBc : Tendsto B (𝓝 0) (𝓝 0) := by simpa [hB0] using hBa.continuousAt.tendsto
  have hDc : Tendsto D (𝓝 0) (𝓝 0) := by simpa [hD0] using hDa.continuousAt.tendsto
  have hid : Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0) := tendsto_id
  have htend : Tendsto (fun x : ℂ => (((x, B x), (x, D x + x)) : Plane × Plane)) (𝓝 0)
      (𝓝 ((0 : Plane), (0 : Plane))) := by
    have h2 : Tendsto (fun x : ℂ => D x + x) (𝓝 0) (𝓝 0) := by simpa using hDc.add hid
    exact (hid.prodMk_nhds hBc).prodMk_nhds (hid.prodMk_nhds h2)
  have hlo2 := hlo.comp_tendsto htend
  have hDe' : ∀ᶠ x in 𝓝 0, dy f (x, D x + x) = 0 := by
    filter_upwards [hDe] with x hx
    rw [hshear] at hx; exact hx
  have hcpos : 0 < ‖g' (0, 1)‖ / 2 := by positivity
  have hbound := hlo2.bound hcpos
  have heq : ∀ᶠ x in 𝓝 0, B x = D x + x := by
    filter_upwards [hbound, hBe, hDe'] with x hb h1 h2
    simp only [Function.comp, h1, h2, zero_sub, norm_neg, Prod.mk_sub_mk, sub_self] at hb
    set w := B x - (D x + x) with hw
    have e1 : g' ((0 : ℂ), w) = w * g' (0, 1) := by
      have : ((0 : ℂ), w) = w • ((0, 1) : Plane) := by simp
      rw [this, map_smul, smul_eq_mul]
    have e2 : ‖((0 : ℂ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
    rw [e1, e2, norm_mul] at hb
    have hw0 : ‖w‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have : ‖w‖ * ‖g' (0, 1)‖ ≤ ‖w‖ * (‖g' (0, 1)‖ / 2) := by linarith
      have := le_of_mul_le_mul_left this hpos
      linarith
    have : w = 0 := norm_eq_zero.mp hw0
    exact sub_eq_zero.mp this
  have hfun : (fun x => f (x, B x)) =ᶠ[𝓝 0] (fun x => shear f (x, D x)) := by
    filter_upwards [heq] with x hx
    show f (x, B x) = f (x, D x + x)
    rw [hx]
  unfold coeff
  rw [hfun.iteratedDeriv_eq k]
