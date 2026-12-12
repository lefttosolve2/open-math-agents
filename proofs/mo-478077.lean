import OMAStatements.S_mo_478077

-- Crux: for every F : ℂ × ℂ → ℂ × ℂ, x : ℂ × ℂ, and b : ℂ → ℂ,
-- if F is complex analytic at x, (F w).1 = w.1 for all w sufficiently
-- near x, b is complex analytic at (F x).2, and b ((F (x.1, z)).2) = z
-- for all z sufficiently near x.2, then fderiv ℂ F x is bijective.

open Filter Topology

private theorem triangular_derivative_bijective
    (F : ℂ × ℂ → ℂ × ℂ) (x : ℂ × ℂ) (b : ℂ → ℂ)
    (hF : AnalyticAt ℂ F x)
    (hfst : (fun w => (F w).1) =ᶠ[𝓝 x] Prod.fst)
    (hb : AnalyticAt ℂ b (F x).2)
    (hbinv : (fun z => b (F (x.1, z)).2) =ᶠ[𝓝 x.2] id) :
    Function.Bijective (fderiv ℂ F x) := by
  let L := fderiv ℂ F x
  have hF' : HasFDerivAt F L x := hF.differentiableAt.hasFDerivAt
  have hLfst (v : ℂ × ℂ) : (L v).1 = v.1 := by
    have h₁ := hF'.fst.congr_of_eventuallyEq hfst.symm
    have h₂ : HasFDerivAt (@Prod.fst ℂ ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ) x :=
      hasFDerivAt_fst
    exact DFunLike.congr_fun (h₁.unique h₂) v
  let vertical : ℂ →L[ℂ] ℂ × ℂ := (0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)
  have hvertical : HasFDerivAt (fun z : ℂ => (x.1, z)) vertical x.2 :=
    (hasFDerivAt_const (𝕜 := ℂ) x.1 x.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) x.2)
  have hslice := hF'.snd.comp x.2 hvertical
  have hleft := (hb.differentiableAt.hasFDerivAt.comp x.2 hslice).congr_of_eventuallyEq hbinv.symm
  have hrecover (z : ℂ) : fderiv ℂ b (F x).2 (L (0, z)).2 = z := by
    have h := DFunLike.congr_fun (hleft.unique (hasFDerivAt_id (𝕜 := ℂ) x.2)) z
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_snd', vertical] using h
  have hzero (v : ℂ × ℂ) (hv : L v = 0) : v = 0 := by
    have hfirst : v.1 = 0 := by
      rw [← hLfst v, hv]
      rfl
    have hvv : (0, v.2) = v := Prod.ext hfirst.symm rfl
    apply Prod.ext hfirst
    have hh := hrecover v.2
    rw [hvv, hv] at hh
    simpa using hh.symm
  have hinj : Function.Injective L := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, huv, sub_self]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

theorem OMA.solution : type_of% @OMA.S_mo_478077.main := by
  intro J _ p q c hq hp hsource hcoord hanalytic hbinv x
  let F : ℂ × ℂ → ℂ × ℂ := c x ∘ q
  have hF : AnalyticAt ℂ F x := hanalytic x
  have hfst : (fun w => (F w).1) =ᶠ[𝓝 x] Prod.fst := by
    filter_upwards [(hq.tendsto x).eventually ((c x).open_source.mem_nhds (hsource x))]
      with w hw
    exact (hcoord x (q w) hw).trans (hp w)
  obtain ⟨b, hb, hleft⟩ := hbinv x
  have hbij := triangular_derivative_bijective F x b hF hfst hb hleft
  refine ⟨hbij, ?_⟩
  let L := fderiv ℂ F x
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)
  have hstrict : HasStrictFDerivAt F (e : _ →L[ℂ] _) x := hF.hasStrictFDerivAt
  let H := hstrict.toOpenPartialHomeomorph F
  have hH : AnalyticAt ℂ H.symm (F x) :=
    H.analyticAt_symm' hstrict.mem_toOpenPartialHomeomorph_source hF hstrict.hasFDerivAt.fderiv
  let g : J → ℂ × ℂ := H.symm ∘ c x
  refine ⟨g, ?_, ?_, ?_⟩
  · apply hH.congr
    filter_upwards [(c x).eventually_right_inverse' (hsource x)] with z hz
    exact congrArg H.symm hz.symm
  · exact hstrict.eventually_left_inverse
  · have hchart : Tendsto (c x) (𝓝 (q x)) (𝓝 (F x)) :=
      ((c x).continuousAt (hsource x)).tendsto
    have hg : Tendsto g (𝓝 (q x)) (𝓝 x) := hstrict.localInverse_tendsto.comp hchart
    have hsourceq : ∀ᶠ y in 𝓝 (q x), q (g y) ∈ (c x).source :=
      ((hq.tendsto x).comp hg).eventually ((c x).open_source.mem_nhds (hsource x))
    filter_upwards [hsourceq, (c x).open_source.mem_nhds (hsource x),
      hchart.eventually hstrict.eventually_right_inverse] with y hyq hy hyinv
    exact (c x).injOn hyq hy hyinv
