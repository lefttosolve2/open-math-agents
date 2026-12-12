import OMAStatements.S_mo_478077

open OMA.S_mo_478077
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_478077.main := by
  intro J _ p q c hq hp hs hc ha hb x
  let e := c x
  let F : ℂ × ℂ → ℂ × ℂ := e ∘ q
  let D := fderiv ℂ F x
  have hx : q x ∈ e.source := hs x
  have hF : AnalyticAt ℂ F x := ha x
  have hD : HasFDerivAt F D x := hF.hasStrictFDerivAt.hasFDerivAt
  have hsource : ∀ᶠ w in 𝓝 x, q w ∈ e.source :=
    hq.continuousAt.tendsto.eventually (e.open_source.mem_nhds hx)
  have hbase : (fun w => (F w).1) =ᶠ[𝓝 x] Prod.fst := by
    filter_upwards [hsource] with w hw
    exact (hc x (q w) hw).trans (hp w)
  let P := ContinuousLinearMap.fst ℂ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hProj : P.comp D = P :=
    ((P.hasFDerivAt.comp x hD).congr_of_eventuallyEq hbase.symm).fderiv.symm.trans
      (P.hasFDerivAt (x := x)).fderiv
  have hfirst (v : ℂ × ℂ) : (D v).1 = v.1 :=
    congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L v) hProj
  obtain ⟨b, hbAnalytic, hbInverse⟩ := hb x
  let I := (0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)
  have hI : HasFDerivAt (fun z : ℂ => (x.1, z)) I x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have hFiber : HasFDerivAt (fun z : ℂ => (F (x.1, z)).2) (Q.comp (D.comp I)) x.2 := by
    have h := hD.comp x.2 hI
    exact Q.hasFDerivAt.comp x.2 h
  let B := fderiv ℂ b (F x).2
  have hB : HasFDerivAt b B (F x).2 := hbAnalytic.hasStrictFDerivAt.hasFDerivAt
  have hInvDiff : B.comp (Q.comp (D.comp I)) = ContinuousLinearMap.id ℂ ℂ := by
    have heq : id =ᶠ[𝓝 x.2] b ∘ (fun z : ℂ => (F (x.1, z)).2) :=
      EventuallyEq.symm hbInverse
    have h := (hB.comp x.2 hFiber).congr_of_eventuallyEq heq
    exact h.fderiv.symm.trans (hasFDerivAt_id x.2).fderiv
  have hvert : (D (0, 1)).2 ≠ 0 := by
    intro hz
    have hOne : B (D (0, 1)).2 = 1 :=
      congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) hInvDiff
    rw [hz, map_zero] at hOne
    exact zero_ne_one hOne
  have hInject : Function.Injective D := by
    apply (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_) :
      Function.Injective D.toLinearMap)
    intro v hv
    change D v = 0 at hv
    have hv₁ : v.1 = 0 := by rw [← hfirst v, hv]; rfl
    have hvForm : v = v.2 • ((0, 1) : ℂ × ℂ) := by
      apply Prod.ext
      · simpa using hv₁
      · simp
    have hDform : D v = v.2 • D (0, 1) :=
      (congrArg D hvForm).trans (map_smul D _ _)
    have hv₂ : v.2 * (D (0, 1)).2 = 0 :=
      congrArg Prod.snd (hDform.symm.trans hv)
    exact Prod.ext hv₁ ((mul_eq_zero.mp hv₂).resolve_right hvert)
  have hSurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) rfl).mp hInject
  refine ⟨⟨hInject, hSurj⟩, ?_⟩
  let A := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hInject)
    (LinearMap.range_eq_top.mpr hSurj)
  have hA : A.toContinuousLinearMap = D := ContinuousLinearEquiv.coe_ofBijective ..
  have hStrict : HasStrictFDerivAt F A.toContinuousLinearMap x := by
    rw [hA]
    exact hF.hasStrictFDerivAt
  let r := hStrict.localInverse F A x
  have hrAnalytic : AnalyticAt ℂ r (F x) := by
    obtain ⟨a, hSeries⟩ := hF
    refine ((hStrict.toOpenPartialHomeomorph F).hasFPowerSeriesAt_symm
      hStrict.mem_toOpenPartialHomeomorph_source (i := A) hSeries ?_).analyticAt
    apply (continuousMultilinearCurryFin1 ℂ (ℂ × ℂ) (ℂ × ℂ)).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hSeries.fderiv_eq.symm.trans hA.symm
  have hLeft : ∀ᶠ w in 𝓝 x, r (F w) = w := hStrict.eventually_left_inverse
  have hRight : ∀ᶠ z in 𝓝 (F x), F (r z) = z := hStrict.eventually_right_inverse
  have hrSource : ∀ᶠ z in 𝓝 (F x), q (r z) ∈ e.source := by
    have ht := hStrict.localInverse_continuousAt.tendsto
    rw [hStrict.localInverse_apply_image] at ht
    exact ht.eventually hsource
  refine ⟨r ∘ e, ?_, hLeft, ?_⟩
  · apply hrAnalytic.congr
    filter_upwards [e.eventually_right_inverse' hx] with z hz
    exact (congrArg r hz).symm
  · have ht := (e.continuousAt hx).tendsto
    filter_upwards [ht.eventually hRight, ht.eventually hrSource, e.eventually_left_inverse hx]
      with y hy hySource hyChart
    calc
      q ((r ∘ e) y) = e.symm (F (r (e y))) := (e.left_inv hySource).symm
      _ = y := (congrArg e.symm hy).trans hyChart
