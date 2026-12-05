import OMAStatements.S_mo_405514
open OMA.S_mo_405514
open Filter Metric Set
open scoped Topology
namespace OMAAux_S_mo_405514
open Filter Metric Set
open scoped Topology
theorem main_aux : ¬ (∀ (K : Set ℂ) (hK : IsCompact K) (p : ℂ) (hp : p ∈ K)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : p ∈ e.source)
    (hForward : AnalyticAt ℂ (fun z => e z) p)
    (hInverse : AnalyticAt ℂ (fun w => e.symm w) (e p)) (v : ℂ),
    ∃ (U : Set ℂ) (ε : ℝ) (Φ : ℂ × ℂ → ℂ),
      IsOpen U ∧ K ⊆ U ∧ 0 < ε ∧
      AnalyticOnNhd ℂ Φ (ball 0 ε ×ˢ U) ∧
      (∀ z ∈ U, Φ (0, z) = z) ∧
      Φ =ᶠ[𝓝 ((0 : ℂ), p)] (fun tz => e.symm (e tz.2 + tz.1 * v))) := by
  intro h
  have hd : HasStrictDerivAt (fun z : ℂ => z ^ 2) 2 1 := by
    simpa using hasStrictDerivAt_pow 2 (1 : ℂ)
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  let e : OpenPartialHomeomorph ℂ ℂ :=
    (hd.hasStrictFDerivAt_equiv h2).toOpenPartialHomeomorph (fun z : ℂ => z ^ 2)
  have hcoe : ∀ z, e z = z ^ 2 := fun z => rfl
  have h1s : (1 : ℂ) ∈ e.source :=
    (hd.hasStrictFDerivAt_equiv h2).mem_toOpenPartialHomeomorph_source
  have h1t : (1 : ℂ) ∈ e.target := by
    have := e.map_source h1s
    rwa [hcoe, one_pow] at this
  have he1 : e 1 = 1 := by rw [hcoe, one_pow]
  have hs1 : e.symm 1 = 1 := by
    have := e.left_inv h1s
    rwa [he1] at this
  have hfa : AnalyticAt ℂ (fun z => e z) 1 := by
    have : AnalyticAt ℂ (fun z : ℂ => z ^ 2) 1 := analyticAt_id.pow 2
    exact this
  have hinv : AnalyticAt ℂ (fun w => e.symm w) (e 1) := by
    rw [he1]
    have hne : ∀ᶠ w in 𝓝 (1 : ℂ), w ∈ e.target ∧ e.symm w ≠ 0 := by
      refine Filter.Eventually.and (e.open_target.mem_nhds h1t) ?_
      have hc : ContinuousAt e.symm 1 := e.continuousAt_symm h1t
      refine hc.eventually_ne ?_
      rw [hs1]
      exact one_ne_zero
    refine Complex.analyticAt_iff_eventually_differentiableAt.2 (hne.mono fun w hw => ?_)
    have hdw : HasDerivAt e (2 * e.symm w) (e.symm w) := by
      have : HasDerivAt (fun z : ℂ => z ^ 2) (2 * e.symm w) (e.symm w) := by
        simpa using hasDerivAt_pow 2 (e.symm w)
      exact this
    exact (e.hasDerivAt_symm hw.1 (mul_ne_zero h2 hw.2) hdw).differentiableAt
  obtain ⟨U, ε, Φ, hU, hKU, hε, hΦ, h0, hev⟩ :=
    h (closedBall (0 : ℂ) 2) (isCompact_closedBall _ _) 1 (by simp) e h1s hfa hinv 1
  have hmem : ∀ z ∈ U, ((0 : ℂ), z) ∈ ball (0 : ℂ) ε ×ˢ U := fun z hz => ⟨mem_ball_self hε, hz⟩
  let g : ℂ → ℂ := fun z => fderiv ℂ Φ (0, z) (1, 0)
  have hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 2) := by
    intro z hz
    have hf : AnalyticAt ℂ (fderiv ℂ Φ) (0, z) := hΦ.fderiv _ (hmem z (hKU hz))
    have hpair : AnalyticAt ℂ (fun y : ℂ => ((0 : ℂ), y)) z := analyticAt_const.prod analyticAt_id
    have hcomp : AnalyticAt ℂ (fun y : ℂ => fderiv ℂ Φ (0, y)) z := hf.comp_of_eq hpair rfl
    exact ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp hcomp
  have hF : AnalyticOnNhd ℂ (fun z => 2 * z * g z - 1) (closedBall (0 : ℂ) 2) := fun z hz =>
    ((analyticAt_const.mul analyticAt_id).mul (hg z hz)).sub analyticAt_const
  have hnear : (fun z => 2 * z * g z - 1) =ᶠ[𝓝 (1 : ℂ)] 0 := by
    have htar : ∀ᶠ tz in 𝓝 ((0 : ℂ), (1 : ℂ)), tz.2 ^ 2 + tz.1 * 1 ∈ e.target := by
      have hc : ContinuousAt (fun tz : ℂ × ℂ => tz.2 ^ 2 + tz.1 * 1) (0, 1) := by fun_prop
      refine hc.preimage_mem_nhds (e.open_target.mem_nhds ?_)
      simpa using h1t
    have hsq : ∀ᶠ tz in 𝓝 ((0 : ℂ), (1 : ℂ)), (Φ tz) ^ 2 = tz.2 ^ 2 + tz.1 := by
      filter_upwards [hev, htar] with tz h3 h4
      have := e.right_inv h4
      rw [hcoe] at this
      rw [h3, hcoe, this, mul_one]
    have hsw : ∀ᶠ zt in 𝓝 (1 : ℂ) ×ˢ 𝓝 (0 : ℂ), (Φ (zt.2, zt.1)) ^ 2 = zt.1 ^ 2 + zt.2 := by
      rw [nhds_prod_eq] at hsq
      exact (Filter.tendsto_prod_swap (f := 𝓝 (1 : ℂ)) (g := 𝓝 (0 : ℂ))).eventually hsq
    have hUn : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ U :=
      hU.mem_nhds (hKU (by simp))
    filter_upwards [hsw.curry, hUn] with z hz hzU
    have hdΦ : HasDerivAt (fun t => Φ (t, z)) (g z) 0 :=
      (hΦ _ (hmem z hzU)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) z))
    have h5 : HasDerivAt (fun t => Φ (t, z) ^ 2) (2 * z * g z) 0 := by
      have h7 := hdΦ.pow 2
      have h8 : ((2 : ℕ) : ℂ) * Φ (0, z) ^ (2 - 1) * g z = 2 * z * g z := by
        rw [h0 z hzU]
        norm_num
      rw [h8] at h7
      exact h7
    have h6 : HasDerivAt (fun t => Φ (t, z) ^ 2) 1 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_add (z ^ 2)).congr_of_eventuallyEq hz
    have := h5.unique h6
    show 2 * z * g z - 1 = 0
    rw [this, sub_self]
  have hzero := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_closedBall (0 : ℂ) 2).isPreconnected (show (1 : ℂ) ∈ closedBall (0 : ℂ) 2 by simp) hnear
  have := hzero (show (0 : ℂ) ∈ closedBall (0 : ℂ) 2 by simp)
  simp at this
end OMAAux_S_mo_405514

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405514.main) := by exact @OMAAux_S_mo_405514.main_aux
