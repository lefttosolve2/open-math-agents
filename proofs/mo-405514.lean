import OMAStatements.S_mo_405514

open OMA.S_mo_405514
open Filter Metric Set
open scoped Topology

namespace OMA.P_mo_405514

lemma exE : ∃ e : OpenPartialHomeomorph ℂ ℂ, (∀ z, e z = z ^ 2) ∧ (1 : ℂ) ∈ e.source ∧
    AnalyticAt ℂ (fun w => e.symm w) (e 1) := by
  have h := hasStrictDerivAt_pow 2 (1 : ℂ)
  have hne : ((2 : ℕ) : ℂ) * (1 : ℂ) ^ (2 - 1) ≠ 0 := by norm_num
  have hF := h.hasStrictFDerivAt_equiv hne
  have hsrc : (1 : ℂ) ∈ (hF.toOpenPartialHomeomorph (fun z : ℂ => z ^ 2)).source :=
    hF.mem_toOpenPartialHomeomorph_source
  have hAn : AnalyticAt ℂ (hF.toOpenPartialHomeomorph (fun z : ℂ => z ^ 2)) (1 : ℂ) := by
    rw [hF.toOpenPartialHomeomorph_coe]
    fun_prop
  have hfd : fderiv ℂ (hF.toOpenPartialHomeomorph (fun z : ℂ => z ^ 2)) (1 : ℂ) =
      ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hne) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) := by
    rw [hF.toOpenPartialHomeomorph_coe]
    exact hF.hasFDerivAt.fderiv
  exact ⟨hF.toOpenPartialHomeomorph (fun z : ℂ => z ^ 2), fun z => rfl, hsrc,
    (hF.toOpenPartialHomeomorph (fun z : ℂ => z ^ 2)).analyticAt_symm' hsrc hAn hfd⟩

end OMA.P_mo_405514

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405514.main) := by
  intro H
  obtain ⟨e, hc, h1, hInv⟩ := OMA.P_mo_405514.exE
  have hAn : AnalyticAt ℂ (fun z => e z) (1 : ℂ) := by
    have hfun : (fun z => e z) = fun z : ℂ => z ^ 2 := funext hc
    rw [hfun]
    fun_prop
  have hK1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 2 := by
    rw [mem_closedBall_zero_iff, norm_one]; norm_num
  obtain ⟨U, ε, Φ, hU, hKU, hε, hΦ, -, hgerm⟩ :=
    H (closedBall (0 : ℂ) 2) (isCompact_closedBall 0 2) 1 hK1 e h1 hAn hInv 1
  have hsub : ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) 2 ⊆ ball (0 : ℂ) ε ×ˢ U :=
    Set.prod_mono subset_rfl (ball_subset_closedBall.trans hKU)
  have hS : IsPreconnected (ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) 2) :=
    ((convex_ball (0 : ℂ) ε).prod (convex_ball (0 : ℂ) 2)).isPreconnected
  have hF1 : AnalyticOnNhd ℂ (fun tz : ℂ × ℂ => Φ tz * Φ tz) (ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) 2) :=
    fun x hx => (hΦ x (hsub hx)).mul (hΦ x (hsub hx))
  have hG : AnalyticOnNhd ℂ (fun tz : ℂ × ℂ => tz.2 * tz.2 + tz.1)
      (ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) 2) :=
    fun x _ => (analyticAt_snd.mul analyticAt_snd).add analyticAt_fst
  have h0 : ((0 : ℂ), (1 : ℂ)) ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) 2 := by
    refine ⟨mem_ball_self hε, ?_⟩
    show (1 : ℂ) ∈ ball (0 : ℂ) 2
    rw [mem_ball_zero_iff, norm_one]; norm_num
  have hcont : Continuous (fun tz : ℂ × ℂ => tz.2 ^ 2 + tz.1 * 1) := by fun_prop
  have hmem1 : ((0 : ℂ), (1 : ℂ)).2 ^ 2 + ((0 : ℂ), (1 : ℂ)).1 * 1 ∈ e.target := by
    have h2 := e.map_source h1
    rw [hc] at h2
    simpa using h2
  have htgt : ∀ᶠ tz : ℂ × ℂ in 𝓝 ((0 : ℂ), (1 : ℂ)), tz.2 ^ 2 + tz.1 * 1 ∈ e.target :=
    hcont.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem1)
  have hev : (fun tz : ℂ × ℂ => Φ tz * Φ tz) =ᶠ[𝓝 ((0 : ℂ), (1 : ℂ))]
      (fun tz : ℂ × ℂ => tz.2 * tz.2 + tz.1) := by
    filter_upwards [hgerm, htgt] with tz ha hb
    have hr : e (e.symm (e tz.2 + tz.1 * 1)) = e tz.2 + tz.1 * 1 :=
      e.right_inv (by rw [hc]; exact hb)
    rw [hc, hc] at hr
    show Φ tz * Φ tz = tz.2 * tz.2 + tz.1
    rw [ha]
    show e.symm (e tz.2 + tz.1 * 1) * e.symm (e tz.2 + tz.1 * 1) = tz.2 * tz.2 + tz.1
    rw [← pow_two, hc tz.2, hr]
    ring
  have heq := hF1.eqOn_of_preconnected_of_eventuallyEq hG hS h0 hev
  have hg : ∀ t ∈ ball (0 : ℂ) ε, Φ (t, 0) * Φ (t, 0) = t := by
    intro t ht
    have h3 := heq (show (t, (0 : ℂ)) ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) 2 from
      ⟨ht, mem_ball_self (by norm_num)⟩)
    simpa using h3
  have h00 : ((0 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) ε ×ˢ U :=
    ⟨mem_ball_self hε, hKU (mem_closedBall_self (by norm_num))⟩
  have hd : DifferentiableAt ℂ Φ ((fun t : ℂ => (t, (0 : ℂ))) 0) := (hΦ _ h00).differentiableAt
  have hpair : DifferentiableAt ℂ (fun t : ℂ => (t, (0 : ℂ))) 0 := by fun_prop
  have hd2 : DifferentiableAt ℂ (fun t : ℂ => Φ (t, 0)) 0 :=
    DifferentiableAt.comp (0 : ℂ) hd hpair
  have hder := hd2.hasDerivAt
  have hmul := hder.mul hder
  have hevt : (fun t : ℂ => t) =ᶠ[𝓝 (0 : ℂ)] (fun t : ℂ => Φ (t, 0) * Φ (t, 0)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hε] with t ht
    exact (hg t ht).symm
  have hid := hmul.congr_of_eventuallyEq hevt
  have huniq := hid.unique (hasDerivAt_id' (0 : ℂ))
  have hz : Φ ((0 : ℂ), (0 : ℂ)) = 0 := by
    have h4 := hg 0 (mem_ball_self hε)
    exact mul_self_eq_zero.mp h4
  rw [hz] at huniq
  simp at huniq
