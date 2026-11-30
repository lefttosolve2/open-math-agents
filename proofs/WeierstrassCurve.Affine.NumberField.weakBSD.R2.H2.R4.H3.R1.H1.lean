import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1


/-!
# Logarithmic derivative near a point of finite order

Near 1, L = (z - 1)^m g with g analytic and g(1) nonzero, so (z - 1) L′/L = m + (z - 1) g′/g, which tends to m. Restrict to real z > 1.
-/

open Filter
open scoped Topology

namespace OMAJ

theorem logderiv_bound (L : ℂ → ℂ) (hL : MeromorphicAt L 1) (m : ℤ)
    (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re ≤ (m : ℝ) + 1 / 2 := by
  obtain ⟨g, hg, hg1, hLg⟩ := (meromorphicOrderAt_eq_int_iff hL).1 hm
  simp only [smul_eq_mul] at hLg
  have hgc : ContinuousAt (logDeriv g) 1 := by
    have h1 : ContinuousAt (deriv g) 1 := hg.deriv.continuousAt
    exact h1.div hg.continuousAt hg1
  have hφ : ContinuousAt (fun z : ℂ => ((m : ℂ) + (z - 1) * logDeriv g z).re) 1 :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hgc))
  have hφ1 : ((m : ℂ) + ((1 : ℂ) - 1) * logDeriv g 1).re < (m : ℝ) + 1 / 2 := by
    simp
  have hev1 : ∀ᶠ z in 𝓝 (1 : ℂ), ((m : ℂ) + (z - 1) * logDeriv g z).re < (m : ℝ) + 1 / 2 :=
    hφ.eventually (gt_mem_nhds hφ1)
  have hA : ∀ᶠ z in 𝓝[≠] (1 : ℂ), ∀ᶠ w in 𝓝 z, L w = (w - 1) ^ m * g w := by
    filter_upwards [eventually_eventually_nhdsWithin.2 hLg, self_mem_nhdsWithin] with z hz hz1
    rwa [nhdsWithin_eq_nhds.2 (compl_singleton_mem_nhds hz1)] at hz
  have hB : ∀ᶠ z in 𝓝 (1 : ℂ), g z ≠ 0 ∧ DifferentiableAt ℂ g z := by
    filter_upwards [hg.continuousAt.eventually_ne hg1, hg.eventually_analyticAt] with z h1 h2
    exact ⟨h1, h2.differentiableAt⟩
  have hloc : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
      (z - 1) * logDeriv L z = (m : ℂ) + (z - 1) * logDeriv g z := by
    filter_upwards [hA, nhdsWithin_le_nhds hB, self_mem_nhdsWithin] with z hz hzg hz1
    have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => w - 1) z := differentiableAt_id.sub_const 1
    have hd : logDeriv L z = logDeriv (fun w => (w - 1) ^ m * g w) z := by
      rw [logDeriv_apply, logDeriv_apply, Filter.EventuallyEq.deriv_eq hz, hz.self_of_nhds]
    rw [hd, logDeriv_mul (f := fun w : ℂ => (w - 1) ^ m) (g := g) z (zpow_ne_zero _ hz') hzg.1
      (hd1.zpow (Or.inl hz')) hzg.2,
      logDeriv_fun_zpow hd1, logDeriv_apply, deriv_sub_const, deriv_id'']
    field_simp
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
      rw [Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact_mod_cast (ne_of_gt hx)
  filter_upwards [ht.eventually (hloc.and (nhdsWithin_le_nhds hev1))] with x hx
  rw [hx.1]
  exact hx.2.le

end OMAJ

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1.H1 :=
  fun _ _ _ _ _ _ L hL m hm => OMAJ.logderiv_bound L (hL.1 1) m hm
