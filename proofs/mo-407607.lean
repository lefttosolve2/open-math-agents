import OMAStatements.S_mo_407607

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace OMA.S_mo_407607

private theorem openStrip (r : ℝ) : IsOpen (strip r) :=
  isOpen_Ioo.preimage continuous_snd

private theorem transport {r b : ℝ} {v : Point → ℝ}
    (hd : ∀ z ∈ strip r, DifferentiableAt ℝ v z)
    (hz : ∀ z ∈ strip r, fderiv ℝ v z (b, 1) = 0)
    (hr : 0 < r) {x t : ℝ} (ht : t ∈ Ioo (-r) r) :
    v (x, t) = v (x - t * b, 0) := by
  let path : ℝ → Point := fun s => (x - t * b, 0) + s • (b, 1)
  have hs (s : ℝ) (hm : s ∈ Ioo (-r) r) : path s ∈ strip r := by
    change (path s).2 ∈ Ioo (-r) r
    simpa [path] using hm
  have hder (s : ℝ) (hm : s ∈ Ioo (-r) r) :
      HasDerivAt (v ∘ path) 0 s := by
    have hp : HasDerivAt path (b, 1) s := by
      simpa [path] using (((hasDerivAt_id s).smul_const (b, (1 : ℝ))).const_add
        ((x - t * b, 0) : Point))
    simpa only [hz _ (hs s hm)] using
      (hd _ (hs s hm)).hasFDerivAt.comp_hasDerivAt s hp
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero
    (convex_Ioo (-r) r).isPreconnected
    (fun s hm => (hder s hm).differentiableAt.differentiableWithinAt)
    (fun s hm => (hder s hm).deriv) ht
    (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith, hr⟩)
  change v (path t) = v (path 0) at he
  have htpath : path t = (x,t) := by ext <;> simp [path]
  rw [htpath] at he
  simpa [path] using he

end OMA.S_mo_407607

namespace OMA.S_mo_407607

theorem arbitrary_smooth_data_need_not_admit_time_analytic_solutions :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      ¬ ∃ (r : ℝ) (u : Point → ℝ), 0 < r ∧ wave r u ∧
        (∀ x, u (x, 0) = f x) ∧
        (∀ x, directional temporal u (x, 0) = g x) ∧
        AnalyticAt ℝ (fun t : ℝ => u (0, t)) 0 := by
  let f := expNegInvGlue
  refine ⟨f, deriv f, expNegInvGlue.contDiff, ?_, ?_⟩
  · exact (contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).2
  · rintro ⟨r, u, hr, ⟨hu, hpde⟩, hinit, hvel, hana⟩
    have hs (z : Point) (hz : z ∈ strip r) : ContDiffAt ℝ 2 u z :=
      (hu z hz).contDiffAt ((openStrip r).mem_nhds hz)
    have hdu (z : Point) (hz : z ∈ strip r) : DifferentiableAt ℝ u z :=
      (hs z hz).differentiableAt (by norm_num)
    have hddu (z : Point) (hz : z ∈ strip r) :
        DifferentiableAt ℝ (fderiv ℝ u) z :=
      ((hs z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    let v := directional (temporal - spatial) u
    have hv (z : Point) (hz : z ∈ strip r) : DifferentiableAt ℝ v z :=
      (hddu z hz).clm_apply (differentiableAt_const (temporal - spatial))
    have hvp (z : Point) (hz : z ∈ strip r) : fderiv ℝ v z (1, 1) = 0 := by
      change fderiv ℝ (fun w => fderiv ℝ u w (temporal - spatial)) z (1, 1) = 0
      rw [fderiv_clm_apply (hddu z hz) (differentiableAt_const (temporal - spatial))]
      have ha : ((1, 1) : Point) = spatial + temporal := by
        ext <;> norm_num [spatial, temporal]
      rw [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ha]
      change fderiv ℝ (fderiv ℝ u) z (spatial + temporal) (temporal - spatial) = 0
      simp only [map_add, add_apply, map_sub]
      have hsym := (hs z hz).isSymmSndFDerivAt (show minSmoothness ℝ 2 ≤ 2 by simp)
        spatial temporal
      linarith [hpde z hz]
    have hzero (x : ℝ) : (x, 0) ∈ strip r := ⟨by linarith, hr⟩
    have hsp (x : ℝ) : directional spatial u (x, 0) = deriv f x := by
      have hcurve : HasDerivAt (fun y : ℝ => (y, (0 : ℝ))) spatial x := by
        exact (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
      have hh := (hdu _ (hzero x)).hasFDerivAt.comp_hasDerivAt x hcurve
      have heq : (fun y : ℝ => u (y, 0)) = f := funext hinit
      exact (show HasDerivAt (fun y : ℝ => u (y, 0)) (directional spatial u (x, 0)) x
        from hh).deriv.symm.trans (congrFun (congrArg deriv heq) x)
    have vzero (x : ℝ) : v (x, 0) = 0 := by
      change fderiv ℝ u (x, 0) (temporal - spatial) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr ((hvel x).trans (hsp x).symm)
    have huvec (z : Point) (hz : z ∈ strip r) : fderiv ℝ u z (-1, 1) = 0 := by
      have ht : z.2 ∈ Ioo (-r) r := hz
      have he := transport hv hvp hr (x := z.1) ht
      have hpoint : ((-1, 1) : Point) = temporal - spatial := by
        ext <;> norm_num [temporal, spatial]
      rw [hpoint]
      exact he.trans (vzero _)
    apply expNegInvGlue.not_analyticAt_zero
    refine hana.congr ?_
    filter_upwards [Ioo_mem_nhds (show -r < 0 by linarith) hr] with t ht
    have he := transport hdu huvec hr (x := 0) ht
    simpa [hinit, f] using he

end OMA.S_mo_407607

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407607.main) := by
  intro h
  obtain ⟨f, g, hf, hg, hbad⟩ :=
    OMA.S_mo_407607.arbitrary_smooth_data_need_not_admit_time_analytic_solutions
  exact hbad (h f g hf hg)
