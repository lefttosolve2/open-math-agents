import OMAStatements.S_mo_202357

open MeasureTheory Filter Topology

namespace OMA.S_mo_202357_Proof

private lemma hasDerivAt_first_of_contDiff {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2)) (x t : ℝ) :
    HasDerivAt (fun z => F z t) (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x, t) (1, 0)) x := by
  have hdiff : HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x, t)) (x, t) :=
    (hF.differentiable (by norm_num) (x, t)).hasFDerivAt
  have hpair : HasDerivAt (fun z : ℝ => (z, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact hdiff.comp_hasDerivAt x hpair

private lemma hasDerivAt_intervalIntegral_of_contDiff {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2)) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..1, F x t)
      (∫ t in (0 : ℝ)..1, deriv (fun z => F z t) x₀) x₀ := by
  let F' : ℝ → ℝ → ℝ := fun x t => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x, t) (1, 0)
  have hF'_eq : ∀ x t, deriv (fun z => F z t) x = F' x t := fun x t =>
    (hasDerivAt_first_of_contDiff hF x t).deriv
  have hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hF.continuous
  have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    have hcont_fderiv : Continuous (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) :=
      hF.continuous_fderiv (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hcont_fderiv
  have hK : IsCompact (Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hs : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ zero_lt_one
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc 0 1)) :=
    Eventually.of_forall fun x =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F x₀) volume 0 1 :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.uIoc 0 1)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ x ∈ Metric.ball x₀ 1, ‖F' x t‖ ≤ M := by
    refine Eventually.of_forall fun t ht x hx => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact hM (x, t) ⟨⟨by linarith, by linarith⟩, ⟨le_of_lt ht.1, ht.2⟩⟩
  have hbound_int : IntervalIntegrable (fun _ : ℝ => M) volume 0 1 :=
    intervalIntegrable_const
  have hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (fun z => F z t) (F' x t) x :=
    Eventually.of_forall fun t _ x _ => hasDerivAt_first_of_contDiff hF x t
  have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  simpa [hF'_eq] using hres

private lemma reg_sub {f g : OMA.S_mo_202357.Coeff}
    (hf : OMA.S_mo_202357.Reg f) (hg : OMA.S_mo_202357.Reg g) :
    OMA.S_mo_202357.Reg (fun s r t => f s r t - g s r t) :=
  hf.sub hg

private lemma contDiff_slice_s {f : OMA.S_mo_202357.Coeff} (hf : OMA.S_mo_202357.Reg f) (r : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 r p.2) :=
  hf.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

private lemma contDiff_slice_r {f : OMA.S_mo_202357.Coeff} (hf : OMA.S_mo_202357.Reg f) (s : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => f s p.1 p.2) :=
  hf.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))

private lemma hasDerivAt_t {f : OMA.S_mo_202357.Coeff} (hf : OMA.S_mo_202357.Reg f) (s r t : ℝ) :
    HasDerivAt (f s r) (OMA.S_mo_202357.dt f s r t) t := by
  have h1 : ContDiff ℝ 1 (f s r) :=
    hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  exact (h1.differentiable (by norm_num) t).hasDerivAt

private lemma cont_dt {f : OMA.S_mo_202357.Coeff} (hf : OMA.S_mo_202357.Reg f) (s r : ℝ) :
    Continuous (fun t => OMA.S_mo_202357.dt f s r t) := by
  have h1 : ContDiff ℝ 1 (f s r) :=
    hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  exact h1.continuous_deriv (by norm_num)

private lemma cont_ds {f : OMA.S_mo_202357.Coeff} (hf : OMA.S_mo_202357.Reg f) (s r : ℝ) :
    Continuous (fun t => OMA.S_mo_202357.ds f s r t) := by
  have hs := contDiff_slice_s hf r
  have heq : ∀ t, OMA.S_mo_202357.ds f s r t =
      fderiv ℝ (fun p : ℝ × ℝ => f p.1 r p.2) (s, t) (1, 0) :=
    fun t => (hasDerivAt_first_of_contDiff hs s t).deriv
  simp_rw [heq]
  have hcont_fderiv : Continuous (fderiv ℝ (fun p : ℝ × ℝ => f p.1 r p.2)) :=
    hs.continuous_fderiv (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hcont_fderiv).comp
    (continuous_const.prodMk continuous_id)

private lemma cont_dr {f : OMA.S_mo_202357.Coeff} (hf : OMA.S_mo_202357.Reg f) (s r : ℝ) :
    Continuous (fun t => OMA.S_mo_202357.dr f s r t) := by
  have hr := contDiff_slice_r hf s
  have heq : ∀ t, OMA.S_mo_202357.dr f s r t =
      fderiv ℝ (fun p : ℝ × ℝ => f s p.1 p.2) (r, t) (1, 0) :=
    fun t => (hasDerivAt_first_of_contDiff hr r t).deriv
  simp_rw [heq]
  have hcont_fderiv : Continuous (fderiv ℝ (fun p : ℝ × ℝ => f s p.1 p.2)) :=
    hr.continuous_fderiv (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hcont_fderiv).comp
    (continuous_const.prodMk continuous_id)

private theorem main_proof :
    ∀ (A B C P Q : OMA.S_mo_202357.Coeff),
      OMA.S_mo_202357.Reg A → OMA.S_mo_202357.Reg B → OMA.S_mo_202357.Reg C →
      OMA.S_mo_202357.Reg P → OMA.S_mo_202357.Reg Q →
      (∀ s r t, OMA.S_mo_202357.dt C s r t - OMA.S_mo_202357.ds B s r t +
        OMA.S_mo_202357.dr A s r t = 0) →
      (∀ s r t, OMA.S_mo_202357.ds Q s r t - OMA.S_mo_202357.dr P s r t = 0) →
      (∀ s r, C s r 1 = C s r 0) →
      ∀ s r, deriv (fun z => ∫ t in (0 : ℝ)..1, B z r t - Q z r t) s -
        deriv (fun z => ∫ t in (0 : ℝ)..1, A s z t - P s z t) r = 0 := by
  intro A B C P Q hA hB hC hP hQ h1 h2 hper s r
  have hd1 : deriv (fun z => ∫ t in (0 : ℝ)..1, B z r t - Q z r t) s =
      ∫ t in (0 : ℝ)..1, deriv (fun z => B z r t - Q z r t) s :=
    (hasDerivAt_intervalIntegral_of_contDiff (contDiff_slice_s (reg_sub hB hQ) r) s).deriv
  have hd2 : deriv (fun z => ∫ t in (0 : ℝ)..1, A s z t - P s z t) r =
      ∫ t in (0 : ℝ)..1, deriv (fun z => A s z t - P s z t) r :=
    (hasDerivAt_intervalIntegral_of_contDiff (contDiff_slice_r (reg_sub hA hP) s) r).deriv
  have hsub1 : ∀ t, deriv (fun z => B z r t - Q z r t) s =
      OMA.S_mo_202357.ds B s r t - OMA.S_mo_202357.ds Q s r t := by
    intro t
    have hb : DifferentiableAt ℝ (fun z => B z r t) s :=
      (hasDerivAt_first_of_contDiff (contDiff_slice_s hB r) s t).differentiableAt
    have hq : DifferentiableAt ℝ (fun z => Q z r t) s :=
      (hasDerivAt_first_of_contDiff (contDiff_slice_s hQ r) s t).differentiableAt
    exact deriv_sub hb hq
  have hsub2 : ∀ t, deriv (fun z => A s z t - P s z t) r =
      OMA.S_mo_202357.dr A s r t - OMA.S_mo_202357.dr P s r t := by
    intro t
    have ha : DifferentiableAt ℝ (fun z => A s z t) r :=
      (hasDerivAt_first_of_contDiff (contDiff_slice_r hA s) r t).differentiableAt
    have hp : DifferentiableAt ℝ (fun z => P s z t) r :=
      (hasDerivAt_first_of_contDiff (contDiff_slice_r hP s) r t).differentiableAt
    exact deriv_sub ha hp
  rw [hd1, hd2]
  simp_rw [hsub1, hsub2]
  have hint1 : IntervalIntegrable (fun t => OMA.S_mo_202357.ds B s r t -
      OMA.S_mo_202357.ds Q s r t) volume 0 1 :=
    ((cont_ds hB s r).sub (cont_ds hQ s r)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t => OMA.S_mo_202357.dr A s r t -
      OMA.S_mo_202357.dr P s r t) volume 0 1 :=
    ((cont_dr hA s r).sub (cont_dr hP s r)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have heq_int : (fun t => (OMA.S_mo_202357.ds B s r t - OMA.S_mo_202357.ds Q s r t) -
      (OMA.S_mo_202357.dr A s r t - OMA.S_mo_202357.dr P s r t)) =
      fun t => OMA.S_mo_202357.dt C s r t := by
    funext t
    linarith [h1 s r t, h2 s r t]
  rw [heq_int]
  have hftc : ∫ t in (0 : ℝ)..1, OMA.S_mo_202357.dt C s r t = C s r 1 - C s r 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_t hC s r t)
      ((cont_dt hC s r).intervalIntegrable 0 1)
  rw [hftc, hper s r, sub_self]

end OMA.S_mo_202357_Proof

theorem OMA.solution : type_of% @OMA.S_mo_202357.main :=
  OMA.S_mo_202357_Proof.main_proof
