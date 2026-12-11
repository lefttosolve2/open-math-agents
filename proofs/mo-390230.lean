import OMAStatements.S_mo_390230

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open OMA.S_mo_390230

/-- The increasing positive component of a real kernel value. -/
private def positivePart (t : ℝ) : ℝ :=
  max t 0 + Real.exp (min t 0)

private def negativePart (t : ℝ) : ℝ :=
  min t 0 - Real.exp (min t 0)

private theorem positive_add_negative (t : ℝ) :
    positivePart t + negativePart t = t := by
  rcases le_total t 0 with ht | ht
  · simp [positivePart, negativePart, max_eq_right ht, min_eq_left ht]
  · simp [positivePart, negativePart, max_eq_left ht, min_eq_right ht]

private theorem positive_nonneg (t : ℝ) : 0 ≤ positivePart t :=
  add_nonneg (le_max_right _ _) (Real.exp_pos _).le

private theorem negative_nonpos (t : ℝ) : negativePart t ≤ 0 :=
  sub_nonpos.mpr ((min_le_right _ _).trans (Real.exp_pos _).le)

private theorem positive_strictMono : StrictMono positivePart := by
  intro s t hst
  unfold positivePart
  by_cases ht : t ≤ 0
  · rw [max_eq_right (hst.le.trans ht), max_eq_right ht,
      min_eq_left (hst.le.trans ht), min_eq_left ht]
    simpa only [zero_add] using Real.exp_lt_exp.mpr hst
  · refine add_lt_add_of_lt_of_le ?_ (Real.exp_le_exp.mpr (min_le_min_right 0 hst.le))
    rw [max_eq_left (le_of_lt (lt_of_not_ge ht))]
    exact max_lt hst (lt_of_not_ge ht)

private theorem negative_mono : Monotone negativePart := by
  intro s t hst
  have ha : min s 0 ≤ min t 0 := min_le_min_right 0 hst
  have hb : min t 0 ≤ 0 := min_le_right _ _
  have he : Real.exp (min t 0) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hb
  have hbound :
      Real.exp (min t 0) - Real.exp (min s 0) ≤ min t 0 - min s 0 := by
    calc
      _ = Real.exp (min t 0) * (1 - Real.exp (min s 0 - min t 0)) := by
        rw [Real.exp_sub]
        field_simp
      _ ≤ Real.exp (min t 0) * (min t 0 - min s 0) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (min s 0 - min t 0)]
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ha)
  unfold negativePart
  linarith

private theorem rearrangement_mass {n : ℕ} {f fstar : Point n → ℝ}
    (hf : Rearrangement f fstar) (hfi : Integrable f) :
    Integrable fstar ∧ (∫ x, f x) = ∫ x, fstar x := by
  obtain ⟨hfm, hfsm, hf0, hfs0, _, hlev⟩ := hf
  have hfe : 0 ≤ᵐ[volume] f := Eventually.of_forall hf0
  have hfse : 0 ≤ᵐ[volume] fstar := Eventually.of_forall hfs0
  have hl : (∫⁻ x, ENNReal.ofReal (f x)) = ∫⁻ x, ENNReal.ofReal (fstar x) := by
    rw [lintegral_eq_lintegral_meas_lt volume hfe hfm.aemeasurable,
      lintegral_eq_lintegral_meas_lt volume hfse hfsm.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hlev t ht
  constructor
  · refine ⟨hfsm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hfse, ← hl]
    exact hfi.lintegral_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hfe hfm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hfse hfsm.aestronglyMeasurable, hl]

private theorem integrable_split {n : ℕ} {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hfm : Measurable f) (hhm : Measurable h) (hgm : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hfi : Integrable f) (hhi : Integrable h) (hi : Integrable (interaction f h g)) :
    Integrable (interaction f h (positivePart ∘ g)) ∧
      Integrable (interaction f h (negativePart ∘ g)) := by
  have hw := hfi.mul_prod hhi
  have hp : Measurable (interaction f h (positivePart ∘ g)) := by
    unfold interaction positivePart
    simp only [Function.comp_apply]
    fun_prop
  have hb : Integrable (fun z : Point n × Point n => ‖interaction f h g z‖ + f z.1 * h z.2) :=
    hi.norm.add hw
  have hpint : Integrable (interaction f h (positivePart ∘ g)) := by
    apply hb.mono' hp.aestronglyMeasurable
    filter_upwards [] with z
    let t := g ‖z.1 - z.2‖
    let w := f z.1 * h z.2
    have hw0 : 0 ≤ w := mul_nonneg (hf0 _) (hh0 _)
    change |w * positivePart t| ≤ |w * t| + w
    rw [abs_mul, abs_of_nonneg hw0, abs_of_nonneg (positive_nonneg t), abs_mul,
      abs_of_nonneg hw0, ← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ hw0
    have he : Real.exp (min t 0) ≤ 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (min_le_right t 0)
    have hm : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
    exact add_le_add hm he
  refine ⟨hpint, ?_⟩
  convert hi.sub hpint using 1
  ext z
  simp only [interaction, Function.comp_apply, Pi.sub_apply]
  rw [← mul_sub]
  congr 1
  linarith [positive_add_negative (g ‖z.1 - z.2‖)]

private theorem energy_split {n : ℕ} {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hp : Integrable (interaction f h (positivePart ∘ g)))
    (hq : Integrable (interaction f h (negativePart ∘ g))) :
    energy f h g = energy f h (positivePart ∘ g) + energy f h (negativePart ∘ g) := by
  unfold energy
  rw [← integral_add hp hq]
  congr 1
  ext z
  simp only [interaction, Function.comp_apply, ← mul_add, positive_add_negative]

private def clip (k : ℝ → ℝ) (j : ℕ) (r : ℝ) : ℝ := max (k r) (-(j : ℝ))

/-- The lower truncations of a nonpositive kernel converge in the interaction. -/
private theorem clip_convergence {n : ℕ} {f h : Point n → ℝ} {k : ℝ → ℝ}
    (hfm : Measurable f) (hhm : Measurable h) (hkm : Measurable k)
    (hk0 : ∀ r, k r ≤ 0) (hi : Integrable (interaction f h k)) :
    (∀ j, Integrable (interaction f h (clip k j))) ∧
      Tendsto (fun j => energy f h (clip k j)) atTop (𝓝 (energy f h k)) := by
  have hm (j : ℕ) : Measurable (interaction f h (clip k j)) := by
    unfold interaction clip
    fun_prop
  have hb (j : ℕ) (z : Point n × Point n) :
      ‖interaction f h (clip k j) z‖ ≤ ‖interaction f h k z‖ := by
    simp only [interaction, Real.norm_eq_abs, abs_mul, clip]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [abs_of_nonpos (max_le (hk0 _) (neg_nonpos.mpr (Nat.cast_nonneg j))), abs_of_nonpos (hk0 _)]
    exact neg_le_neg (le_max_left _ _)
  refine ⟨fun j => hi.norm.mono' (hm j).aestronglyMeasurable (Eventually.of_forall (hb j)), ?_⟩
  apply tendsto_integral_of_dominated_convergence _ (fun j => (hm j).aestronglyMeasurable)
    hi.norm (fun j => Eventually.of_forall (hb j))
  filter_upwards [] with z
  obtain ⟨m, hm⟩ := exists_nat_ge (-(k ‖z.1 - z.2‖))
  apply tendsto_const_nhds.congr'
  refine eventually_atTop.2 ⟨m, fun j hj => ?_⟩
  have hj' : (m : ℝ) ≤ j := by exact_mod_cast hj
  have hk : -(j : ℝ) ≤ k ‖z.1 - z.2‖ := by linarith
  simp [interaction, clip, max_eq_left hk]

private theorem energy_shift {n : ℕ} {f h : Point n → ℝ} {k : ℝ → ℝ}
    (hi : Integrable (interaction f h k)) (hfi : Integrable f) (hhi : Integrable h)
    (a : ℝ) :
    Integrable (interaction f h (fun r => k r + a)) ∧
      energy f h (fun r => k r + a) = energy f h k + (∫ x, f x) * (∫ y, h y) * a := by
  have he : interaction f h (fun r => k r + a) =
      interaction f h k + fun z => (f z.1 * h z.2) * a := by
    ext z
    simp [interaction, mul_add]
  rw [he]
  have hw := (hfi.mul_prod hhi).mul_const a
  refine ⟨hi.add hw, ?_⟩
  unfold energy
  rw [he]
  simp only [Pi.add_apply]
  rw [integral_add hi hw, integral_mul_const]
  rw [Measure.volume_eq_prod (Point n) (Point n), integral_prod_mul]

private theorem translate_energy {n : ℕ} {f h fstar hstar : Point n → ℝ} {g : ℝ → ℝ}
    (ht : CommonTranslate f h fstar hstar) :
    energy f h g = energy fstar hstar g := by
  obtain ⟨a, hfa, hha⟩ := ht
  have h₁ := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Point n)))).ae_eq_comp hfa
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Point n)))).ae_eq_comp hha
  unfold energy
  calc
    _ = ∫ z : Point n × Point n, interaction fstar hstar g (z - (a, a)) := by
      apply integral_congr_ae
      filter_upwards [h₁, h₂] with z hz₁ hz₂
      simp only [interaction, Prod.fst_sub, Prod.snd_sub]
      rw [show z.1 - a - (z.2 - a) = z.1 - z.2 by abel]
      change f z.1 = fstar (z.1 - a) at hz₁
      change h z.2 = hstar (z.2 - a) at hz₂
      rw [hz₁, hz₂]
    _ = _ := by
      have hp := measurePreserving_sub_right (volume : Measure (Point n)) a
      have hpp : MeasurePreserving (fun z : Point n × Point n => z - (a, a)) volume volume := by
        rw [Measure.volume_eq_prod]
        exact hp.prod hp
      have hm : MeasurableEmbedding (fun z : Point n × Point n => z - (a, a)) := by
        simp only [sub_eq_add_neg]
        exact (MeasurableEquiv.addRight (-(a, a))).measurableEmbedding
      exact hpp.integral_comp hm _

private theorem exists_positive_of_ae {n : ℕ} {h : Point n → ℝ}
    (hh0 : ∀ y, 0 ≤ h y) (hhn : ¬ (h =ᵐ[volume] 0))
    {P : Point n → Prop} (hp : ∀ᵐ y ∂volume, P y) :
    ∃ y, 0 < h y ∧ P y := by
  by_contra! hnone
  apply hhn
  filter_upwards [hp] with y hy
  exact le_antisymm (le_of_not_gt fun hpos => hnone y hpos hy) (hh0 y)

private theorem ae_dist_ne {n : ℕ} [Nontrivial (Point n)] (x : Point n) (r : ℝ) :
    ∀ᵐ y ∂volume, ‖x - y‖ ≠ r := by
  have hz : ∀ᵐ y ∂volume, y ∉ Metric.sphere x r := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      Measure.addHaar_sphere (volume : Measure (Point n)) x r
  filter_upwards [hz] with y hy
  simpa only [Metric.mem_sphere, dist_eq_norm, norm_sub_rev] using hy

/-- A negative tail and absolute integrability of the interaction force finite mass. -/
private theorem signed_integrable_left {n : ℕ} [Nontrivial (Point n)]
    {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hh0 : ∀ y, 0 ≤ h y) (hhn : ¬ (h =ᵐ[volume] 0))
    (hgs : StrictAntiOn g (Ioi 0)) {R : ℝ} (hR : 0 < R) (hgR : g R < 0)
    (hi : Integrable (interaction f h g)) : Integrable f := by
  have hslices : ∀ᵐ y ∂volume, Integrable (fun x => interaction f h g (x, y)) :=
    hi.prod_left_ae
  have hbound {y : Point n} (hy : 0 < h y)
      (hyi : Integrable (fun x => interaction f h g (x, y)))
      {u : Set (Point n)} (hu : MeasurableSet u) {c : ℝ} (hc : 0 < c)
      (hlower : ∀ x ∈ u, c ≤ |g ‖x - y‖|) : IntegrableOn f u := by
    have hnorm := (hyi.norm.div_const (h y * c)).integrableOn (s := u)
    apply hnorm.mono' hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hu] with x hx
    have hlow := hlower x hx
    simp only [interaction, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x), abs_of_pos hy]
    apply (le_div_iff₀ (mul_pos hy hc)).2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hlow (mul_nonneg (hf0 x) hy.le)
  have hloc : LocallyIntegrable f := by
    intro x
    obtain ⟨y, hy, hyi, hyne⟩ := exists_positive_of_ae hh0 hhn
      (hslices.and (ae_dist_ne x 0))
    obtain ⟨z, hz, hzi, hzne, hzneq⟩ := exists_positive_of_ae hh0 hhn
      (hslices.and ((ae_dist_ne x 0).and (ae_dist_ne x ‖x - y‖)))
    have hsmall_large (a b : Point n) (ha : 0 < h a) (hb : 0 < h b)
        (hai : Integrable (fun t => interaction f h g (t, a)))
        (hbi : Integrable (fun t => interaction f h g (t, b)))
        (hxa : 0 < ‖x - a‖) (hab : ‖x - a‖ < ‖x - b‖) :
        IntegrableAtFilter f (𝓝 x) volume := by
      obtain ⟨s, has, hsb⟩ := exists_between hab
      have hs := hxa.trans has
      by_cases hsg : g s < 0
      · let u := {t : Point n | s < ‖t - b‖}
        have ho : IsOpen u := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        refine ⟨u, ho.mem_nhds hsb, hbound hb hbi ho.measurableSet (neg_pos.mpr hsg) ?_⟩
        intro t ht
        have hg := hgs.antitoneOn (show s ∈ Ioi (0 : ℝ) from hs)
          (show ‖t - b‖ ∈ Ioi (0 : ℝ) from hs.trans ht) ht.le
        rw [abs_of_nonpos (hg.trans hsg.le)]
        exact neg_le_neg hg
      · obtain ⟨r, har, hrs⟩ := exists_between has
        have hr := hxa.trans har
        have hgr := lt_of_le_of_lt (le_of_not_gt hsg) (hgs hr hs hrs)
        let u := {t : Point n | ‖t - a‖ ∈ Ioo (0 : ℝ) r}
        have ho : IsOpen u := isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm
        refine ⟨u, ho.mem_nhds ⟨hxa, har⟩, hbound ha hai ho.measurableSet hgr ?_⟩
        intro t ht
        exact (hgs.antitoneOn ht.1 hr ht.2.le).trans (le_abs_self _)
    rcases lt_or_gt_of_ne hzneq with hlt | hgt
    · exact hsmall_large z y hz hy hzi hyi (lt_of_le_of_ne (norm_nonneg _) hzne.symm) hlt
    · exact hsmall_large y z hy hz hyi hzi (lt_of_le_of_ne (norm_nonneg _) hyne.symm) hgt
  obtain ⟨y, hy, hyi⟩ := exists_positive_of_ae hh0 hhn hslices
  have hins := hloc.integrableOn_isCompact (isCompact_closedBall y R)
  have hout : IntegrableOn f (Metric.closedBall y R)ᶜ := by
    refine hbound hy hyi Metric.isClosed_closedBall.measurableSet.compl (neg_pos.mpr hgR) ?_
    intro x hx
    have hxR : R < ‖x - y‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hg := hgs.antitoneOn hR (hR.trans hxR) hxR.le
    rw [abs_of_nonpos (hg.trans hgR.le)]
    exact neg_le_neg hg
  rw [← integrableOn_univ, ← union_compl_self (Metric.closedBall y R), integrableOn_union]
  exact ⟨hins, hout⟩

private theorem signed_integrable_right {n : ℕ} [Nontrivial (Point n)]
    {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hhm : Measurable h) (hf0 : ∀ x, 0 ≤ f x)
    (hh0 : ∀ y, 0 ≤ h y) (hfn : ¬ (f =ᵐ[volume] 0))
    (hgs : StrictAntiOn g (Ioi 0)) {R : ℝ} (hR : 0 < R) (hgR : g R < 0)
    (hi : Integrable (interaction f h g)) : Integrable h := by
  apply signed_integrable_left hhm hh0 hf0 hfn hgs hR hgR
  have he : interaction h f g = interaction f h g ∘ Prod.swap := by
    funext z
    simp only [interaction, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    rw [norm_sub_rev z.1 z.2, mul_comm (h z.1) (f z.2)]
  rw [he, Measure.volume_eq_prod]
  exact hi.swap

private theorem max_zero_interaction_ae {n : ℕ} [Nontrivial (Point n)]
    {f h : Point n → ℝ} {g : ℝ → ℝ} (hgn : ∀ r > 0, 0 ≤ g r) :
    interaction f h (fun r => max (g r) 0) =ᵐ[volume] interaction f h g := by
  have hz : ∀ᵐ z : Point n × Point n ∂volume, ‖z.1 - z.2‖ ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.ae_prod_iff_ae_ae
      (show MeasurableSet {z : Point n × Point n | ‖z.1 - z.2‖ ≠ 0} from by
        exact (isOpen_ne_fun (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet)).2
      (Eventually.of_forall fun x => ae_dist_ne x 0)
  filter_upwards [hz] with z hz
  have hz' := lt_of_le_of_ne (norm_nonneg _) hz.symm
  simp only [interaction, max_eq_left (hgn _ hz')]

theorem OMA.solution : type_of% @OMA.S_mo_390230.main := by
  intro n hn f h fstar hstar g hf hh hfn hhn hRiesz hgm hgs hi his
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hsign : ∃ R > 0, g R < 0
  swap
  · push Not at hsign
    have he := max_zero_interaction_ae (f := f) (h := h) hsign
    have hes := max_zero_interaction_ae (f := fstar) (h := hstar) hsign
    have hr : StrictAntiOn (fun r => max (g r) 0) (Ioi 0) := by
      intro x hx y hy hxy
      simpa only [max_eq_left (hsign x hx), max_eq_left (hsign y hy)] using hgs hx hy hxy
    have hm : Measurable (fun r => max (g r) 0) := by fun_prop
    obtain ⟨hle, heq⟩ := hRiesz _ hm (fun _ => le_max_right _ _) hr.antitoneOn
      (hi.congr he.symm) (his.congr hes.symm)
    have e : energy f h (fun r => max (g r) 0) = energy f h g := integral_congr_ae he
    have es : energy fstar hstar (fun r => max (g r) 0) = energy fstar hstar g :=
      integral_congr_ae hes
    rw [e, es] at hle heq
    exact ⟨hle, ⟨heq hr, translate_energy⟩⟩
  obtain ⟨R, hR, hgR⟩ := hsign
  have hfi : Integrable f := signed_integrable_left hf.1 hf.2.2.1 hh.2.2.1 hhn hgs hR hgR hi
  have hhi : Integrable h := signed_integrable_right hh.1 hf.2.2.1 hh.2.2.1 hfn hgs hR hgR hi
  obtain ⟨hfsi, hfmass⟩ := rearrangement_mass hf hfi
  obtain ⟨hhsi, hhmass⟩ := rearrangement_mass hh hhi
  obtain ⟨hfm, hfsm, hf0, hfs0, _, _⟩ := hf
  obtain ⟨hhm, hhsm, hh0, hhs0, _, _⟩ := hh
  obtain ⟨hp, hq⟩ := integrable_split hfm hhm hgm hf0 hh0 hfi hhi hi
  obtain ⟨hps, hqs⟩ := integrable_split hfsm hhsm hgm hfs0 hhs0 hfsi hhsi his
  have hpm : Measurable (positivePart ∘ g) := by
    unfold positivePart
    fun_prop
  have hqm : Measurable (negativePart ∘ g) := by
    unfold negativePart
    fun_prop
  have hpa : StrictAntiOn (positivePart ∘ g) (Ioi 0) :=
    fun _ ha _ hb hab => positive_strictMono (hgs ha hb hab)
  obtain ⟨hple, hpeq⟩ := hRiesz _ hpm (fun r => positive_nonneg (g r)) hpa.antitoneOn hp hps
  have hq0 : ∀ r, (negativePart ∘ g) r ≤ 0 := fun r => negative_nonpos (g r)
  obtain ⟨hclip, hlim⟩ := clip_convergence hfm hhm hqm hq0 hq
  obtain ⟨hclips, hlims⟩ := clip_convergence hfsm hhsm hqm hq0 hqs
  have hqle : energy f h (negativePart ∘ g) ≤ energy fstar hstar (negativePart ∘ g) := by
    apply le_of_tendsto_of_tendsto hlim hlims
    filter_upwards [] with j
    obtain ⟨hj, hje⟩ := energy_shift (hclip j) hfi hhi (j : ℝ)
    obtain ⟨hjs, hjes⟩ := energy_shift (hclips j) hfsi hhsi (j : ℝ)
    have hjm : Measurable (fun r => clip (negativePart ∘ g) j r + (j : ℝ)) := by
      unfold clip
      fun_prop
    have hj0 (r : ℝ) : 0 ≤ clip (negativePart ∘ g) j r + (j : ℝ) := by
      have := le_max_right ((negativePart ∘ g) r) (-(j : ℝ))
      unfold clip
      linarith
    have hja : AntitoneOn (fun r => clip (negativePart ∘ g) j r + (j : ℝ)) (Ioi 0) := by
      intro x hx y hy hxy
      exact add_le_add (max_le_max (negative_mono (hgs.antitoneOn hx hy hxy)) le_rfl) le_rfl
    have hhj := (hRiesz _ hjm hj0 hja hj hjs).1
    rw [hje, hjes, hfmass, hhmass] at hhj
    linarith
  have he := energy_split hp hq
  have hes := energy_split hps hqs
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hEq
    exact hpeq hpa (by linarith)
  · exact translate_energy
