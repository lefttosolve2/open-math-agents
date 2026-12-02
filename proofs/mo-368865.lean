import OMAStatements.S_mo_368865

-- Problem: mo-368865 (statement written in this run, statements/mo-368865.lean)
-- Credit: @julianibarz

open MeasureTheory Set Filter OMA.S_mo_368865
open scoped Topology

namespace OMA.Mo368865

private noncomputable def box (a b : ℝ) : ℝ → ℝ :=
  (Icc a b).indicator (fun _ => 1)

private lemma box_mul (a b : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    box a b x * F x = (Icc a b).indicator F x := by
  classical
  by_cases hx : x ∈ Icc a b <;> simp [box, hx]

private lemma box_mix (a b e f c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Admissible (fun x => c * box a b x + d * box e f x) := by
  have hm (p q : ℝ) : Measurable (box p q) :=
    measurable_const.indicator measurableSet_Icc
  have hi (p q : ℝ) : Integrable (box p q) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hn (p q x : ℝ) : 0 ≤ box p q x := by
    classical
    by_cases hx : x ∈ Icc p q <;> simp [box, hx]
  have hb (p q x : ℝ) : box p q x ≤ 1 := by
    classical
    by_cases hx : x ∈ Icc p q <;> simp [box, hx]
  refine ⟨⟨(measurable_const.mul (hm a b)).add (measurable_const.mul (hm e f)),
      ((hi a b).const_mul c).add ((hi e f).const_mul d),
      fun x => add_nonneg (mul_nonneg hc (hn a b x)) (mul_nonneg hd (hn e f x)),
      ⟨c + d, fun x => ?_⟩⟩, ?_⟩
  · simpa using add_le_add (mul_le_mul_of_nonneg_left (hb a b x) hc)
      (mul_le_mul_of_nonneg_left (hb e f x) hd)
  · apply HasCompactSupport.intro (isCompact_Icc.union isCompact_Icc :
        IsCompact (Icc a b ∪ Icc e f))
    intro x hx
    have hx₁ : x ∉ Icc a b := fun h => hx (Or.inl h)
    have hx₂ : x ∉ Icc e f := fun h => hx (Or.inr h)
    simp [box, hx₁, hx₂]

private lemma box_admissible (a b : ℝ) : Admissible (box a b) := by
  simpa using box_mix a b a b 1 0 zero_le_one le_rfl

private lemma box_continuous {P : Type*} [MetricSpace P] [ProperSpace P] {a b : ℝ}
    {F : P × ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun p => ∫ t in Icc a b, F (p, t)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : IsCompact (Metric.closedBall p 1 ×ˢ Icc a b) :=
    (isCompact_closedBall p 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hF.continuousOn
  apply continuousAt_of_dominated (bound := fun _ => M)
  · exact Eventually.of_forall fun q =>
      (hF.comp₂ continuous_const continuous_id).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds p (by norm_num : (0 : ℝ) < 1)] with q hq
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with t ht
    exact hM (q, t) ⟨hq, ht⟩
  · exact continuous_const.integrableOn_Icc
  · exact Eventually.of_forall fun t =>
      (hF.comp₂ continuous_id continuous_const).continuousAt

private lemma box_pos {a b : ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hF : Continuous F) (h : ∀ x ∈ Icc a b, 0 < F x) :
    0 < ∫ x in Icc a b, F x := by
  have hae : 0 ≤ᵐ[volume.restrict (Icc a b)] F := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with x hx
    exact (h x hx).le
  have hsupport : Icc a b ⊆ Function.support F := fun x hx => (h x hx).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae hF.integrableOn_Icc,
    inter_eq_right.mpr hsupport, Real.volume_Icc, ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

private lemma box_const (a b c : ℝ) (hab : a ≤ b) :
    (∫ _ in Icc a b, c) = (b - a) * c := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rfl

private lemma kernel_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2) := by
  unfold K
  exact (continuous_fst.fst.div_const _).mul
    (Real.continuous_sinc.comp (continuous_fst.fst.mul (continuous_snd.sub continuous_fst.snd)))

private noncomputable def inner (a b x y : ℝ) : ℝ :=
  ∫ z in Icc a b, K x y z

private lemma inner_cont (a b : ℝ) :
    Continuous (fun p : ℝ × ℝ => inner a b p.1 p.2) :=
  box_continuous kernel_cont

private noncomputable def middle (a b x : ℝ) : ℝ :=
  ∫ y in Icc 0 (1 / 8), inner a b x y

private lemma middle_cont (a b : ℝ) : Continuous (middle a b) :=
  box_continuous (inner_cont a b)

private noncomputable def triple (a b : ℝ) : ℝ :=
  ∫ x in Icc Real.pi (9 * Real.pi / 8), middle a b x


private lemma kernel_positive {x y z : ℝ}
    (hx : x ∈ Icc Real.pi (9 * Real.pi / 8))
    (hy : y ∈ Icc (0 : ℝ) (1 / 8)) (hz : z ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    0 < K x y z := by
  have hπ := Real.pi_pos
  have hx0 : 0 < x := hπ.trans_le hx.1
  have hzy : 0 < z - y := by linarith [hy.2, hz.1]
  have ht : 0 < x * (z - y) := mul_pos hx0 hzy
  have htp : x * (z - y) < Real.pi := calc
    x * (z - y) ≤ (9 * Real.pi / 8) * (1 / 2) :=
      mul_le_mul hx.2 (by linarith [hy.1, hz.2]) hzy.le (by positivity)
    _ < Real.pi := by linarith
  rw [K, Real.sinc_of_ne_zero ht.ne']
  exact mul_pos (div_pos hx0 hπ) (div_pos (Real.sin_pos_of_pos_of_lt_pi ht htp) ht)

private lemma kernel_negative {x y z : ℝ}
    (hx : x ∈ Icc Real.pi (9 * Real.pi / 8))
    (hy : y ∈ Icc (0 : ℝ) (1 / 8)) (hz : z ∈ Icc (3 / 2 : ℝ) (13 / 8)) :
    K x y z < 0 := by
  have hπ := Real.pi_pos
  have hx0 : 0 < x := hπ.trans_le hx.1
  have hzy : (11 / 8 : ℝ) ≤ z - y := by linarith [hy.2, hz.1]
  have htlo : Real.pi < x * (z - y) := calc
    Real.pi < Real.pi * (11 / 8) := by linarith
    _ ≤ x * (z - y) := mul_le_mul hx.1 hzy (by norm_num) hx0.le
  have hthi : x * (z - y) < 2 * Real.pi := calc
    x * (z - y) ≤ (9 * Real.pi / 8) * (13 / 8) :=
      mul_le_mul hx.2 (by linarith [hy.1, hz.2])
        (by linarith only [hzy]) (by positivity)
    _ < 2 * Real.pi := by linarith
  have ht : 0 < x * (z - y) := hπ.trans htlo
  have hsin : Real.sin (x * (z - y)) < 0 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := x * (z - y) - Real.pi)
      (by linarith only [htlo]) (by linarith only [hthi])
    have hn : 0 < -Real.sin (x * (z - y) - Real.pi + Real.pi) := by
      rwa [Real.sin_add_pi, neg_neg]
    rwa [sub_add_cancel, neg_pos] at hn
  rw [K, Real.sinc_of_ne_zero ht.ne']
  exact mul_neg_of_pos_of_neg (div_pos hx0 hπ) (div_neg_of_neg_of_pos hsin ht)

private lemma triple_signed (a b σ : ℝ) (hab : a < b)
    (hk : ∀ x ∈ Icc Real.pi (9 * Real.pi / 8), ∀ y ∈ Icc (0 : ℝ) (1 / 8),
      ∀ z ∈ Icc a b, 0 < σ * K x y z) :
    0 < σ * triple a b := by
  rw [triple, ← integral_const_mul]
  apply box_pos (by linarith [Real.pi_pos]) (continuous_const.mul (middle_cont a b))
  intro x hx
  change 0 < σ * middle a b x
  rw [middle, ← integral_const_mul]
  apply box_pos (by norm_num)
    (continuous_const.mul ((inner_cont a b).comp₂ continuous_const continuous_id))
  intro y hy
  change 0 < σ * inner a b x y
  rw [inner, ← integral_const_mul]
  exact box_pos hab
    (continuous_const.mul (kernel_cont.comp₂
      (show Continuous (fun _ : ℝ => (x, y)) from continuous_const) continuous_id))
    (hk x hx y hy)

private lemma triple_positive : 0 < triple (1 / 4) (1 / 2) := by
  simpa using triple_signed (1 / 4) (1 / 2) 1 (by norm_num)
    (fun x hx y hy z hz => by simpa using kernel_positive hx hy hz)

private lemma triple_negative : triple (3 / 2) (13 / 8) < 0 := by
  simpa [neg_pos] using triple_signed (3 / 2) (13 / 8) (-1) (by norm_num)
    (fun x hx y hy z hz => by simpa [neg_pos] using kernel_negative hx hy hz)

private lemma box_integral (a b : ℝ) (F : ℝ → ℝ) (μ : Measure ℝ) :
    (∫ x, box a b x * F x ∂μ) = ∫ x in Icc a b, F x ∂μ := by
  simp_rw [box_mul]
  exact integral_indicator measurableSet_Icc

private lemma outer_integral (F : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), box Real.pi (9 * Real.pi / 8) x * F x) =
      ∫ x in Icc Real.pi (9 * Real.pi / 8), F x := by
  rw [box_integral, Measure.restrict_restrict_of_subset]
  exact fun _ hx => Real.pi_pos.trans_le hx.1

private lemma box_linearity (a b c d : ℝ) {F G : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    (∫ x in Icc a b, c * F x + d * G x) =
      c * (∫ x in Icc a b, F x) + d * (∫ x in Icc a b, G x) := by
  have hFi : IntegrableOn F (Icc a b) := hF.integrableOn_Icc
  have hGi : IntegrableOn G (Icc a b) := hG.integrableOn_Icc
  rw [integral_add (hFi.const_mul c) (hGi.const_mul d), integral_const_mul,
    integral_const_mul]

private noncomputable def weight (a b c d : ℝ) (z : ℝ) : ℝ :=
  c * box 0 (1 / 8) z + d * box a b z

private lemma inner_linearity (a b c d x y : ℝ) :
    (∫ z, weight a b c d z * K x y z) =
      c * inner 0 (1 / 8) x y + d * inner a b x y := by
  have hi (p q r : ℝ) : Integrable (fun z => r * (Icc p q).indicator (K x y) z) := by
    have hc : Continuous (K x y) :=
      kernel_cont.comp₂ (show Continuous (fun _ : ℝ => (x, y)) from continuous_const)
        continuous_id
    exact ((integrable_indicator_iff measurableSet_Icc).mpr hc.integrableOn_Icc).const_mul r
  simp_rw [weight, add_mul, mul_assoc, box_mul]
  rw [integral_add (hi 0 (1 / 8) c) (hi a b d), integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc]
  rfl

private lemma aone_weight (a b c d : ℝ) :
    Aone (box Real.pi (9 * Real.pi / 8)) (box 0 (1 / 8)) (weight a b c d) =
      c * triple 0 (1 / 8) + d * triple a b := by
  unfold Aone
  rw [outer_integral]
  simp_rw [inner_linearity, box_integral]
  have hm (x : ℝ) :
      (∫ y in Icc (0 : ℝ) (1 / 8), c * inner 0 (1 / 8) x y + d * inner a b x y) =
        c * middle 0 (1 / 8) x + d * middle a b x :=
    box_linearity 0 (1 / 8) c d
      ((inner_cont _ _).comp₂ continuous_const continuous_id)
      ((inner_cont _ _).comp₂ continuous_const continuous_id)
  simp_rw [hm]
  exact box_linearity _ _ c d (middle_cont _ _) (middle_cont _ _)

private lemma azero_weight (a b c d : ℝ) (ha : 1 / 8 < a) :
    Azero (box Real.pi (9 * Real.pi / 8)) (box 0 (1 / 8)) (weight a b c d) =
      c * ((9 * Real.pi / 8 - Real.pi) * (1 / 8)) := by
  have hp (y : ℝ) :
      box 0 (1 / 8) y * weight a b c d y = box 0 (1 / 8) y * c := by
    classical
    by_cases hy : y ∈ Icc (0 : ℝ) (1 / 8)
    · have hz : y ∉ Icc a b := fun hyz => (not_le_of_gt (hy.2.trans_lt ha)) hyz.1
      simp only [weight, box, indicator_of_mem hy, indicator_of_notMem hz,
        mul_one, mul_zero, add_zero, one_mul]
    · simp only [weight, box, indicator_of_notMem hy, zero_mul]
  unfold Azero
  simp_rw [hp]
  rw [outer_integral, box_integral, box_const 0 (1 / 8) c (by norm_num),
    box_const Real.pi (9 * Real.pi / 8) _ (by linarith [Real.pi_pos])]
  ring

end OMA.Mo368865

open OMA.Mo368865

theorem OMA.solution : type_of% @OMA.S_mo_368865.main := by
  intro s hs v
  let m : ℝ := (9 * Real.pi / 8 - Real.pi) * (1 / 8)
  have hm : 0 < m := mul_pos (by linarith [Real.pi_pos]) (by norm_num)
  let c : ℝ := s / m
  have hc : 0 ≤ c := div_nonneg hs.le hm.le
  have hchoice : ∃ a b : ℝ, 1 / 8 < a ∧ triple a b ≠ 0 ∧
      0 ≤ (v - c * triple 0 (1 / 8)) / triple a b := by
    by_cases hv : c * triple 0 (1 / 8) ≤ v
    · exact ⟨1 / 4, 1 / 2, by norm_num, triple_positive.ne',
        div_nonneg (sub_nonneg.mpr hv) triple_positive.le⟩
    · exact ⟨3 / 2, 13 / 8, by norm_num, triple_negative.ne,
        div_nonneg_of_nonpos (sub_nonpos.mpr (le_of_not_ge hv))
          triple_negative.le⟩
  obtain ⟨a, b, ha, ht, hd⟩ := hchoice
  let d : ℝ := (v - c * triple 0 (1 / 8)) / triple a b
  refine ⟨box Real.pi (9 * Real.pi / 8), box 0 (1 / 8), weight a b c d,
    (box_admissible _ _).1, box_admissible _ _,
    box_mix 0 (1 / 8) a b c d hc hd, ?_, ?_⟩
  · rw [azero_weight a b c d ha]
    exact div_mul_cancel₀ s hm.ne'
  · rw [aone_weight a b c d]
    dsimp [d]
    rw [div_mul_cancel₀ _ ht]
    ring
