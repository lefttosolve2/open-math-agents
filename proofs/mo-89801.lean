import OMAStatements.S_mo_89801

-- A quantitative L1-translation bound for the full kinetic-mollifier limit.
-- The conservation-law assumptions are unnecessary for this approximation result.

namespace D7Kinetic89801
open OMA.S_mo_89801
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal

private instance spaceTimeHaar (d : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (OMA.S_mo_89801.SpaceTime d)) :=
  Measure.prod.instIsAddHaarMeasure _ _

lemma chi_pos {v : ℝ} (hv : 0 ≤ v) :
    (fun ξ => OMA.S_mo_89801.chi ξ v) = (Set.Icc 0 v).indicator (fun _ => (1 : ℝ)) := by
  classical
  funext ξ
  by_cases h : 0 ≤ ξ ∧ ξ ≤ v
  · simp [OMA.S_mo_89801.chi, h, Set.mem_Icc]
  · have h' : ¬ (v ≤ ξ ∧ ξ ≤ 0) := by
      intro hh
      have he : ξ = 0 := by linarith
      apply h
      constructor <;> linarith
    simp [OMA.S_mo_89801.chi, h, h', Set.mem_Icc]

lemma chi_neg {v : ℝ} (hv : v < 0) :
    (fun ξ => OMA.S_mo_89801.chi ξ v) = -(Set.Icc v 0).indicator (fun _ => (1 : ℝ)) := by
  classical
  funext ξ
  have h : ¬ (0 ≤ ξ ∧ ξ ≤ v) := by rintro ⟨h1,h2⟩; linarith
  simp only [OMA.S_mo_89801.chi, if_neg h, Set.indicator, Set.mem_Icc, Pi.neg_apply]
  split_ifs <;> norm_num

lemma integrable_chi (v : ℝ) : Integrable (fun ξ => OMA.S_mo_89801.chi ξ v) := by
  have hi (a b : ℝ) : Integrable ((Set.Icc a b).indicator (fun _ => (1 : ℝ))) := by
    exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  by_cases hv : 0 ≤ v
  · rw [chi_pos hv]
    exact hi 0 v
  · rw [chi_neg (by linarith)]
    exact (hi v 0).neg

lemma chi_pos_apply {v : ℝ} (hv : 0 ≤ v) (ξ : ℝ) :
    OMA.S_mo_89801.chi ξ v = (Set.Icc 0 v).indicator (1 : ℝ → ℝ) ξ := by
  exact congrFun (chi_pos hv) ξ

lemma chi_neg_apply {v : ℝ} (hv : v < 0) (ξ : ℝ) :
    OMA.S_mo_89801.chi ξ v = -(Set.Icc v 0).indicator (1 : ℝ → ℝ) ξ := by
  exact congrFun (chi_neg hv) ξ

lemma integral_chi (v : ℝ) : (∫ ξ, OMA.S_mo_89801.chi ξ v) = v := by
  by_cases hv : 0 ≤ v
  · simp_rw [chi_pos_apply hv]
    rw [integral_indicator_one measurableSet_Icc]
    simp [Measure.real, Real.volume_Icc, hv]
  · simp_rw [chi_neg_apply (by linarith : v < 0)]
    rw [integral_neg, integral_indicator_one measurableSet_Icc]
    have hn : 0 ≤ -v := by linarith
    simp [Measure.real, Real.volume_Icc, hn]

lemma chi_monotone (ξ : ℝ) : Monotone (OMA.S_mo_89801.chi ξ) := by
  intro v w hvw
  unfold OMA.S_mo_89801.chi
  split_ifs <;> simp_all <;> linarith

lemma chi_abs_le (ξ v : ℝ) : |OMA.S_mo_89801.chi ξ v| ≤ 1 := by
  unfold OMA.S_mo_89801.chi
  split_ifs <;> norm_num

lemma chi_sq (ξ v : ℝ) : (OMA.S_mo_89801.chi ξ v)^2 = |OMA.S_mo_89801.chi ξ v| := by
  unfold OMA.S_mo_89801.chi
  split_ifs <;> norm_num

lemma integral_chi_abs (v : ℝ) : (∫ ξ, |OMA.S_mo_89801.chi ξ v|) = |v| := by
  by_cases hv : 0 ≤ v
  · have he (ξ : ℝ) : 0 ≤ OMA.S_mo_89801.chi ξ v := by
      rw [chi_pos_apply hv]
      by_cases hh : ξ ∈ Set.Icc 0 v <;> simp [hh]
    simp_rw [abs_of_nonneg (he _)]
    rw [integral_chi, abs_of_nonneg hv]
  · have he (ξ : ℝ) : OMA.S_mo_89801.chi ξ v ≤ 0 := by
      rw [chi_neg_apply (by linarith : v < 0)]
      by_cases hh : ξ ∈ Set.Icc v 0 <;> simp [hh]
    simp_rw [abs_of_nonpos (he _)]
    rw [integral_neg, integral_chi, abs_of_neg (by linarith : v < 0)]

lemma integral_chi_sq (v : ℝ) : (∫ ξ, (OMA.S_mo_89801.chi ξ v)^2) = |v| := by
  simpa only [chi_sq] using integral_chi_abs v

lemma integral_chi_diff (v w : ℝ) :
    (∫ ξ, |OMA.S_mo_89801.chi ξ v - OMA.S_mo_89801.chi ξ w|) = |v-w| := by
  wlog hvw : v ≤ w generalizing v w
  · rw [show (fun ξ => |OMA.S_mo_89801.chi ξ v-OMA.S_mo_89801.chi ξ w|) = (fun ξ => |OMA.S_mo_89801.chi ξ w-OMA.S_mo_89801.chi ξ v|) by
      funext ξ; exact abs_sub_comm _ _]
    rw [this w v (by linarith), abs_sub_comm]
  have he : (fun ξ => |OMA.S_mo_89801.chi ξ v-OMA.S_mo_89801.chi ξ w|) = fun ξ => OMA.S_mo_89801.chi ξ w-OMA.S_mo_89801.chi ξ v := by
    funext ξ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (chi_monotone ξ hvw))]
  rw [he, integral_sub (integrable_chi w) (integrable_chi v), integral_chi, integral_chi]
  rw [abs_of_nonpos (sub_nonpos.mpr hvw)]
  ring

lemma measurable_chi : Measurable (fun p : ℝ × ℝ => OMA.S_mo_89801.chi p.1 p.2) := by
  unfold OMA.S_mo_89801.chi
  apply Measurable.ite
  · exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  · exact measurable_const
  · apply Measurable.ite
    · exact (measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    · exact measurable_const
    · exact measurable_const

noncomputable def transErr {d : ℕ} (u : OMA.S_mo_89801.SpaceTime d → ℝ) (w : OMA.S_mo_89801.SpaceTime d) : ℝ :=
  ∫ z, |u (z-w)-u z|

noncomputable def transLp {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hu : Integrable u volume)
    (w : OMA.S_mo_89801.SpaceTime d) : Lp (α := OMA.S_mo_89801.SpaceTime d) ℝ 1 :=
  Lp.compMeasurePreserving (fun z => z-w) (measurePreserving_sub_right volume w)
    (memLp_one_iff_integrable.mpr hu).toLp

lemma transErr_norm {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hu : Integrable u volume)
    (w : OMA.S_mo_89801.SpaceTime d) :
    transErr u w = ‖transLp hu w - ((memLp_one_iff_integrable.mpr hu).toLp : Lp (α := OMA.S_mo_89801.SpaceTime d) ℝ 1 volume)‖ := by
  let h1 : MemLp u 1 volume := memLp_one_iff_integrable.mpr hu
  let f : Lp (α := OMA.S_mo_89801.SpaceTime d) ℝ 1 := h1.toLp
  unfold transErr
  change (∫ z, |u (z-w)-u z|) = ‖Lp.compMeasurePreserving (fun z => z-w)
    (measurePreserving_sub_right volume w) f-f‖
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  have ht := (measurePreserving_sub_right volume w).quasiMeasurePreserving.ae_eq h1.coeFn_toLp
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (fun z => z-w)
    (measurePreserving_sub_right volume w) f) f,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume w), ht,
    h1.coeFn_toLp] with z hsub hact htr hf
  dsimp only [Function.comp_apply] at hact htr
  change |u (z-w)-u z| = ‖_‖
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hact, htr, hf]
  rfl

lemma transLp_continuous {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hu : Integrable u volume) :
    Continuous (transLp hu) := by
  let g : C(OMA.S_mo_89801.SpaceTime d, C(OMA.S_mo_89801.SpaceTime d, OMA.S_mo_89801.SpaceTime d)) :=
    (⟨fun p : OMA.S_mo_89801.SpaceTime d × OMA.S_mo_89801.SpaceTime d => p.2-p.1,
      continuous_snd.sub continuous_fst⟩ : C(OMA.S_mo_89801.SpaceTime d × OMA.S_mo_89801.SpaceTime d, OMA.S_mo_89801.SpaceTime d)).curry
  have hp (w : OMA.S_mo_89801.SpaceTime d) : MeasurePreserving (g w) volume volume :=
    measurePreserving_sub_right volume w
  exact continuous_const.compMeasurePreservingLp g.continuous hp (by norm_num)

lemma transErr_continuous {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hu : Integrable u volume) :
    Continuous (transErr u) := by
  change Continuous (fun w : OMA.S_mo_89801.SpaceTime d => transErr u w)
  simp_rw [transErr_norm hu]
  exact ((transLp_continuous hu).sub continuous_const).norm

lemma transErr_tendsto {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hu : Integrable u volume) :
    Tendsto (transErr u) (𝓝 0) (𝓝 0) := by
  simpa [transErr] using (transErr_continuous hu).tendsto 0

lemma transErr_bound {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hu : Integrable u volume) (w : OMA.S_mo_89801.SpaceTime d) :
    transErr u w ≤ 2*‖(memLp_one_iff_integrable.mpr hu).toLp‖ := by
  rw [transErr_norm hu]
  calc
    _ ≤ ‖transLp hu w‖ + ‖(memLp_one_iff_integrable.mpr hu).toLp‖ := norm_sub_le _ _
    _ = _ := by rw [transLp, Lp.norm_compMeasurePreserving]; ring



lemma integrable_trans {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hu : Integrable u volume) (w : OMA.S_mo_89801.SpaceTime d) :
    Integrable (fun z => u (z-w)) :=
  memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hu).comp_measurePreserving (measurePreserving_sub_right volume w))

lemma phase_meas {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hm : Measurable u) :
    Measurable (fun p : OMA.S_mo_89801.SpaceTime d × ℝ => OMA.S_mo_89801.chi p.2 (u p.1)) :=
  measurable_chi.comp (measurable_snd.prodMk (hm.comp measurable_fst))

lemma phase_integrable {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hm : Measurable u) (hu : Integrable u volume) :
    Integrable (fun p : OMA.S_mo_89801.SpaceTime d × ℝ => OMA.S_mo_89801.chi p.2 (u p.1)) := by
  apply (integrable_prod_iff (phase_meas hm).aestronglyMeasurable).2
  refine ⟨Eventually.of_forall fun z => integrable_chi (u z), ?_⟩
  simpa only [Real.norm_eq_abs, integral_chi_abs] using hu.norm

lemma phase_diff_integrable {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hm : Measurable u)
    (hu : Integrable u volume) (w : OMA.S_mo_89801.SpaceTime d) :
    Integrable (fun p : OMA.S_mo_89801.SpaceTime d × ℝ => OMA.S_mo_89801.chi p.2 (u (p.1-w))-OMA.S_mo_89801.chi p.2 (u p.1)) := by
  exact (phase_integrable (hm.comp (measurable_id.sub measurable_const)) (integrable_trans hu w)).sub
    (phase_integrable hm hu)

lemma phase_diff_norm {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hm : Measurable u)
    (hu : Integrable u volume) (w : OMA.S_mo_89801.SpaceTime d) :
    (∫ p : OMA.S_mo_89801.SpaceTime d × ℝ, ‖OMA.S_mo_89801.chi p.2 (u (p.1-w))-OMA.S_mo_89801.chi p.2 (u p.1)‖) = transErr u w := by
  change (∫ p : OMA.S_mo_89801.SpaceTime d × ℝ, ‖OMA.S_mo_89801.chi p.2 (u (p.1-w))-OMA.S_mo_89801.chi p.2 (u p.1)‖
    ∂((volume : Measure (OMA.S_mo_89801.SpaceTime d)).prod volume)) = transErr u w
  rw [integral_prod _ (phase_diff_integrable hm hu w).norm]
  simp only [Real.norm_eq_abs, integral_chi_diff]
  rfl

noncomputable def diffKernel {d : ℕ} (ρ u : OMA.S_mo_89801.SpaceTime d → ℝ)
    (q : OMA.S_mo_89801.SpaceTime d × (OMA.S_mo_89801.SpaceTime d × ℝ)) : ℝ :=
  ρ q.1 * (OMA.S_mo_89801.chi q.2.2 (u (q.2.1-q.1))-OMA.S_mo_89801.chi q.2.2 (u q.2.1))

lemma diffKernel_meas {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρ : Measurable ρ) (hu : Measurable u) : Measurable (diffKernel ρ u) := by
  have hA : Measurable (fun q : OMA.S_mo_89801.SpaceTime d × (OMA.S_mo_89801.SpaceTime d × ℝ) =>
      OMA.S_mo_89801.chi q.2.2 (u (q.2.1-q.1))) :=
    measurable_chi.comp ((measurable_snd.comp measurable_snd).prodMk
      (hu.comp ((measurable_fst.comp measurable_snd).sub measurable_fst)))
  have hB : Measurable (fun q : OMA.S_mo_89801.SpaceTime d × (OMA.S_mo_89801.SpaceTime d × ℝ) => OMA.S_mo_89801.chi q.2.2 (u q.2.1)) :=
    (phase_meas hu).comp measurable_snd
  exact (hρ.comp measurable_fst).mul (hA.sub hB)

lemma diffKernel_norm {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hm : Measurable u) (hu : Integrable u volume) (w : OMA.S_mo_89801.SpaceTime d) :
    (∫ p : OMA.S_mo_89801.SpaceTime d × ℝ, ‖diffKernel ρ u (w,p)‖) = |ρ w| *transErr u w := by
  simp only [diffKernel, norm_mul]
  rw [integral_const_mul, phase_diff_norm hm hu]
  rfl

lemma kernelErr_integrable {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hu : Integrable u volume) :
    Integrable (fun w => |ρ w| *transErr u w) := by
  let C := 2*‖(memLp_one_iff_integrable.mpr hu).toLp‖
  apply (hρ.norm.const_mul C).mono'
    ((hρm.abs.mul (transErr_continuous hu).measurable).aestronglyMeasurable)
  filter_upwards with w
  have he : 0 ≤ transErr u w := integral_nonneg fun z => abs_nonneg _
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg he, Real.norm_eq_abs]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (transErr_bound hu w) (abs_nonneg (ρ w))

lemma diffKernel_integrable {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hm : Measurable u) (hu : Integrable u volume) :
    Integrable (diffKernel ρ u) := by
  apply (integrable_prod_iff (diffKernel_meas hρm hm).aestronglyMeasurable).2
  refine ⟨Eventually.of_forall fun w => (phase_diff_integrable hm hu w).const_mul (ρ w), ?_⟩
  simpa only [diffKernel_norm hm hu] using kernelErr_integrable hρm hρ hu

lemma kernel_chi_integrable {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hm : Measurable u)
    (z : OMA.S_mo_89801.SpaceTime d) (ξ : ℝ) : Integrable (fun w => ρ w * OMA.S_mo_89801.chi ξ (u (z-w))) := by
  have hh : Measurable (fun w => OMA.S_mo_89801.chi ξ (u (z-w))) :=
    measurable_chi.comp (measurable_const.prodMk (hm.comp (measurable_const.sub measurable_id)))
  apply hρ.norm.mono' ((hρm.mul hh).aestronglyMeasurable)
  filter_upwards with w
  simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, mul_one] using
    mul_le_mul_of_nonneg_left (chi_abs_le ξ (u (z-w))) (abs_nonneg (ρ w))

lemma smooth_abs_le {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hm : Measurable u)
    (hn : ∀ w, 0 ≤ ρ w) (h1 : (∫ w, ρ w) = 1) (z : OMA.S_mo_89801.SpaceTime d) (ξ : ℝ) :
    |OMA.S_mo_89801.smoothChi ρ u z ξ| ≤ 1 := by
  calc
    _ ≤ ∫ w, ‖ρ w * OMA.S_mo_89801.chi ξ (u (z-w))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, ρ w := by
      apply integral_mono (kernel_chi_integrable hρm hρ hm z ξ).norm hρ
      intro w
      dsimp only
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hn w)]
      have hnw := hn w
      nlinarith [chi_abs_le ξ (u (z-w))]
    _ = 1 := h1

lemma diffKernel_integral {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hm : Measurable u)
    (h1 : (∫ w, ρ w) = 1) (p : OMA.S_mo_89801.SpaceTime d × ℝ) :
    (∫ w, diffKernel ρ u (w,p)) = OMA.S_mo_89801.smoothChi ρ u p.1 p.2 - OMA.S_mo_89801.chi p.2 (u p.1) := by
  simp only [diffKernel, mul_sub]
  rw [integral_sub (kernel_chi_integrable hρm hρ hm _ _) (hρ.mul_const _),
    integral_mul_const, h1, one_mul]
  rfl

lemma phase_error_integrable {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hm : Measurable u) (hu : Integrable u volume)
    (h1 : (∫ w, ρ w) = 1) :
    Integrable (fun p : OMA.S_mo_89801.SpaceTime d × ℝ => OMA.S_mo_89801.smoothChi ρ u p.1 p.2 - OMA.S_mo_89801.chi p.2 (u p.1)) := by
  have hi := (diffKernel_integrable hρm hρ hm hu).integral_prod_right
  simpa only [diffKernel_integral hρm hρ hm h1] using hi

lemma phase_error_bound {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hm : Measurable u) (hu : Integrable u volume)
    (hn : ∀ w, 0 ≤ ρ w) (h1 : (∫ w, ρ w) = 1) :
    (∫ p : OMA.S_mo_89801.SpaceTime d × ℝ, |OMA.S_mo_89801.smoothChi ρ u p.1 p.2 - OMA.S_mo_89801.chi p.2 (u p.1)|) ≤
      ∫ w, ρ w * transErr u w := by
  have hi := diffKernel_integrable hρm hρ hm hu
  calc
    _ = ∫ p : OMA.S_mo_89801.SpaceTime d × ℝ, ‖∫ w, diffKernel ρ u (w,p)‖ := by
      simp only [diffKernel_integral hρm hρ hm h1, Real.norm_eq_abs]
    _ ≤ ∫ p : OMA.S_mo_89801.SpaceTime d × ℝ, ∫ w, ‖diffKernel ρ u (w,p)‖ := by
      exact integral_mono hi.integral_prod_right.norm hi.norm.integral_prod_right
        (fun p => norm_integral_le_integral_norm _)
    _ = ∫ w, ∫ p : OMA.S_mo_89801.SpaceTime d × ℝ, ‖diffKernel ρ u (w,p)‖ :=
      (integral_integral_swap hi.norm).symm
    _ = _ := by simp only [diffKernel_norm hm hu, abs_of_nonneg (hn _)]

lemma square_difference_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a^2-b^2| ≤ 2*|a-b| := by
  have hs : |a+b| ≤ 2 := (abs_add_le a b).trans (by linarith)
  calc
    |a^2-b^2| = |a-b| *|a+b| := by rw [show a^2-b^2=(a-b)*(a+b) by ring, abs_mul]
    _ ≤ |a-b| *2 := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = _ := by ring

lemma square_phase_integrable {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hm : Measurable u) (hu : Integrable u volume) :
    Integrable (fun p : OMA.S_mo_89801.SpaceTime d × ℝ => (OMA.S_mo_89801.chi p.2 (u p.1))^2) := by
  simpa only [Real.norm_eq_abs, chi_sq] using (phase_integrable hm hu).norm

lemma square_error_integrable {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hm : Measurable u) (hu : Integrable u volume)
    (hn : ∀ w, 0 ≤ ρ w) (h1 : (∫ w, ρ w) = 1) :
    Integrable (fun p : OMA.S_mo_89801.SpaceTime d × ℝ =>
      (OMA.S_mo_89801.smoothChi ρ u p.1 p.2)^2 - (OMA.S_mo_89801.chi p.2 (u p.1))^2) := by
  have he := phase_error_integrable hρm hρ hm hu h1
  have hc := phase_integrable hm hu
  have hs : AEStronglyMeasurable (fun p : OMA.S_mo_89801.SpaceTime d × ℝ => OMA.S_mo_89801.smoothChi ρ u p.1 p.2) volume := by
    convert! he.aestronglyMeasurable.add hc.aestronglyMeasurable using 1
    ext p
    simp only [Pi.add_apply]
    ring
  apply (he.norm.const_mul 2).mono' (hs.pow 2 |>.sub (hc.aestronglyMeasurable.pow 2))
  filter_upwards with p
  exact square_difference_le (smooth_abs_le hρm hρ hm hn h1 _ _) (chi_abs_le _ _)

lemma smooth_square_integrable {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hm : Measurable u) (hu : Integrable u volume)
    (hn : ∀ w, 0 ≤ ρ w) (h1 : (∫ w, ρ w) = 1) :
    Integrable (fun p : OMA.S_mo_89801.SpaceTime d × ℝ => (OMA.S_mo_89801.smoothChi ρ u p.1 p.2)^2) := by
  convert! (square_error_integrable hρm hρ hm hu hn h1).add (square_phase_integrable hm hu) using 1
  ext p
  simp only [Pi.add_apply]
  ring

noncomputable def energyDiff {d : ℕ} (ρ u : OMA.S_mo_89801.SpaceTime d → ℝ) (z : OMA.S_mo_89801.SpaceTime d) : ℝ :=
  (∫ ξ, (OMA.S_mo_89801.smoothChi ρ u z ξ)^2) - |u z|

lemma energyDiff_integrable {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hm : Measurable u) (hu : Integrable u volume)
    (hn : ∀ w, 0 ≤ ρ w) (h1 : (∫ w, ρ w) = 1) : Integrable (energyDiff ρ u) := by
  convert! (smooth_square_integrable hρm hρ hm hu hn h1).integral_prod_left.sub hu.norm using 1

lemma energyDiff_bound {d : ℕ} {ρ u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρm : Measurable ρ) (hρ : Integrable ρ volume) (hm : Measurable u) (hu : Integrable u volume)
    (hn : ∀ w, 0 ≤ ρ w) (h1 : (∫ w, ρ w) = 1) :
    (∫ z, |energyDiff ρ u z|) ≤ 2*(∫ w, ρ w * transErr u w) := by
  have hs := square_error_integrable hρm hρ hm hu hn h1
  have ht := smooth_square_integrable hρm hρ hm hu hn h1
  have hd := phase_error_integrable hρm hρ hm hu h1
  have he : ∀ᵐ z ∂volume, energyDiff ρ u z =
      ∫ ξ, (OMA.S_mo_89801.smoothChi ρ u z ξ)^2 - (OMA.S_mo_89801.chi ξ (u z))^2 := by
    filter_upwards [ht.prod_right_ae] with z hz
    have hc : Integrable (fun ξ => (OMA.S_mo_89801.chi ξ (u z))^2) := by
      simpa only [Real.norm_eq_abs, chi_sq] using (integrable_chi (u z)).norm
    rw [integral_sub hz hc, integral_chi_sq]
    rfl
  calc
    _ = ∫ z, ‖∫ ξ, (OMA.S_mo_89801.smoothChi ρ u z ξ)^2 - (OMA.S_mo_89801.chi ξ (u z))^2‖ := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [hz]
      rfl
    _ ≤ ∫ z, ∫ ξ, ‖(OMA.S_mo_89801.smoothChi ρ u z ξ)^2 - (OMA.S_mo_89801.chi ξ (u z))^2‖ :=
      integral_mono hs.integral_prod_left.norm hs.norm.integral_prod_left
        (fun z => norm_integral_le_integral_norm _)
    _ = ∫ p : OMA.S_mo_89801.SpaceTime d × ℝ, ‖(OMA.S_mo_89801.smoothChi ρ u p.1 p.2)^2 - (OMA.S_mo_89801.chi p.2 (u p.1))^2‖ :=
      (integral_prod _ hs.norm).symm
    _ ≤ 2*(∫ p : OMA.S_mo_89801.SpaceTime d × ℝ, |OMA.S_mo_89801.smoothChi ρ u p.1 p.2 - OMA.S_mo_89801.chi p.2 (u p.1)|) := by
      rw [← integral_const_mul]
      apply integral_mono hs.norm (hd.norm.const_mul 2)
      intro p
      exact square_difference_le (smooth_abs_le hρm hρ hm hn h1 _ _) (chi_abs_le _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (phase_error_bound hρm hρ hm hu hn h1) (by norm_num)

lemma kernel_average_tendsto {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hu : Integrable u volume)
    {ρ : ℝ → OMA.S_mo_89801.SpaceTime d → ℝ}
    (hn : ∀ ε > 0, ∀ w, 0 ≤ ρ ε w) (h1 : ∀ ε > 0, (∫ w, ρ ε w) = 1)
    (hs : ∀ r > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), support (ρ ε) ⊆ Metric.ball 0 r) :
    Tendsto (fun ε => ∫ w, ρ ε w * transErr u w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : Tendsto (fun ε => support (ρ ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (0 : OMA.S_mo_89801.SpaceTime d)).smallSets := by
    rw [tendsto_smallSets_iff]
    intro U hU
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [hs r hr] with ε hε
    exact hε.trans hb
  have hcg : Tendsto (Function.uncurry (fun _ : ℝ => fun w : OMA.S_mo_89801.SpaceTime d => transErr u (-w)))
      ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 (0 : OMA.S_mo_89801.SpaceTime d)) (𝓝 0) := by
    have hn' : Tendsto (fun p : ℝ × OMA.S_mo_89801.SpaceTime d => -p.2)
        ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 (0 : OMA.S_mo_89801.SpaceTime d)) (𝓝 (0 : OMA.S_mo_89801.SpaceTime d)) := by
      simpa only [neg_zero] using
        ((tendsto_snd : Tendsto (Prod.snd : ℝ × OMA.S_mo_89801.SpaceTime d → OMA.S_mo_89801.SpaceTime d)
          ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 (0 : OMA.S_mo_89801.SpaceTime d)) (𝓝 (0 : OMA.S_mo_89801.SpaceTime d))).neg)
    exact (transErr_tendsto hu).comp hn' 
  have hc := MeasureTheory.convolution_tendsto_right (μ := (volume : Measure (OMA.S_mo_89801.SpaceTime d)))
    (g := fun _ : ℝ => fun w : OMA.S_mo_89801.SpaceTime d => transErr u (-w))
    (k := fun _ : ℝ => (0 : OMA.S_mo_89801.SpaceTime d)) (x₀ := (0 : OMA.S_mo_89801.SpaceTime d)) (z₀ := (0 : ℝ))
    (hpos.mono fun ε hε => hn ε hε) (hpos.mono fun ε hε => h1 ε hε) hsmall
    (Eventually.of_forall fun _ => ((transErr_continuous hu).comp continuous_neg).aestronglyMeasurable)
    hcg tendsto_const_nhds
  simpa only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, zero_sub, neg_neg] using hc

lemma global_limit_meas {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hm : Measurable u) (hu : Integrable u volume) {ρ : ℝ → OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρ : ∀ ε > 0, Measurable (ρ ε) ∧ Integrable (ρ ε) volume ∧
      (∀ w, 0 ≤ ρ ε w) ∧ (∫ w, ρ ε w) = 1)
    (hs : ∀ r > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), support (ρ ε) ⊆ Metric.ball 0 r) :
    Tendsto (fun ε => ∫⁻ z, ‖energyDiff (ρ ε) u z‖ₑ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ha := kernel_average_tendsto hu (fun ε he => (hρ ε he).2.2.1)
    (fun ε he => (hρ ε he).2.2.2) hs
  have ht : Tendsto (fun ε => ENNReal.ofReal (2*(∫ w, ρ ε w * transErr u w)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have htwo : Tendsto (fun ε => 2*(∫ w, ρ ε w * transErr u w))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using ha.const_mul (2 : ℝ)
    convert! (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp htwo using 1 <;>
      simp only [ENNReal.ofReal_zero, Function.comp_def]
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫⁻ z, ‖energyDiff (ρ ε) u z‖ₑ) ≤
      ENNReal.ofReal (2*(∫ w, ρ ε w * transErr u w)) := by
    have hp : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    filter_upwards [hp] with ε he
    obtain ⟨hrm, hr, hn, h1⟩ := hρ ε he
    rw [← ofReal_integral_norm_eq_lintegral_enorm (energyDiff_integrable hrm hr hm hu hn h1)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs] using energyDiff_bound hrm hr hm hu hn h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) hb

lemma smoothChi_congr_ae {d : ℕ} {u v : OMA.S_mo_89801.SpaceTime d → ℝ} (h : u =ᵐ[volume] v)
    (ρ : OMA.S_mo_89801.SpaceTime d → ℝ) (z : OMA.S_mo_89801.SpaceTime d) (ξ : ℝ) :
    OMA.S_mo_89801.smoothChi ρ u z ξ = OMA.S_mo_89801.smoothChi ρ v z ξ := by
  have hp : MeasurePreserving (fun w : OMA.S_mo_89801.SpaceTime d => z-w) volume volume :=
    Measure.measurePreserving_sub_left volume z
  apply integral_congr_ae
  filter_upwards [hp.quasiMeasurePreserving.ae_eq h] with w hw
  dsimp only [Function.comp_apply] at hw
  rw [hw]

lemma global_limit {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ} (hu : Integrable u volume)
    {ρ : ℝ → OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρ : ∀ ε > 0, Measurable (ρ ε) ∧ Integrable (ρ ε) volume ∧
      (∀ w, 0 ≤ ρ ε w) ∧ (∫ w, ρ ε w) = 1)
    (hs : ∀ r > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), support (ρ ε) ⊆ Metric.ball 0 r) :
    Tendsto (fun ε => ∫⁻ z, ‖energyDiff (ρ ε) u z‖ₑ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let v := hu.aestronglyMeasurable.mk u
  have hv : Measurable v := hu.aestronglyMeasurable.measurable_mk
  have he : u =ᵐ[volume] v := hu.aestronglyMeasurable.ae_eq_mk
  have hvi : Integrable v volume := hu.congr he
  have heq (ε : ℝ) : (∫⁻ z, ‖energyDiff (ρ ε) u z‖ₑ) = ∫⁻ z, ‖energyDiff (ρ ε) v z‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [he] with z hz
    unfold energyDiff
    simp_rw [smoothChi_congr_ae he, hz]
  simpa only [heq] using global_limit_meas hv hvi hρ hs

lemma local_limit {d : ℕ} {u : OMA.S_mo_89801.SpaceTime d → ℝ}
    (hu : ∀ K : Set (OMA.S_mo_89801.SpaceTime d), IsCompact K → K ⊆ OMA.S_mo_89801.future d → IntegrableOn u K)
    {ρ : ℝ → OMA.S_mo_89801.SpaceTime d → ℝ}
    (hρ : ∀ ε > 0, ContDiff ℝ ∞ (ρ ε) ∧ HasCompactSupport (ρ ε) ∧
      (∀ w, 0 ≤ ρ ε w) ∧ (∫ w, ρ ε w) = 1)
    (hs : ∀ r > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), support (ρ ε) ⊆ Metric.ball 0 r)
    (K : Set (OMA.S_mo_89801.SpaceTime d)) (hK : IsCompact K) (hKU : K ⊆ OMA.S_mo_89801.future d) :
    Tendsto (fun ε => ∫⁻ z in K, ‖energyDiff (ρ ε) u z‖ₑ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hU : IsOpen (OMA.S_mo_89801.future d) := isOpen_lt continuous_const continuous_fst
  obtain ⟨r, hr, hL⟩ := hK.exists_cthickening_subset_open hU hKU
  let L := Metric.cthickening r K
  let v := L.indicator u
  have hLc : IsCompact L := hK.cthickening
  have hv : Integrable v volume := (hu L hLc hL).integrable_indicator hLc.measurableSet
  have hKv : ∀ z ∈ K, v z = u z := by
    intro z hz
    exact Set.indicator_of_mem (Metric.self_subset_cthickening (δ := r) K hz) u
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K, ∀ ξ : ℝ,
      OMA.S_mo_89801.smoothChi (ρ ε) u z ξ = OMA.S_mo_89801.smoothChi (ρ ε) v z ξ := by
    filter_upwards [hs r hr] with ε he z hz ξ
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : ρ ε w = 0
    · simp [hw]
    · have hwb : w ∈ Metric.ball (0 : OMA.S_mo_89801.SpaceTime d) r := he hw
      have hwNorm : ‖w‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hwb
      have hzw : z-w ∈ L := Metric.mem_cthickening_of_dist_le (z-w) z r K hz (by
        have he : z-w-z = -w := by abel
        simpa only [dist_eq_norm, he, norm_neg] using hwNorm.le)
      rw [show v (z-w) = u (z-w) from Set.indicator_of_mem hzw u]
  have ht := global_limit hv (fun ε he =>
    ⟨(hρ ε he).1.continuous.measurable,
      (hρ ε he).1.continuous.integrable_of_hasCompactSupport (hρ ε he).2.1,
      (hρ ε he).2.2.1, (hρ ε he).2.2.2⟩) hs
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫⁻ z in K, ‖energyDiff (ρ ε) u z‖ₑ) ≤
      ∫⁻ z, ‖energyDiff (ρ ε) v z‖ₑ := by
    filter_upwards [heq] with ε he
    calc
      _ = ∫⁻ z in K, ‖energyDiff (ρ ε) v z‖ₑ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        unfold energyDiff
        simp_rw [he z hz, hKv z hz]
      _ ≤ _ := setLIntegral_le_lintegral K _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) hb

lemma whole : ∀ (d : ℕ) (u : OMA.S_mo_89801.SpaceTime d → ℝ) (A : ℝ → Fin d → ℝ),
    (∀ K : Set (OMA.S_mo_89801.SpaceTime d), IsCompact K → K ⊆ OMA.S_mo_89801.future d → IntegrableOn u K) →
    (∀ (i : Fin d) (K : Set (OMA.S_mo_89801.SpaceTime d)), IsCompact K → K ⊆ OMA.S_mo_89801.future d →
      IntegrableOn (fun z => A (u z) i) K) →
    (∀ ψ : OMA.S_mo_89801.SpaceTime d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ OMA.S_mo_89801.future d →
      (∫ z, u z * (fderiv ℝ ψ z) (1, 0) +
        ∑ i : Fin d, A (u z) i * (fderiv ℝ ψ z) (0, Pi.single i 1)) = 0) →
    ∀ ρ : ℝ → OMA.S_mo_89801.SpaceTime d → ℝ,
      (∀ ε > 0, ContDiff ℝ ∞ (ρ ε) ∧ HasCompactSupport (ρ ε) ∧
        (∀ w, 0 ≤ ρ ε w) ∧ (∫ w, ρ ε w) = 1) →
      (∀ r > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), support (ρ ε) ⊆ Metric.ball 0 r) →
      ∀ K : Set (OMA.S_mo_89801.SpaceTime d), IsCompact K → K ⊆ OMA.S_mo_89801.future d →
        Tendsto (fun ε => ∫⁻ z in K, ‖(∫ ξ, (OMA.S_mo_89801.smoothChi (ρ ε) u z ξ)^2) - |u z|‖ₑ)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro d u A hu hA hpde ρ hρ hs K hK hKU
  exact local_limit hu hρ hs K hK hKU

end D7Kinetic89801

theorem OMA.solution : type_of% @OMA.S_mo_89801.main := D7Kinetic89801.whole
