import OMAStatements.S_mo_478744
open MeasureTheory Set
open OMA.S_mo_478744

namespace OMA.X_mo_478744

noncomputable def K {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : ℝ :=
  ∏ i, Real.exp (-(y i ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)

lemma K_nonneg {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : 0 ≤ K t y :=
  Finset.prod_nonneg fun i _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

lemma K_neg {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : K t (-y) = K t y := by
  simp [K]

lemma K_meas {d : ℕ} (r : ℝ) {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : (ℝ × α) × (Fin d → ℝ) => K (r - p.1.1) p.2) := by
  unfold K; fun_prop

lemma one_dim (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)) ∧
    ∫ x : ℝ, Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) = 1 := by
  have e : ∀ x : ℝ, -(x ^ 2) / (4 * t) = -(1 / (4 * t)) * x ^ 2 := fun x => by ring
  simp only [e]
  have hb : 0 < 1 / (4 * t) := by positivity
  refine ⟨(integrable_exp_neg_mul_sq hb).div_const _, ?_⟩
  rw [integral_div, integral_gaussian]
  have : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [this, div_self]
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

lemma K_int {d : ℕ} (t : ℝ) (ht : 0 < t) :
    Integrable (K (d := d) t) ∧ ∫ y, K (d := d) t y = 1 := by
  have h1 := one_dim t ht
  constructor
  · have := Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun _ x => Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)) (fun _ => h1.1)
    rw [← volume_pi] at this
    exact this
  · unfold K
    rw [volume_pi, integral_fintype_prod_eq_prod (fun _ x => Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t))]
    simp [h1.2]

lemma project_neg {d : ℕ} (y : Fin d → ℝ) : project (-y) = -project y := by
  funext i; simp [project]

lemma project_cont {d : ℕ} : Continuous (project (d := d)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)


noncomputable def sec {d : ℕ} (x : Space d) : Fin d → ℝ :=
  fun i => ((AddCircle.measurableEquivIco 1 0 (x i) : Ico (0:ℝ) (0 + 1)) : ℝ)

lemma sec_meas {d : ℕ} : Measurable (sec (d := d)) :=
  measurable_pi_lambda _ fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply i))

lemma project_sec {d : ℕ} (x : Space d) : project (sec x) = x := by
  funext i
  simp only [project, sec]
  exact (AddCircle.equivIco 1 0).symm_apply_apply (x i)

lemma sec_mem {d : ℕ} (x : Space d) : sec x ∈ Icc (0 : Fin d → ℝ) 1 := by
  constructor <;> intro i
  · exact (AddCircle.measurableEquivIco 1 0 (x i)).2.1
  · have := (AddCircle.measurableEquivIco 1 0 (x i)).2.2
    simp only [zero_add] at this
    exact this.le

lemma test_props {d : ℕ} (g : Space d → ℝ) (hg : SmoothTest g) :
    Measurable g ∧ ∃ C, ∀ x, |g x| ≤ C := by
  have hc : Continuous (fun y => g (project y)) := hg.continuous
  have e : g = (fun y => g (project y)) ∘ sec := by funext x; simp [project_sec]
  refine ⟨e ▸ hc.measurable.comp sec_meas, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  have := hC _ (sec_mem x)
  simpa [project_sec, Real.norm_eq_abs] using this


lemma K_meas1 {d : ℕ} (t : ℝ) : Measurable (K (d := d) t) := by
  unfold K; fun_prop

lemma S_mp {d : ℕ} (r : ℝ) :
    MeasurePreserving (fun p : (ℝ × Space d) × (Fin d → ℝ) => ((p.1.1, p.1.2 - project p.2), -p.2))
      (((volume.restrict (Ioo 0 r)).prod (volume : Measure (Space d))).prod volume)
      (((volume.restrict (Ioo 0 r)).prod (volume : Measure (Space d))).prod volume) := by
  set μ := (volume.restrict (Ioo 0 r)).prod (volume : Measure (Space d))
  have h1 : MeasurePreserving (fun p : (Fin d → ℝ) × (ℝ × Space d) => (-p.1, (p.2.1, p.2.2 - project p.1)))
      ((volume : Measure (Fin d → ℝ)).prod μ) ((volume : Measure (Fin d → ℝ)).prod μ) := by
    refine MeasurePreserving.skew_product (f := Neg.neg)
      (g := fun y (z : ℝ × Space d) => (z.1, z.2 - project y)) (Measure.measurePreserving_neg _) ?_ ?_
    · have : Measurable (project (d := d)) := project_cont.measurable
      fun_prop
    · refine Filter.Eventually.of_forall fun y => ?_
      exact (MeasurePreserving.prod (MeasurePreserving.id _) (measurePreserving_sub_right volume (project y))).map_eq
  exact ((Measure.measurePreserving_swap).comp h1).comp Measure.measurePreserving_swap

lemma core {d : ℕ} (r : ℝ) (Fp : ℝ × Space d → ℝ)
    (hF : Integrable Fp ((volume.restrict (Ioo 0 r)).prod (volume : Measure (Space d))))
    (g : Space d → ℝ) (hgm : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x => (∫ q in Ioo 0 r, ∫ y, K (r - q) y * Fp (q, x - project y)) * g x) ∧
    ∫ x, (∫ q in Ioo 0 r, ∫ y, K (r - q) y * Fp (q, x - project y)) * g x =
      ∫ q in Ioo 0 r, ∫ x, Fp (q, x) * ∫ y, K (r - q) y * g (x - project y) := by
  set μ := (volume.restrict (Ioo 0 r)).prod (volume : Measure (Space d)) with hμ
  set ν := (volume : Measure (Fin d → ℝ))
  have hpm : Measurable (project (d := d)) := project_cont.measurable
  set Φ1 : (ℝ × Space d) × (Fin d → ℝ) → ℝ :=
    fun p => K (r - p.1.1) p.2 * Fp (p.1.1, p.1.2 - project p.2) * g p.1.2 with hΦ1
  set Φ2 : (ℝ × Space d) × (Fin d → ℝ) → ℝ :=
    fun p => K (r - p.1.1) p.2 * Fp p.1 * g (p.1.2 - project p.2) with hΦ2
  have hS := S_mp (d := d) r
  have hcomp : Φ2 ∘ (fun p : (ℝ × Space d) × (Fin d → ℝ) => ((p.1.1, p.1.2 - project p.2), -p.2)) = Φ1 := by
    funext p; simp only [Function.comp, Φ1, Φ2, K_neg, project_neg, sub_neg_eq_add, sub_add_cancel]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hΦ2m : AEStronglyMeasurable Φ2 (μ.prod ν) := by
    refine ((K_meas r).aestronglyMeasurable.mul hF.aestronglyMeasurable.comp_fst).mul ?_
    exact (hgm.comp (by fun_prop)).aestronglyMeasurable
  have hIoo : ∀ᵐ a ∂μ, a.1 ∈ Ioo 0 r :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hΦ2i : Integrable Φ2 (μ.prod ν) := by
    rw [integrable_prod_iff hΦ2m]
    constructor
    · filter_upwards [hIoo] with a ha
      have hK := (K_int (d := d) (r - a.1) (sub_pos.mpr ha.2)).1
      have e : (fun y => Φ2 (a, y)) = fun y => K (r - a.1) y * Fp a * g (a.2 - project y) := rfl
      rw [e]
      refine Integrable.mono' ((hK.mul_const (|Fp a| * C))) ?_ (Filter.Eventually.of_forall fun y => ?_)
      · exact (((K_meas1 _).mul_const _).mul (hgm.comp (measurable_const.sub hpm))).aestronglyMeasurable
      · simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K_nonneg _ _)]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)) (K_nonneg _ _)
    · refine Integrable.mono' (hF.norm.mul_const C) hΦ2m.norm.integral_prod_right' ?_
      filter_upwards [hIoo] with a ha
      have hK := K_int (d := d) (r - a.1) (sub_pos.mpr ha.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ y, ‖Φ2 (a, y)‖ ∂ν ≤ ∫ y, K (r - a.1) y * (‖Fp a‖ * C) ∂ν := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hK.1.mul_const _) (Filter.Eventually.of_forall fun y => ?_)
            show ‖K (r - a.1) y * Fp a * g (a.2 - project y)‖ ≤ _
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K_nonneg _ _)]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)) (K_nonneg _ _)
        _ = ‖Fp a‖ * C := by rw [integral_mul_const, hK.2, one_mul]
  have hΦ1i : Integrable Φ1 (μ.prod ν) := by
    rw [← hcomp]; exact (hS.integrable_comp hΦ2m).mpr hΦ2i
  have hEq : ∫ p, Φ1 p ∂(μ.prod ν) = ∫ p, Φ2 p ∂(μ.prod ν) := by
    have := integral_map hS.measurable.aemeasurable (by rw [hS.map_eq]; exact hΦ2m)
    rw [hS.map_eq] at this
    rw [this, ← hcomp]; rfl
  have hpt : ∀ x, (∫ q in Ioo 0 r, ∫ y, K (r - q) y * Fp (q, x - project y)) * g x =
      ∫ q in Ioo 0 r, ∫ y, Φ1 ((q, x), y) := by
    intro x
    rw [← integral_mul_const]
    congr 1; funext q
    rw [← integral_mul_const]
  have hint : Integrable (fun x => ∫ q in Ioo 0 r, ∫ y, Φ1 ((q, x), y)) := by
    have := hΦ1i.integral_prod_left.integral_prod_right
    exact this
  have hfun := funext hpt
  refine ⟨by rw [hfun]; exact hint, ?_⟩
  rw [hfun]
  rw [← integral_prod_symm (fun a => ∫ y, Φ1 (a, y)) hΦ1i.integral_prod_left, ← integral_prod _ hΦ1i,
    hEq, integral_prod _ hΦ2i, hμ, integral_prod _ hΦ2i.integral_prod_left]
  congr 1; funext q; congr 1; funext x
  rw [← integral_const_mul]
  congr 1; funext y
  simp only [Φ2]; ring

end OMA.X_mo_478744

open OMA.X_mo_478744
theorem OMA.solution : type_of% @OMA.S_mo_478744.main := by
  intro d r hr h H u X c φ F hH hX hF hu
  have hsplit : ∀ q, (fun y => splitCubic (u q y) (X q y) (c q)) = F q := by
    intro q; funext y
    show _ = wickCube (u q y + X q y) (c q)
    simp only [splitCubic, wickCube, wickSquare]; ring
  have part1 : ∀ x, φ r x = H x - (∫ q in Ioc 0 r, heat (r - q) (F q) x) + X r x := by
    intro x
    show u r x + X r x = _
    rw [hu x]; simp only [hsplit]
  refine ⟨part1, ?_⟩
  intro g hg
  obtain ⟨hgm, C, hC⟩ := test_props g hg
  set Fp : ℝ × Space d → ℝ := fun z => F z.1 z.2 with hFp
  have hFi : Integrable Fp ((volume.restrict (Ioo 0 r)).prod (volume : Measure (Space d))) := by
    have := hF
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at this
    exact this
  obtain ⟨hint, hcore⟩ := core r Fp hFi g hgm C hC
  have hI : ∀ x, (∫ q in Ioc 0 r, heat (r - q) (F q) x) =
      ∫ q in Ioo 0 r, ∫ y, K (r - q) y * Fp (q, x - project y) := by
    intro x
    rw [← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
    have : ¬ (r - q ≤ 0) := not_le.mpr (sub_pos.mpr hq.2)
    simp only [heat, this, if_false]
    rfl
  have hR : (∫ q in Ioc 0 r, pairing (F q) (heat (r - q) g)) =
      ∫ q in Ioo 0 r, ∫ x, Fp (q, x) * ∫ y, K (r - q) y * g (x - project y) := by
    rw [← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
    have : ¬ (r - q ≤ 0) := not_le.mpr (sub_pos.mpr hq.2)
    simp only [pairing, heat, this, if_false]
    rfl
  have hgb : ∀ᵐ x ∂(volume : Measure (Space d)), ‖g x‖ ≤ C :=
    Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x
  have hHg : Integrable (fun x => H x * g x) := by
    have := hH.1.bdd_mul hgm.aestronglyMeasurable hgb
    simpa [mul_comm] using this
  have hXg : Integrable (fun x => X r x * g x) := by
    have := hX.bdd_mul hgm.aestronglyMeasurable hgb
    simpa [mul_comm] using this
  have e : (fun x => φ r x * g x) = fun x => H x * g x -
      (∫ q in Ioo 0 r, ∫ y, K (r - q) y * Fp (q, x - project y)) * g x + X r x * g x := by
    funext x; rw [part1 x, hI x]; ring
  have hsub : Integrable (fun x => H x * g x -
      (∫ q in Ioo 0 r, ∫ y, K (r - q) y * Fp (q, x - project y)) * g x) := hHg.sub hint
  show ∫ x, φ r x * g x = h (heat r g) - (∫ q in Ioc 0 r, pairing (F q) (heat (r - q) g)) +
    ∫ x, X r x * g x
  rw [e, integral_add hsub hXg, integral_sub hHg hint, hcore, ← hR, ← hH.2 g hg]
  rfl
