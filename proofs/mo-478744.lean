import OMAStatements.S_mo_478744

namespace OMA.S_mo_478744
open MeasureTheory

lemma project_cont {d : ℕ} : Continuous (project (d := d)) :=
  continuous_pi fun i => (continuous_quotient_mk'.comp (continuous_apply i))

lemma project_meas {d : ℕ} : Measurable (project (d := d)) := project_cont.measurable

lemma project_neg {d : ℕ} (y : Fin d → ℝ) : project (-y) = - project y := by
  funext i; simp [project]

lemma project_add {d : ℕ} (y z : Fin d → ℝ) : project (y + z) = project y + project z := by
  funext i; simp [project]

lemma smooth_cont {d : ℕ} {g : Space d → ℝ} (hg : SmoothTest g) : Continuous g := by
  have hq : Topology.IsQuotientMap (project (d := d)) :=
    (IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)).isQuotientMap
  exact hq.continuous_iff.mpr hg.continuous

lemma cont_bdd {d : ℕ} {g : Space d → ℝ} (hg : Continuous g) : ∃ M, ∀ x, |g x| ≤ M := by
  let G : C(Space d, ℝ) := ⟨g, hg⟩
  exact ⟨‖G‖, fun x => by have := G.norm_coe_le_norm x; rw [Real.norm_eq_abs] at this; exact this⟩

lemma T_mp {d : ℕ} (s : ℝ) : MeasurePreserving (fun p : (Fin d → ℝ) × Space d => (p.1, p.2 + project (s • p.1)))
    (volume.prod volume) (volume.prod volume) := by
  refine MeasurePreserving.skew_product (f := id) (MeasurePreserving.id volume)
    (g := fun y x => x + project (s • y)) ?_ ?_
  · exact measurable_snd.add (project_meas.comp (measurable_fst.const_smul s))
  · exact Filter.Eventually.of_forall fun y => (measurePreserving_add_right volume (project (s • y))).map_eq

lemma G_int {d : ℕ} {k : (Fin d → ℝ) → ℝ} (hk : Integrable k) {f b : Space d → ℝ}
    (hf : Integrable f) (hb : Continuous b) {M : ℝ} (hM : ∀ x, |b x| ≤ M) (s t : ℝ) :
    Integrable (fun p : (Fin d → ℝ) × Space d =>
      k p.1 * f (p.2 + project (s • p.1)) * b (p.2 + project (t • p.1))) (volume.prod volume) := by
  have h1 : Integrable (fun p : (Fin d → ℝ) × Space d =>
      k p.1 * f p.2 * b (p.2 + project ((t - s) • p.1))) (volume.prod volume) := by
    refine (hk.mul_prod hf).mul_bdd (c := M) ?_ ?_
    · exact (hb.comp (continuous_snd.add (project_cont.comp (continuous_fst.const_smul (t - s))))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _
  have h2 := (T_mp (d := d) s).integrable_comp_of_integrable h1
  refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Function.comp]
  congr 2
  rw [add_assoc, ← project_add, ← add_smul]; congr 3; ring

lemma hneg1 {d : ℕ} (x : Space d) (y : Fin d → ℝ) : x + project ((-1 : ℝ) • y) = x - project y := by
  rw [neg_one_smul, project_neg, sub_eq_add_neg]

lemma hzero {d : ℕ} (x : Space d) (y : Fin d → ℝ) : x + project ((0 : ℝ) • y) = x := by
  have : project (0 : Fin d → ℝ) = 0 := by funext i; simp [project]
  rw [zero_smul, this, add_zero]

lemma perq_eq {d : ℕ} {k : (Fin d → ℝ) → ℝ} (hk : Integrable k) (hkneg : ∀ y, k (-y) = k y)
    {f b : Space d → ℝ} (hf : Integrable f) (hb : Continuous b) {M : ℝ} (hM : ∀ x, |b x| ≤ M) :
    ∫ x, (∫ y, k y * f (x - project y)) * b x = ∫ x, f x * ∫ y, k y * b (x - project y) := by
  have I1 := G_int hk hf hb hM (-1) 0
  have I2 := G_int hk hf hb hM 0 (-1)
  simp only [hneg1, hzero] at I1 I2
  calc ∫ x, (∫ y, k y * f (x - project y)) * b x
      = ∫ x, ∫ y, k y * f (x - project y) * b x := by
        congr 1; funext x; rw [← integral_mul_const]
    _ = ∫ y, ∫ x, k y * f (x - project y) * b x :=
        (integral_integral_swap (f := fun y x => k y * f (x - project y) * b x) I1).symm
    _ = ∫ y, k y * ∫ x, f x * b (x + project y) := by
        congr 1; funext y
        have := integral_sub_right_eq_self (μ := volume)
          (fun x => k y * (f x * b (x + project y))) (project y)
        simp only [sub_add_cancel] at this
        rw [← integral_const_mul, ← this]
        congr 1; funext x; ring
    _ = ∫ y, k y * ∫ x, f x * b (x - project y) := by
        rw [← integral_neg_eq_self]
        congr 1; funext y
        rw [hkneg, project_neg]; simp_rw [← sub_eq_add_neg]
    _ = ∫ y, ∫ x, k y * f x * b (x - project y) := by
        congr 1; funext y; rw [← integral_const_mul]; congr 1; funext x; ring
    _ = ∫ x, ∫ y, k y * f x * b (x - project y) :=
        integral_integral_swap (f := fun y x => k y * f x * b (x - project y)) I2
    _ = ∫ x, f x * ∫ y, k y * b (x - project y) := by
        congr 1; funext x; rw [← integral_const_mul]; congr 1; funext y; ring

lemma perq_bd {d : ℕ} {k : (Fin d → ℝ) → ℝ} (hk : Integrable k) (hk0 : ∀ y, 0 ≤ k y)
    {f b : Space d → ℝ} (hf : Integrable f) {M : ℝ} (hM : ∀ x, |b x| ≤ M) :
    ∫ x, |(∫ y, k y * f (x - project y)) * b x| ≤ M * ((∫ y, k y) * ∫ x, |f x|) := by
  have I1 := G_int (b := fun _ => (1:ℝ)) hk hf.abs continuous_const (M := 1) (fun _ => by simp) (-1) 0
  simp only [hneg1, mul_one] at I1
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hint : Integrable (fun x => (∫ y, k y * |f (x - project y)|) * M) := by
    have := I1.swap.integral_prod_left
    exact this.mul_const M
  calc ∫ x, |(∫ y, k y * f (x - project y)) * b x|
      ≤ ∫ x, (∫ y, k y * |f (x - project y)|) * M := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) hint
          (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [abs_mul]
        refine mul_le_mul ?_ (hM x) (abs_nonneg _) ?_
        · refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
          congr 1; funext y; rw [abs_mul, abs_of_nonneg (hk0 y)]
        · exact integral_nonneg fun y => mul_nonneg (hk0 y) (abs_nonneg _)
    _ = M * ((∫ y, k y) * ∫ x, |f x|) := by
        rw [integral_mul_const, mul_comm]
        congr 1
        rw [integral_integral_swap (f := fun x y => k y * |f (x - project y)|) I1.swap,
          ← integral_mul_const]
        congr 1; funext y
        rw [integral_const_mul, integral_sub_right_eq_self (fun x => |f x|) (project y)]

noncomputable def g1 (t : ℝ) (z : ℝ) : ℝ := Real.exp (-(z ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)

noncomputable def Kr {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : ℝ := ∏ i, g1 t (y i)

lemma g1_eq (t z : ℝ) : g1 t z = Real.exp (-(1 / (4 * t)) * z ^ 2) / Real.sqrt (4 * Real.pi * t) := by
  unfold g1; congr 2; ring

lemma g1_int {t : ℝ} (ht : 0 < t) : Integrable (g1 t) := by
  have : (g1 t) = fun z => Real.exp (-(1 / (4 * t)) * z ^ 2) / Real.sqrt (4 * Real.pi * t) := by
    funext z; exact g1_eq t z
  rw [this]
  exact (integrable_exp_neg_mul_sq (by positivity)).div_const _

lemma g1_integral {t : ℝ} (ht : 0 < t) : ∫ z, g1 t z = 1 := by
  simp_rw [g1_eq]
  rw [integral_div, integral_gaussian]
  have : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [this, div_self]
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

lemma Kr_int {d : ℕ} {t : ℝ} (ht : 0 < t) : Integrable (Kr (d := d) t) := by
  have := Integrable.fintype_prod (ι := Fin d) (f := fun _ => g1 t) (μ := fun _ => volume)
    (fun _ => g1_int ht)
  exact this

lemma Kr_integral {d : ℕ} {t : ℝ} (ht : 0 < t) : ∫ y, Kr (d := d) t y = 1 := by
  unfold Kr
  rw [integral_fintype_prod_volume_eq_prod (fun _ => g1 t)]
  simp [g1_integral ht]

lemma Kr_nonneg {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : 0 ≤ Kr t y :=
  Finset.prod_nonneg fun i _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

lemma Kr_neg {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : Kr t (-y) = Kr t y := by
  unfold Kr g1; simp

lemma Kr_meas {d : ℕ} (r : ℝ) :
    Measurable (fun p : ℝ × (Fin d → ℝ) => Kr (r - p.1) p.2) := by
  unfold Kr g1; fun_prop

lemma heat_eq {d : ℕ} {t : ℝ} (ht : 0 < t) (f : Space d → ℝ) (x : Space d) :
    heat t f x = ∫ y, Kr t y * f (x - project y) := by
  simp only [heat, if_neg (not_le.mpr ht)]; rfl

lemma conv_int {d : ℕ} {k : (Fin d → ℝ) → ℝ} (hk : Integrable k) {f : Space d → ℝ}
    (hf : Integrable f) : Integrable (fun x => ∫ y, k y * f (x - project y)) := by
  have I1 := G_int (b := fun _ => (1:ℝ)) hk hf continuous_const (M := 1) (fun _ => by simp) (-1) 0
  simp only [hneg1, mul_one] at I1
  exact I1.swap.integral_prod_left

example {d : ℕ} : Measure.IsNegInvariant (volume : Measure (Fin d → ℝ)) := inferInstance
example {d : ℕ} : (volume : Measure (Space d)).IsAddRightInvariant := inferInstance
example {d : ℕ} : SecondCountableTopology (Space d) := inferInstance
example {d : ℕ} : BorelSpace (Space d) := inferInstance
example {d : ℕ} : MeasurableSub₂ (Space d) := inferInstance
example {d : ℕ} : IsFiniteMeasure (volume : Measure (Space d)) := inferInstance

end OMA.S_mo_478744

open MeasureTheory OMA.S_mo_478744 in
theorem OMA.solution : type_of% @OMA.S_mo_478744.main := by
  intro d r hr h H u X c φ F hH hX hF hu
  have h1 : ∀ x, φ r x = H x - (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) + X r x := by
    intro x
    have e : ∀ q, (fun y => splitCubic (u q y) (X q y) (c q)) = F q := by
      intro q; funext y; simp only [F, φ, splitCubic, wickCube, wickSquare]; ring
    simp only [e] at hu
    simp only [φ]; rw [hu x]
  refine ⟨h1, ?_⟩
  clear_value F φ
  intro g hg
  have hgc := smooth_cont hg
  obtain ⟨M, hM⟩ := cont_bdd hgc
  have hgb : ∀ᵐ x ∂(volume : Measure (Space d)), ‖g x‖ ≤ M :=
    Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 r) with hμ
  have hFint : Integrable (fun z : ℝ × Space d => F z.1 z.2) (μ.prod volume) := by
    rw [hμ, Measure.restrict_prod_eq_prod_univ]
    exact hF.mono_set (Set.prod_mono Set.Ioo_subset_Ioc_self subset_rfl)
  set Ψ : ℝ → Space d → ℝ := fun q x => (∫ y, Kr (r - q) y * F q (x - project y)) * g x with hΨ
  have hT : MeasurePreserving (fun p : (Fin d → ℝ) × (ℝ × Space d) => (p.1, (p.2.1, p.2.2 - project p.1)))
      (volume.prod (μ.prod volume)) (volume.prod (μ.prod volume)) := by
    refine MeasurePreserving.skew_product (f := id) (MeasurePreserving.id volume)
      (g := fun (y : Fin d → ℝ) (p : ℝ × Space d) => (p.1, p.2 - project y)) ?_ ?_
    · exact (measurable_snd.fst).prodMk (measurable_snd.snd.sub (project_meas.comp measurable_fst))
    · exact Filter.Eventually.of_forall fun y =>
        ((MeasurePreserving.id μ).prod (measurePreserving_sub_right volume (project y))).map_eq
  have hG3 : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (ℝ × Space d) =>
      Kr (r - p.2.1) p.1 * F p.2.1 (p.2.2 - project p.1)) (volume.prod (μ.prod volume)) := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact ((Kr_meas (d := d) r).comp (measurable_snd.fst.prodMk measurable_fst)).aestronglyMeasurable
    · have hA : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (ℝ × Space d) => F p.2.1 p.2.2)
          (volume.prod (μ.prod volume)) := hFint.aestronglyMeasurable.comp_snd
      exact hA.comp_measurePreserving hT
  have hΨm : AEStronglyMeasurable (Function.uncurry Ψ) (μ.prod volume) := by
    have := hG3.prod_swap.integral_prod_right'
    exact this.mul (hgc.comp continuous_snd).aestronglyMeasurable
  have hae : ∀ᵐ q ∂μ, q ∈ Set.Ioo 0 r ∧ Integrable (F q) :=
    (ae_restrict_mem measurableSet_Ioo).and hFint.prod_right_ae
  have hΨint : Integrable (Function.uncurry Ψ) (μ.prod volume) := by
    rw [integrable_prod_iff hΨm]
    constructor
    · filter_upwards [hae] with q hq
      have ht : 0 < r - q := sub_pos.mpr hq.1.2
      exact (conv_int (Kr_int ht) hq.2).mul_bdd hgc.aestronglyMeasurable hgb
    · refine Integrable.mono' ((hFint.integral_norm_prod_left).const_mul M)
        hΨm.norm.integral_prod_right' ?_
      filter_upwards [hae] with q hq
      have ht : 0 < r - q := sub_pos.mpr hq.1.2
      have hb := perq_bd (Kr_int ht) (Kr_nonneg _) hq.2 hM
      rw [Kr_integral ht, one_mul] at hb
      rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, hΨ]
      exact hb
  have hIg : ∀ x, (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x = ∫ q, Ψ q x ∂μ := by
    intro x
    rw [integral_Ioc_eq_integral_Ioo, ← integral_mul_const, hμ]
    refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
    simp only [hΨ, heat_eq (sub_pos.mpr hq.2)]
  have hIgint : Integrable (fun x => (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x) := by
    simp_rw [hIg]
    exact hΨint.integral_prod_right
  have hHg : Integrable (fun x => H x * g x) := hH.1.mul_bdd hgc.aestronglyMeasurable hgb
  have hXg : Integrable (fun x => X r x * g x) := hX.mul_bdd hgc.aestronglyMeasurable hgb
  have key : ∫ x, (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x =
      ∫ q in Set.Ioc 0 r, pairing (F q) (heat (r - q) g) := by
    simp_rw [hIg]
    rw [← integral_integral_swap hΨint, integral_Ioc_eq_integral_Ioo, ← hμ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with q hq
    have ht : 0 < r - q := sub_pos.mpr hq.1.2
    simp only [hΨ, pairing, heat_eq ht]
    exact perq_eq (Kr_int ht) (Kr_neg _) hq.2 hgc hM
  have e1 : pairing (φ r) g = ∫ x, (H x * g x - (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x
      + X r x * g x) := by
    unfold pairing; congr 1; funext x; rw [h1 x]; ring
  have hsub : Integrable (fun x => H x * g x - (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x) :=
    hHg.sub hIgint
  rw [e1, integral_add hsub hXg, integral_sub hHg hIgint, key, ← hH.2 g hg]
  rfl
