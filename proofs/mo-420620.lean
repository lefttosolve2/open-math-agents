import OMAStatements.S_mo_420620

open MeasureTheory ProbabilityTheory

private lemma gaussianPDFReal_std_le_one (y : ℝ) : gaussianPDFReal 0 1 y ≤ 1 := by
  rw [gaussianPDFReal]
  have hpi : (1 : ℝ) ≤ 2 * Real.pi * ((1 : NNReal) : ℝ) := by
    have := Real.two_le_pi
    simp only [NNReal.coe_one, mul_one]
    linarith
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hpi
  have hinv : (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    exact hsqrt
  have hexp : Real.exp (-(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact neg_nonpos.mpr (sq_nonneg _)
    · positivity
  exact mul_le_one₀ hinv (Real.exp_nonneg _) hexp

private lemma gaussianReal_std_Icc_le (a b : ℝ) :
    gaussianReal 0 1 (Set.Icc a b) ≤ ENNReal.ofReal (b - a) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc
    ∫⁻ x in Set.Icc a b, gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Set.Icc a b, (1 : ENNReal) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro x _
        rw [gaussianPDF, ENNReal.ofReal_le_one]
        exact gaussianPDFReal_std_le_one x
    _ = volume (Set.Icc a b) := by simp
    _ = ENNReal.ofReal (b - a) := Real.volume_Icc

private lemma gaussianReal_std_strictMono_Iic :
    StrictMono (fun t : ℝ => gaussianReal 0 1 (Set.Iic t)) := by
  intro a b hab
  dsimp only
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.Iic_disjoint_Ioc le_rfl
  have hunion : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab.le).symm
  rw [hunion, measure_union hdisj measurableSet_Ioc]
  have hpos : 0 < gaussianReal 0 1 (Set.Ioc a b) := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hvol := gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
    rw [Real.volume_Ioc] at hvol
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hab] at hvol
  exact ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'

private lemma deriv_ne_zero_of_map_gaussian {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hmap : Measure.map f (gaussianReal 0 1) = gaussianReal 0 1) (x₀ : ℝ) :
    deriv f x₀ ≠ 0 := by
  intro h0
  let c : ℝ := gaussianPDFReal 0 1 (|x₀| + 1)
  have hc_pos : 0 < c := gaussianPDFReal_pos 0 1 (|x₀| + 1) one_ne_zero
  have hfd : HasDerivAt f 0 x₀ := by
    rw [← h0]
    exact (hf x₀).hasDerivAt
  have hlo : (fun x => f x - f x₀) =o[nhds x₀] (fun x => x - x₀) := by
    simpa using hfd.hasFDerivAt.isLittleO
  have hev : ∀ᶠ x in nhds x₀, ‖f x - f x₀‖ ≤ (c / 2) * ‖x - x₀‖ :=
    hlo.bound (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min δ₁ 1
  have hδ_pos : 0 < δ := lt_min hδ₁_pos one_pos
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have hsub : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆
      f ⁻¹' Set.Icc (f x₀ - (c / 2) * δ) (f x₀ + (c / 2) * δ) := by
    intro x hx
    have hdist : dist x x₀ < δ₁ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hx.1, hx.2, hδ_le_δ₁]
    have hfx := hδ₁ hdist
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hfx
    have hax : |x - x₀| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hle : |f x - f x₀| ≤ (c / 2) * δ :=
      hfx.trans (mul_le_mul_of_nonneg_left hax (by positivity))
    rw [Set.mem_preimage, Set.mem_Icc]
    rw [abs_sub_le_iff] at hle
    constructor <;> linarith [hle.1, hle.2]
  have hlower : ENNReal.ofReal (c * (2 * δ)) ≤ gaussianReal 0 1 (Set.Ioo (x₀ - δ) (x₀ + δ)) := by
    rw [gaussianReal_apply 0 one_ne_zero]
    calc
      ENNReal.ofReal (c * (2 * δ))
        = ENNReal.ofReal c * ENNReal.ofReal ((x₀ + δ) - (x₀ - δ)) := by
          rw [← ENNReal.ofReal_mul hc_pos.le]
          ring_nf
      _ = ENNReal.ofReal c * volume (Set.Ioo (x₀ - δ) (x₀ + δ)) := by
          rw [Real.volume_Ioo]
      _ = ∫⁻ _ in Set.Ioo (x₀ - δ) (x₀ + δ), ENNReal.ofReal c := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Set.Ioo (x₀ - δ) (x₀ + δ), gaussianPDF 0 1 x := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro x hx
          rw [gaussianPDF]
          apply ENNReal.ofReal_le_ofReal
          dsimp only [c]
          rw [gaussianPDFReal, gaussianPDFReal]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Real.exp_le_exp]
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [neg_le_neg_iff, sub_zero, sub_zero]
          apply sq_le_sq'
          · have : -(|x₀| + 1) ≤ x₀ - δ := by
              have := neg_abs_le x₀
              linarith [hδ_le_one]
            linarith [hx.1]
          · have : x₀ + δ ≤ |x₀| + 1 := by
              have := le_abs_self x₀
              linarith [hδ_le_one]
            linarith [hx.2]
  have hupper : gaussianReal 0 1 (Set.Ioo (x₀ - δ) (x₀ + δ)) ≤ ENNReal.ofReal (c * δ) := by
    calc
      gaussianReal 0 1 (Set.Ioo (x₀ - δ) (x₀ + δ))
        ≤ gaussianReal 0 1 (f ⁻¹' Set.Icc (f x₀ - (c / 2) * δ) (f x₀ + (c / 2) * δ)) :=
          measure_mono hsub
      _ = Measure.map f (gaussianReal 0 1)
            (Set.Icc (f x₀ - (c / 2) * δ) (f x₀ + (c / 2) * δ)) := by
          rw [Measure.map_apply hf.continuous.measurable measurableSet_Icc]
      _ = gaussianReal 0 1 (Set.Icc (f x₀ - (c / 2) * δ) (f x₀ + (c / 2) * δ)) := by
          rw [hmap]
      _ ≤ ENNReal.ofReal ((f x₀ + (c / 2) * δ) - (f x₀ - (c / 2) * δ)) :=
          gaussianReal_std_Icc_le _ _
      _ = ENNReal.ofReal (c * δ) := by ring_nf
  have hlt : ENNReal.ofReal (c * (2 * δ)) ≤ ENNReal.ofReal (c * δ) := hlower.trans hupper
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlt
  linarith [mul_pos hc_pos hδ_pos]

private lemma eq_id_of_strictMono_map_gaussian {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hmono : StrictMono f) (hmap : Measure.map f (gaussianReal 0 1) = gaussianReal 0 1)
    (x : ℝ) : f x = x := by
  have hpre : f ⁻¹' Set.Iic (f x) = Set.Iic x := by
    ext t
    exact hmono.le_iff_le
  have hmeas : gaussianReal 0 1 (Set.Iic (f x)) = gaussianReal 0 1 (Set.Iic x) := by
    conv_lhs => rw [← hmap, Measure.map_apply hf.continuous.measurable measurableSet_Iic, hpre]
  exact gaussianReal_std_strictMono_Iic.injective hmeas

theorem OMA.solution : type_of% @OMA.S_mo_420620.main := by
  intro f hf hmap
  have hne : ∀ x₀, deriv f x₀ ≠ 0 := deriv_ne_zero_of_map_gaussian hf hmap
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne_ab
    rcases lt_or_gt_of_ne hne_ab with hlt | hgt
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_zero hlt hf.continuous.continuousOn hab
      exact hne c hc
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_zero hgt hf.continuous.continuousOn hab.symm
      exact hne c hc
  rcases hf.continuous.strictMono_of_inj hinj with hmono | hanti
  · left
    exact eq_id_of_strictMono_map_gaussian hf hmono hmap
  · right
    intro x
    let g : ℝ → ℝ := fun t => -f t
    have hg_diff : Differentiable ℝ g := hf.neg
    have hg_mono : StrictMono g := hanti.neg
    have hg_map : Measure.map g (gaussianReal 0 1) = gaussianReal 0 1 := by
      have hcomp : g = (fun y => -y) ∘ f := rfl
      rw [hcomp, ← Measure.map_map continuous_neg.measurable hf.continuous.measurable, hmap,
        gaussianReal_map_neg, neg_zero]
    have hgx := eq_id_of_strictMono_map_gaussian hg_diff hg_mono hg_map x
    dsimp [g] at hgx
    linarith
