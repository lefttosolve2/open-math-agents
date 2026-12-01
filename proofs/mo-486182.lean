import OMAStatements.S_mo_486182
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SoftmaxGaussian

private noncomputable def normal : Measure ℝ := gaussianReal 0 1

private instance : IsProbabilityMeasure normal := by
  unfold normal
  infer_instance

private noncomputable def samples (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => normal

private instance (n : ℕ) : IsProbabilityMeasure (samples n) := by
  unfold samples
  infer_instance

private noncomputable def tailScore {n : ℕ} (x : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, Real.exp (x * y i)

private theorem tailScore_nonneg {n : ℕ} (x : ℝ) (y : Fin n → ℝ) :
    0 ≤ tailScore x y :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

private theorem tailScore_integral (n : ℕ) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (tailScore x y) ∂samples n) =
      ENNReal.ofReal ((n : ℝ) * Real.exp (x ^ 2 / 2)) := by
  have he (i : Fin n) : MeasurePreserving (Function.eval i) (samples n) normal :=
    measurePreserving_eval (fun _ : Fin n => normal) i
  have hi (i : Fin n) : Integrable (fun y : Fin n → ℝ => Real.exp (x * y i)) (samples n) :=
    ((he i).integrable_comp (by fun_prop)).2 (integrable_exp_mul_gaussianReal x)
  have hS : Integrable (tailScore (n := n) x) (samples n) :=
    integrable_finsetSum _ fun i _ => hi i
  rw [← ofReal_integral_eq_lintegral_ofReal hS
    (Eventually.of_forall fun y => tailScore_nonneg x y)]
  unfold tailScore
  rw [integral_finsetSum _ fun i _ => hi i]
  have hm : (∫ z, Real.exp (x * z) ∂normal) = Real.exp (x ^ 2 / 2) := by
    change mgf id (gaussianReal 0 1) x = _
    simp [mgf_id_gaussianReal]
  congr 1
  calc
    (∑ i : Fin n, ∫ y, Real.exp (x * y i) ∂samples n) =
        ∑ _ : Fin n, Real.exp (x ^ 2 / 2) := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            _ = ∫ z, Real.exp (x * z) ∂normal := by
              rw [← (he i).map_eq, integral_map (he i).measurable.aemeasurable (by fun_prop)]
            _ = _ := hm
    _ = _ := by simp [nsmul_eq_mul]

private noncomputable def weight {n : ℕ} (p : ℝ × (Fin n → ℝ)) : ℝ :=
  Real.exp (p.1 ^ 2) / (Real.exp (p.1 ^ 2) + tailScore p.1 p.2)

private theorem weight_nonneg {n : ℕ} (p : ℝ × (Fin n → ℝ)) : 0 ≤ weight p :=
  div_nonneg (Real.exp_pos _).le (add_nonneg (Real.exp_pos _).le (tailScore_nonneg _ _))

private theorem weight_le_one {n : ℕ} (p : ℝ × (Fin n → ℝ)) : weight p ≤ 1 :=
  (div_le_one (add_pos_of_pos_of_nonneg (Real.exp_pos _) (tailScore_nonneg _ _))).2
    (le_add_of_nonneg_right (tailScore_nonneg _ _))

private noncomputable def scaled {n : ℕ} (p : ℝ × (Fin n → ℝ)) : ℝ :=
  p.1 ^ 2 * (((n : ℝ) + 1) * weight p) ^ 2

private theorem measurable_scaled (n : ℕ) : Measurable (scaled (n := n)) := by
  unfold scaled weight tailScore
  fun_prop

private theorem integrable_scaled (n : ℕ) : Integrable (scaled (n := n)) (normal.prod (samples n)) := by
  have h : Integrable (fun x : ℝ => x ^ 2) normal :=
    integrable_pow_of_mem_interior_integrableExpSet
      (X := fun x : ℝ => x) (by simp [normal]) 2
  have hfst : MeasurePreserving (Prod.fst : ℝ × (Fin n → ℝ) → ℝ)
      (normal.prod (samples n)) normal := measurePreserving_fst
  have hm := (hfst.integrable_comp h.aestronglyMeasurable).2 h
  refine (hm.mul_const (((n : ℝ) + 1) ^ 2)).mono' (measurable_scaled n).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  have hw : ((n : ℝ) + 1) * weight p ≤ (n : ℝ) + 1 :=
    mul_le_of_le_one_right hn (weight_le_one p)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold scaled; positivity), scaled]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hn (weight_nonneg p)) hw _) (sq_nonneg p.1)

private noncomputable def decay (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

private theorem decay_pos (x : ℝ) : 0 < decay x := Real.exp_pos _

private noncomputable def lower (n : ℕ) (x : ℝ) : ℝ :=
  (x ^ 2 / 2) * (1 / (((n : ℝ) + 1)⁻¹ + 2 * decay x)) ^ 2

private theorem conditional_lower (n : ℕ) (x : ℝ) :
    ENNReal.ofReal (lower n x) ≤ ∫⁻ y, ENNReal.ofReal (scaled (x, y)) ∂samples n := by
  let k : ℝ := (n : ℝ) + 1
  let a : ℝ := k * Real.exp (x ^ 2 / 2)
  have hk : 0 < k := by dsimp [k]; positivity
  have ha : 0 < a := mul_pos hk (Real.exp_pos _)
  let S : (Fin n → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (tailScore x y)
  have hS : Measurable S := by dsimp [S, tailScore]; fun_prop
  let bad : Set (Fin n → ℝ) := {y | ENNReal.ofReal (2 * a) ≤ S y}
  have hb : MeasurableSet bad := measurableSet_le measurable_const hS
  have ha2 : 0 < 2 * a := by positivity
  have hm : samples n bad ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    calc
      samples n bad ≤ (∫⁻ y, S y ∂samples n) / ENNReal.ofReal (2 * a) :=
        meas_ge_le_lintegral_div hS.aemeasurable
          (ENNReal.ofReal_ne_zero_iff.2 ha2) ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal a / ENNReal.ofReal (2 * a) := by
        dsimp [S]
        rw [tailScore_integral]
        gcongr
        dsimp [a, k]
        gcongr
        linarith
      _ = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_div_of_pos ha2]
        congr 1
        field_simp
  have hg : ENNReal.ofReal (1 / 2 : ℝ) ≤ samples n badᶜ := by
    rw [measure_compl hb (measure_ne_top _ _), measure_univ]
    calc
      _ = 1 - ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
      _ ≤ _ := tsub_le_tsub_left hm _
  let b : ℝ := x ^ 2 * (1 / (k⁻¹ + 2 * decay x)) ^ 2
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hpoint (y : Fin n → ℝ) (hy : y ∈ badᶜ) : b ≤ scaled (x, y) := by
    have hs : tailScore x y ≤ 2 * a := by
      apply le_of_lt
      exact (ENNReal.ofReal_lt_ofReal_iff ha2).1 (lt_of_not_ge hy)
    have he : 0 < Real.exp (x ^ 2) := Real.exp_pos _
    have hden : 0 < Real.exp (x ^ 2) + tailScore x y :=
      add_pos_of_pos_of_nonneg he (tailScore_nonneg _ _)
    have hdec : Real.exp (x ^ 2) * decay x = Real.exp (x ^ 2 / 2) := by
      rw [decay, ← Real.exp_add]
      congr 1
      ring
    have hdpos : 0 < k⁻¹ + 2 * decay x :=
      add_pos_of_nonneg_of_pos (inv_nonneg.mpr hk.le) (mul_pos (by norm_num) (decay_pos x))
    have hw : 1 / (k⁻¹ + 2 * decay x) ≤ k * weight (x, y) := by
      change 1 / (k⁻¹ + 2 * decay x) ≤ k *
        (Real.exp (x ^ 2) / (Real.exp (x ^ 2) + tailScore x y))
      rw [← mul_div_assoc, le_div_iff₀ hden, div_mul_eq_mul_div,
        div_le_iff₀ hdpos]
      calc
        _ ≤ Real.exp (x ^ 2) + 2 * a := by linarith
        _ = _ := by
          dsimp [a]
          rw [← hdec]
          field_simp
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg zero_le_one hdpos.le) hw _) (sq_nonneg x)
  calc
    ENNReal.ofReal (lower n x) = ENNReal.ofReal b * ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_mul hb0]
      congr 1
      dsimp [lower, b, k]
      ring
    _ ≤ ENNReal.ofReal b * samples n badᶜ := by gcongr
    _ = ∫⁻ y, badᶜ.indicator (fun _ => ENNReal.ofReal b) y ∂samples n :=
      (lintegral_indicator_const hb.compl _).symm
    _ ≤ _ := lintegral_mono fun y => by
      by_cases hy : y ∈ badᶜ
      · rw [Set.indicator_of_mem hy]
        exact ENNReal.ofReal_le_ofReal (hpoint y hy)
      · simp [Set.indicator_of_notMem hy]

private noncomputable def split (n : ℕ) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) :
    ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 (fun i => x i 0)

private theorem split_preserving (n : ℕ) :
    MeasurePreserving (split n)
      (Measure.pi (fun _ : Fin (n + 1) => multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (normal.prod (samples n)) := by
  let μ := multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have he : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0) μ normal := by
    simpa [μ, normal] using
      (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 1))) (i := 0)
        (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).posSemidef)
  let (_ : Fin (n + 1)) : SigmaFinite (μ.map (fun x : EuclideanSpace ℝ (Fin 1) => x 0)) := by
    rw [he.map_eq]
    infer_instance
  have hp : MeasurePreserving (fun (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) i => x i 0)
      (Measure.pi fun _ => μ) (samples (n + 1)) := by
    refine ⟨measurable_pi_lambda _ (fun i => he.measurable.comp (measurable_pi_apply i)), ?_⟩
    rw [Measure.pi_map_pi (fun _ => he.measurable.aemeasurable)]
    simp only [he.map_eq, samples]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => normal) 0).comp hp

private theorem scaled_split (n : ℕ) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) :
    scaled (split n x) =
      ((n : ℝ) + 1) ^ 2 *
        OMA.S_mo_486182.softmaxSq (1 : Matrix (Fin 1) (Fin 1) ℝ) x := by
  simp [scaled, split, weight, tailScore, OMA.S_mo_486182.softmaxSq,
    MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.tail,
    Fin.sum_univ_succ, pow_two]
  ring

private noncomputable def limit (x : ℝ) : ℝ := x ^ 2 * Real.exp (x ^ 2) / 8

private theorem lower_tendsto (x : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (lower n x)) atTop (𝓝 (ENNReal.ofReal (limit x))) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ((↑(n + 1) : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hpos : 0 < 2 * decay x := mul_pos (by norm_num) (decay_pos x)
  have hd : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ + 2 * decay x) atTop (𝓝 (2 * decay x)) := by
    simpa only [zero_add] using hinv.add tendsto_const_nhds
  have hL : Tendsto (fun n => lower n x) atTop
      (𝓝 ((x ^ 2 / 2) * (1 / (2 * decay x)) ^ 2)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.div hd hpos.ne').pow 2)
  have hexp : Real.exp (x ^ 2 / 2) ^ 2 = Real.exp (x ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have heq : (x ^ 2 / 2) * (1 / (2 * decay x)) ^ 2 = limit x := by
    rw [decay, neg_div, Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul, one_div,
      mul_pow, hexp, limit]
    ring
  rw [heq] at hL
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL

private theorem limit_integral :
    (∫⁻ x, ENNReal.ofReal (limit x) ∂normal) = ∞ := by
  rw [normal, gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (by unfold limit; fun_prop)]
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ / 8
  have hc : 0 < c := by dsimp [c]; positivity
  refine top_unique ?_
  calc
    ∞ = ∫⁻ _ in Set.Ici (1 : ℝ), ENNReal.ofReal c := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ici,
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 hc)]
    _ ≤ ∫⁻ x in Set.Ici (1 : ℝ),
        (gaussianPDF 0 1 * fun x => ENNReal.ofReal (limit x)) x := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (1 : ℝ)))] with x hx
      change 1 ≤ x at hx
      change ENNReal.ofReal c ≤ gaussianPDF 0 1 x * ENNReal.ofReal (limit x)
      rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      apply ENNReal.ofReal_le_ofReal
      have hsq : 1 ≤ x ^ 2 := by nlinarith
      have hexp : 1 ≤ Real.exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
      have hproduct : 1 ≤ x ^ 2 * Real.exp (x ^ 2 / 2) := by
        simpa using mul_le_mul hsq hexp (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg x)
      have hform : gaussianPDFReal 0 1 x * limit x =
          c * (x ^ 2 * Real.exp (x ^ 2 / 2)) := by
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, limit, c]
        have hcancel : Real.exp (-(x ^ 2) / 2) * Real.exp (x ^ 2) =
            Real.exp (x ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          _ = (Real.sqrt (2 * Real.pi))⁻¹ / 8 * x ^ 2 *
              (Real.exp (-(x ^ 2) / 2) * Real.exp (x ^ 2)) := by ring
          _ = _ := by rw [hcancel]; ring
      rw [hform]
      simpa using mul_le_mul_of_nonneg_left hproduct hc.le
    _ ≤ ∫⁻ x, (gaussianPDF 0 1 * fun x => ENNReal.ofReal (limit x)) x := by
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (μ := volume) (f := gaussianPDF 0 1 * fun x => ENNReal.ofReal (limit x))
          (Set.subset_univ (Set.Ici (1 : ℝ))))

end SoftmaxGaussian

open SoftmaxGaussian in
theorem OMA.solution : type_of% @OMA.S_mo_486182.main := by
  intro h
  obtain ⟨C, hC⟩ := h 1 (by decide) 1 1 Matrix.PosDef.one
  have hb (n : ℕ) : (∫⁻ x, ENNReal.ofReal (lower n x) ∂normal) ≤ ENNReal.ofReal C := by
    have hmp := split_preserving n
    have hmeas : Measurable (fun p => ENNReal.ofReal (scaled (n := n) p)) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_scaled n)
    have hi := (hmp.integrable_comp (measurable_scaled n).aestronglyMeasurable).2 (integrable_scaled n)
    calc
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (scaled (x, y)) ∂samples n ∂normal :=
        lintegral_mono (conditional_lower n)
      _ = ∫⁻ p, ENNReal.ofReal (scaled p) ∂normal.prod (samples n) :=
        (lintegral_prod _ hmeas.aemeasurable).symm
      _ = ∫⁻ x, ENNReal.ofReal (scaled (split n x)) ∂_ := (hmp.lintegral_comp hmeas).symm
      _ = ENNReal.ofReal (∫ x, scaled (split n x) ∂_) :=
        (ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun x => by change 0 ≤ scaled (split n x); unfold scaled; positivity)).symm
      _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        simp_rw [scaled_split, integral_const_mul]
        have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
        exact (le_div_iff₀' hp).1 (hC n)
  have hFatou := lintegral_liminf_le (μ := normal) (u := atTop)
    (f := fun n x => ENNReal.ofReal (lower n x)) (fun n => by
      unfold lower decay
      fun_prop)
  simp_rw [(lower_tendsto _).liminf_eq] at hFatou
  exact ENNReal.ofReal_ne_top (top_unique
    (limit_integral ▸ hFatou.trans (liminf_le_of_frequently_le (Frequently.of_forall hb))))

