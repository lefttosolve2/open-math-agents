import OMAStatements.S_arxiv_2601_06715
import Mathlib

open MeasureTheory ProbabilityTheory

open OMA.S_arxiv_2601_06715

theorem OMA.aux_var_2601 {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (K : E → ℝ) (hK : Measurable K) (c : ℝ)
    (h0 : ∀ y, 0 ≤ K y) (h1 : ∀ y, K y ≤ c) :
    ∫ s : Fin n → E, ((n : ℝ)⁻¹ * ∑ i, K (s i) - ∫ y, K y ∂μ) ^ 2
      ∂(Measure.pi fun _ : Fin n => μ) ≤ (∫ y, K y ∂μ) * c / n := by
  have hbound : ∀ y, ‖K y‖ ≤ c := by
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]
    exact h1 y
  have hL2 : MemLp K 2 μ :=
    MemLp.of_bound hK.aestronglyMeasurable c (Filter.Eventually.of_forall hbound)
  have hint : Integrable K μ := hL2.integrable one_le_two
  have hmp : ∀ i : Fin n, MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Fin n => μ) μ :=
    fun i => measurePreserving_eval (fun _ : Fin n => μ) i
  have hXL2 : ∀ i : Fin n, MemLp (fun s : Fin n → E => K (s i)) 2
      (Measure.pi fun _ : Fin n => μ) :=
    fun i => hL2.comp_measurePreserving (hmp i)
  have hXint : ∀ i : Fin n, Integrable (fun s : Fin n → E => K (s i))
      (Measure.pi fun _ : Fin n => μ) :=
    fun i => (hXL2 i).integrable one_le_two
  have hXE : ∀ i : Fin n, ∫ s : Fin n → E, K (s i) ∂(Measure.pi fun _ : Fin n => μ) =
      ∫ y, K y ∂μ := by
    intro i
    have h := integral_map (μ := Measure.pi fun _ : Fin n => μ) (φ := Function.eval i)
      (measurable_pi_apply i).aemeasurable (f := K) hK.aestronglyMeasurable
    rw [(hmp i).map_eq] at h
    exact h.symm
  have hXvar : ∀ i : Fin n, variance (fun s : Fin n → E => K (s i))
      (Measure.pi fun _ : Fin n => μ) = variance K μ :=
    fun i => (hmp i).variance_fun_comp hK.aemeasurable
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hE : ∫ s : Fin n → E, (n : ℝ)⁻¹ * ∑ i, K (s i) ∂(Measure.pi fun _ : Fin n => μ) =
      ∫ y, K y ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hXint i)]
    simp only [hXE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hnne, one_mul]
  have hSint : Integrable (fun s : Fin n → E => (n : ℝ)⁻¹ * ∑ i, K (s i))
      (Measure.pi fun _ : Fin n => μ) :=
    (integrable_finsetSum _ (fun i _ => hXint i)).const_mul _
  have hvar_eq : ∫ s : Fin n → E, ((n : ℝ)⁻¹ * ∑ i, K (s i) - ∫ y, K y ∂μ) ^ 2
      ∂(Measure.pi fun _ : Fin n => μ) =
      variance (fun s : Fin n → E => (n : ℝ)⁻¹ * ∑ i, K (s i))
        (Measure.pi fun _ : Fin n => μ) := by
    have hv := variance_eq_integral hSint.aestronglyMeasurable.aemeasurable
    rw [hv]
    simp only [hE]
  have hindep : iIndepFun (fun (i : Fin n) (s : Fin n → E) => K (s i))
      (Measure.pi fun _ : Fin n => μ) :=
    iIndepFun_pi (X := fun _ : Fin n => K) (μ := fun _ : Fin n => μ)
      (fun _ => hK.aemeasurable)
  have hvs : variance (∑ i : Fin n, fun s : Fin n → E => K (s i))
      (Measure.pi fun _ : Fin n => μ) =
      ∑ i : Fin n, variance (fun s : Fin n → E => K (s i)) (Measure.pi fun _ : Fin n => μ) :=
    IndepFun.variance_sum (fun i _ => hXL2 i) (fun i _ j _ hij => hindep.indepFun hij)
  have hfun : (fun s : Fin n → E => (n : ℝ)⁻¹ * ∑ i, K (s i)) =
      fun s => (n : ℝ)⁻¹ * (∑ i : Fin n, fun s : Fin n → E => K (s i)) s := by
    funext s
    simp only [Finset.sum_apply]
  have hvar : variance (fun s : Fin n → E => (n : ℝ)⁻¹ * ∑ i, K (s i))
      (Measure.pi fun _ : Fin n => μ) = (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * variance K μ) := by
    rw [hfun, variance_const_mul, hvs]
    simp only [hXvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvarK : variance K μ ≤ (∫ y, K y ∂μ) * c := by
    have h2 : variance K μ ≤ ∫ y, (K ^ 2) y ∂μ :=
      variance_le_expectation_sq hK.aestronglyMeasurable
    have h3 : ∫ y, (K ^ 2) y ∂μ ≤ ∫ y, K y * c ∂μ := by
      apply integral_mono
      · exact hL2.integrable_sq
      · exact hint.mul_const c
      · intro y
        show (K ^ 2) y ≤ K y * c
        rw [Pi.pow_apply, sq]
        exact mul_le_mul_of_nonneg_left (h1 y) (h0 y)
    rw [integral_mul_const] at h3
    exact h2.trans h3
  rw [hvar_eq, hvar]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * variance K μ) = variance K μ / n := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right hvarK hn'.le

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main := by
  intro d n hn t ht μ _ x p estimate
  have hZ : 0 < gaussianNormalizer d t := by
    unfold gaussianNormalizer
    exact Real.rpow_pos_of_pos (by positivity) _
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) => gaussianKernel d t (y - x)) := by
    unfold gaussianKernel
    fun_prop
  have h0 : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ gaussianKernel d t (y - x) := by
    intro y
    unfold gaussianKernel
    exact div_nonneg (Real.exp_pos _).le hZ.le
  have h1 : ∀ y : EuclideanSpace ℝ (Fin d),
      gaussianKernel d t (y - x) ≤ 1 / gaussianNormalizer d t := by
    intro y
    unfold gaussianKernel
    apply div_le_div_of_nonneg_right _ hZ.le
    rw [Real.exp_le_one_iff]
    have h : 0 ≤ ‖y - x‖ ^ 2 / (2 * t) := by positivity
    rw [neg_div]
    linarith
  have key := OMA.aux_var_2601 μ n hn (fun y : EuclideanSpace ℝ (Fin d) => gaussianKernel d t (y - x))
    hcont.measurable (1 / gaussianNormalizer d t) h0 h1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : p * (1 / gaussianNormalizer d t) / n = p / ((n : ℝ) * gaussianNormalizer d t) := by
    field_simp
  exact key.trans_eq e
