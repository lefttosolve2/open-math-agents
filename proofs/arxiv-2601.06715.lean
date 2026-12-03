import OMAStatements.S_arxiv_2601_06715
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2601_06715

private lemma kernel_bounds (d : ℕ) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianKernel d t z ∧ gaussianKernel d t z ≤ (gaussianNormalizer d t)⁻¹ := by
  have h : 0 < gaussianNormalizer d t := by unfold gaussianNormalizer; positivity
  unfold gaussianKernel
  constructor
  · positivity
  · rw [← one_div]; apply div_le_div_of_nonneg_right _ h.le
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main := by
  intro d n hn t ht μ inst x
  let f := fun y => gaussianKernel d t (y - x)
  let P := Measure.pi fun _ : Fin n => μ
  let X := fun (i : Fin n) (s : Fin n → EuclideanSpace ℝ (Fin d)) => f (s i)
  have hf : Continuous f := by unfold f gaussianKernel; fun_prop
  have hf2 : MemLp f 2 μ := memLp_of_bounded (Filter.Eventually.of_forall fun y => kernel_bounds d ht (y-x)) hf.aestronglyMeasurable 2  
  have hp (i : Fin n) : MeasurePreserving (fun s : Fin n → EuclideanSpace ℝ (Fin d) => s i) P μ := measurePreserving_eval _ _
  have hX (i) : MemLp (X i) 2 P := hf2.comp_measurePreserving (hp i)
  have hi : iIndepFun X P := iIndepFun_pi (fun _ => hf.aemeasurable)
  have hv := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hX i) (fun i _ j _ hij => hi.indepFun hij)
  have hd (i) : IdentDistrib (X i) f P μ := by
    constructor
    · exact (hX i).aemeasurable
    · exact hf.aemeasurable
    · change Measure.map (f ∘ Function.eval i) P = _
      rw [← Measure.map_map hf.measurable (hp i).measurable, (hp i).map_eq]
  have he (i) : ∫ s, X i s ∂P = ∫ y, f y ∂μ := (hd i).integral_eq
  have hvf : variance f μ ≤ (∫ y, f y ∂μ) / gaussianNormalizer d t := by
    rw [variance_eq_sub hf2]
    apply le_trans (sub_le_self _ (sq_nonneg _))
    rw [div_eq_mul_inv, ← integral_mul_const]
    apply integral_mono hf2.integrable_sq ((hf2.integrable (by norm_num)).mul_const _)
    intro y
    simpa [sq] using mul_le_mul_of_nonneg_left (kernel_bounds d ht (y-x)).2 (kernel_bounds d ht (y-x)).1
  let S := fun s => ∑ i, X i s
  have hS : MemLp S 2 P := memLp_finsetSum _ (fun i _ => hX i)
  have eS : ∫ s, S s ∂P = n * ∫ y, f y ∂μ := by simp [S, integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num)), he]
  have vS : variance S P = n * variance f μ := by
    have hs : S = ∑ i, X i := by funext s; simp [S, Finset.sum_apply]
    rw [hs, hv]; simp [fun i => (hd i).variance_eq]
  have N : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (∫ s, ((n : ℝ)⁻¹ * S s - ∫ y, f y ∂μ)^2 ∂P) ≤ _
  have eqn (s) : ((n : ℝ)⁻¹ * S s - ∫ y, f y ∂μ)^2 = (n : ℝ)⁻¹^2 * (S s - ∫ s, S s ∂P)^2 := by rw [eS]; field_simp <;> ring
  simp_rw [eqn, integral_const_mul, ← variance_eq_integral hS.aemeasurable, vS]
  change _ ≤ (∫ y, f y ∂μ) / _
  calc
    _ = (n : ℝ)⁻¹ * variance f μ := by field_simp <;> ring
    _ ≤ (n : ℝ)⁻¹ * ((∫ y, f y ∂μ) / gaussianNormalizer d t) := mul_le_mul_of_nonneg_left hvf (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
