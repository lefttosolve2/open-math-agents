import OMAStatements.S_arxiv_2601_06715

open MeasureTheory ProbabilityTheory
open OMA.S_arxiv_2601_06715

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main := by
  intro d n hn t ht μ hμ x
  let K : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ gaussianKernel d t (y - x)
  let B : ℝ := (gaussianNormalizer d t)⁻¹
  let p : ℝ := ∫ y, K y ∂μ
  let ν : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ μ
  let S : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := ∑ i, fun sample ↦ K (sample i)
  let estimate : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun sample ↦ (n : ℝ)⁻¹ * S sample
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnormalizer : 0 < gaussianNormalizer d t := by
    unfold gaussianNormalizer
    exact Real.rpow_pos_of_pos (by positivity) _
  have hK : Measurable K := by
    unfold K gaussianKernel
    fun_prop
  have hbound (y : EuclideanSpace ℝ (Fin d)) : K y ∈ Set.Icc 0 B := by
    change 0 ≤ K y ∧ K y ≤ B
    unfold K B gaussianKernel
    refine ⟨div_nonneg (Real.exp_pos _).le hnormalizer.le, ?_⟩
    rw [← one_div]
    refine (div_le_div_iff_of_pos_right hnormalizer).2 ?_
    exact Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hK2 : MemLp K 2 μ := memLp_of_bounded (ae_of_all μ hbound) hK.aestronglyMeasurable 2
  have hmean : ∫ sample, estimate sample ∂ν = p := by
    have hcoord (i : Fin n) : Integrable (fun sample : Fin n → EuclideanSpace ℝ (Fin d) ↦
        K (sample i)) ν := integrable_comp_eval (hK2.integrable (by simp))
    simp only [estimate, integral_const_mul, S, Finset.sum_apply]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hcoord i)]
    have hmarginal (i : Fin n) : (∫ sample : Fin n → EuclideanSpace ℝ (Fin d), K (sample i) ∂ν) = p :=
      integral_comp_eval hK.aestronglyMeasurable
    simp only [hmarginal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
  have hestimate : Measurable estimate := by
    simp only [estimate, S, Finset.sum_apply]
    fun_prop
  have hvariance : variance K μ ≤ B * p := by
    have h := variance_le_sub_mul_sub (ae_of_all μ hbound) hK.aemeasurable
    change variance K μ ≤ (B - p) * (p - 0) at h
    calc
      variance K μ ≤ (B - p) * (p - 0) := h
      _ = B * p - p ^ 2 := by ring
      _ ≤ B * p := sub_le_self _ (sq_nonneg _)
  have hsum : variance S ν = (n : ℝ) * variance K μ := by
    change variance (∑ i : Fin n, fun sample ↦ K (sample i)) (Measure.pi fun _ ↦ μ) = _
    rw [variance_sum_pi (X := fun _ : Fin n ↦ K) (fun _ ↦ hK2)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hgoal : (∫ sample, (estimate sample - p) ^ 2 ∂ν) ≤
      p / ((n : ℝ) * gaussianNormalizer d t) := by
    calc
      _ = variance estimate ν := by rw [variance_eq_integral hestimate.aemeasurable, hmean]
      _ = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * variance K μ) := by
        rw [show estimate = (fun sample ↦ (n : ℝ)⁻¹ * S sample) from rfl, variance_const_mul, hsum]
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (B * p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvariance hnR.le) (sq_nonneg _)
      _ = _ := by
        dsimp only [B]
        field_simp [hnR.ne', hnormalizer.ne']
  simpa only [estimate, S, Finset.sum_apply] using hgoal
