import OMAStatements.S_mo_278936

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OMA.P278936
open OMA.S_mo_278936

lemma pathMin_le_sum (n : ℕ) (x : Fin n → ℝ) : pathMinimum n x ≤ ∑ i, x i := by
  have h := Finset.inf'_le (position n x) (Finset.self_mem_range_succ n)
  refine h.trans (le_of_eq ?_)
  simp [position]

lemma pathMin_le_zero (n : ℕ) (x : Fin n → ℝ) : pathMinimum n x ≤ 0 := by
  have h := Finset.inf'_le (position n x) (Finset.mem_range.2 (Nat.succ_pos n))
  refine h.trans (le_of_eq ?_)
  simp [position]

lemma neg_abs_le_pathMin (n : ℕ) (x : Fin n → ℝ) : -∑ i, |x i| ≤ pathMinimum n x := by
  unfold pathMinimum
  refine Finset.le_inf' _ _ fun j _ => ?_
  unfold position
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact neg_abs_le _
  · simp

lemma abs_pathMin_le (n : ℕ) (x : Fin n → ℝ) : |pathMinimum n x| ≤ ∑ i, |x i| := by
  rw [abs_le]
  exact ⟨neg_abs_le_pathMin n x, (pathMin_le_zero n x).trans (by positivity)⟩

lemma continuous_pathMin (n : ℕ) : Continuous (pathMinimum n) := by
  unfold pathMinimum
  refine Continuous.finset_inf'_apply _ fun j _ => ?_
  unfold position
  refine continuous_finset_sum _ fun i _ => ?_
  exact Continuous.if_const _ (continuous_apply i) continuous_const

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma int_eval (f : ℝ → ℝ) (hf : Integrable f μ) (n : ℕ) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ => f (x i)) (Measure.pi fun _ => μ) :=
  integrable_comp_eval (μ := fun _ : Fin n => μ) (i := i) hf

lemma integral_eval (f : ℝ → ℝ) (hf : AEStronglyMeasurable f μ) (n : ℕ) (i : Fin n) :
    ∫ x : Fin n → ℝ, f (x i) ∂(Measure.pi fun _ => μ) = ∫ x, f x ∂μ :=
  integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) hf

lemma integrable_abs_sum (hμ : Integrable (fun x : ℝ => x) μ) (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => ∑ i, |x i|) (Measure.pi fun _ => μ) :=
  integrable_finsetSum _ fun i _ => int_eval μ (fun x : ℝ => |x|) hμ.abs n i

lemma integrable_sum (hμ : Integrable (fun x : ℝ => x) μ) (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => ∑ i, x i) (Measure.pi fun _ => μ) :=
  integrable_finsetSum _ fun i _ => int_eval μ (fun x : ℝ => x) hμ n i

lemma integrable_pathMin (hμ : Integrable (fun x : ℝ => x) μ) (n : ℕ) :
    Integrable (pathMinimum n) (Measure.pi fun _ => μ) := by
  refine Integrable.mono' (integrable_abs_sum μ hμ n)
    (continuous_pathMin n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_pathMin_le n x

lemma inner_le (hμ : Integrable (fun x : ℝ => x) μ) (n : ℕ) :
    ∫ x, pathMinimum n x ∂(Measure.pi fun _ => μ) ≤ n * ∫ x : ℝ, x ∂μ := by
  have hs : ∫ x : Fin n → ℝ, ∑ i, x i ∂(Measure.pi fun _ => μ) = n * ∫ x : ℝ, x ∂μ := by
    rw [integral_finsetSum _ fun i _ => int_eval μ (fun x : ℝ => x) hμ n i]
    simp only [integral_eval μ (fun x : ℝ => x) aestronglyMeasurable_id n]
    simp
  rw [← hs]
  exact integral_mono (integrable_pathMin μ hμ n) (integrable_sum μ hμ n) (pathMin_le_sum n)

lemma abs_inner_le (hμ : Integrable (fun x : ℝ => x) μ) (n : ℕ) :
    ‖∫ x, pathMinimum n x ∂(Measure.pi fun _ => μ)‖ ≤ n * ∫ x : ℝ, |x| ∂μ := by
  have hs : ∫ x : Fin n → ℝ, ∑ i, |x i| ∂(Measure.pi fun _ => μ) = n * ∫ x : ℝ, |x| ∂μ := by
    rw [integral_finsetSum _ fun i _ => int_eval μ (fun x : ℝ => |x|) hμ.abs n i]
    simp only [integral_eval μ (fun x : ℝ => |x|) continuous_abs.aestronglyMeasurable n]
    simp
  rw [← hs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (integrable_pathMin μ hμ n).norm (integrable_abs_sum μ hμ n) fun x => ?_
  simpa [Real.norm_eq_abs] using abs_pathMin_le n x

lemma hasSum_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ)) r := by
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h
  have e : (fun n : ℕ => (r : ℝ) * (Real.exp (-r) * (r : ℝ) ^ n / (n.factorial : ℝ))) =
      fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) *
        ((n + 1 : ℕ) : ℝ) := by
    funext n
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [e] at h
  have h0 : Real.exp (-r) * (r : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) * ((0 : ℕ) : ℝ) = 0 := by
    simp
  refine (hasSum_nat_add_iff' 1).mp ?_
  rw [Finset.sum_range_one, h0, sub_zero]
  exact h

lemma integrable_natCast_poisson (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa [Real.norm_eq_abs] using (hasSum_mean r).summable

lemma integral_natCast_poisson (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂(poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  simpa [smul_eq_mul] using (hasSum_mean r).tsum_eq

lemma key (hμ : Integrable (fun x : ℝ => x) μ) (r : ℝ≥0) :
    expectedMinimum μ r ≤ (∫ x : ℝ, x ∂μ) * r := by
  unfold expectedMinimum
  have hI : Integrable (fun n : ℕ => ∫ x, pathMinimum n x ∂(Measure.pi fun _ => μ))
      (poissonMeasure r) :=
    Integrable.mono' ((integrable_natCast_poisson r).mul_const (∫ x : ℝ, |x| ∂μ))
      (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun n => abs_inner_le μ hμ n)
  calc _ ≤ ∫ n : ℕ, (n : ℝ) * ∫ x : ℝ, x ∂μ ∂(poissonMeasure r) :=
        integral_mono hI ((integrable_natCast_poisson r).mul_const _) fun n => inner_le μ hμ n
    _ = _ := by rw [integral_mul_const, integral_natCast_poisson]; ring

end OMA.P278936

open OMA.P278936 in
theorem OMA.solution : type_of% @OMA.S_mo_278936.main := by
  intro μ _ _ hμ hm k hk
  refine tendsto_atBot_mono (fun t => key μ hμ (k * t)) ?_
  have h1 : Tendsto (fun t : ℝ≥0 => ((t : ℝ≥0) : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.2 tendsto_id
  have h2 : Tendsto (fun t : ℝ≥0 => (((k * t : ℝ≥0)) : ℝ)) atTop atTop := by
    simpa only [NNReal.coe_mul] using h1.const_mul_atTop (by exact_mod_cast hk : (0 : ℝ) < k)
  exact h2.const_mul_atTop_of_neg hm
