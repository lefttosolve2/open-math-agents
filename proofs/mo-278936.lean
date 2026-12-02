import OMAStatements.S_mo_278936
import Mathlib

namespace W231
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open OMA.S_mo_278936

lemma pos_ge (n : ℕ) (x : Fin n → ℝ) (j : ℕ) : -(∑ i, |x i|) ≤ position n x j := by
  unfold position
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact neg_abs_le _
  · simp

lemma pm_ge (n : ℕ) (x : Fin n → ℝ) : -(∑ i, |x i|) ≤ pathMinimum n x := by
  unfold pathMinimum
  exact Finset.le_inf' _ _ (fun j _ => pos_ge n x j)

lemma pm_le (n : ℕ) (x : Fin n → ℝ) : pathMinimum n x ≤ ∑ i, x i := by
  unfold pathMinimum
  refine (Finset.inf'_le _ (Finset.self_mem_range_succ n)).trans (le_of_eq ?_)
  unfold position
  exact Finset.sum_congr rfl (fun i _ => if_pos i.2)

lemma pm_le0 (n : ℕ) (x : Fin n → ℝ) : pathMinimum n x ≤ 0 := by
  unfold pathMinimum
  refine (Finset.inf'_le _ (Finset.mem_range.2 (Nat.succ_pos n))).trans (le_of_eq ?_)
  unfold position
  simp

lemma pos_cont (n j : ℕ) : Continuous (fun x : Fin n → ℝ => position n x j) := by
  unfold position
  refine continuous_finsetSum _ (fun i _ => ?_)
  by_cases h : (i : ℕ) < j
  · simp only [h, if_true]; exact continuous_apply i
  · simp only [h, if_false]; exact continuous_const

lemma pm_cont (n : ℕ) : Continuous (pathMinimum n) := by
  unfold pathMinimum
  exact Continuous.finset_inf'_apply _ (fun j _ => pos_cont n j)

lemma int_pm (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ => x) μ)
    (n : ℕ) : Integrable (pathMinimum n) (Measure.pi fun _ : Fin n => μ) := by
  have hg : Integrable (fun x : Fin n → ℝ => ∑ i, |x i|) (Measure.pi fun _ : Fin n => μ) :=
    integrable_finsetSum _ (fun i _ => integrable_comp_eval (μ := fun _ : Fin n => μ)
      (f := fun x : ℝ => |x|) hμ.abs)
  refine hg.mono' (pm_cont n).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨pm_ge n x, (pm_le0 n x).trans (Finset.sum_nonneg fun i _ => abs_nonneg _)⟩

lemma I_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ => x) μ)
    (n : ℕ) : ∫ x, pathMinimum n x ∂(Measure.pi fun _ : Fin n => μ) ≤ n * ∫ x, x ∂μ := by
  have hi : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => x i) (Measure.pi fun _ : Fin n => μ) :=
    fun i => integrable_comp_eval (μ := fun _ : Fin n => μ) (f := fun x : ℝ => x) hμ
  calc _ ≤ ∫ x, ∑ i, x i ∂(Measure.pi fun _ : Fin n => μ) :=
        integral_mono (int_pm μ hμ n) (integrable_finsetSum _ fun i _ => hi i) (pm_le n)
    _ = ∑ i : Fin n, ∫ x, x i ∂(Measure.pi fun _ : Fin n => μ) :=
        integral_finsetSum _ (fun i _ => hi i)
    _ = _ := by
      rw [Finset.sum_congr rfl (fun i _ => integral_eval (μ := fun _ : Fin n => μ) (i := i))]
      simp

lemma I_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ => x) μ)
    (n : ℕ) : -(n * ∫ x, |x| ∂μ) ≤ ∫ x, pathMinimum n x ∂(Measure.pi fun _ : Fin n => μ) := by
  have hi : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |x i|) (Measure.pi fun _ : Fin n => μ) :=
    fun i => integrable_comp_eval (μ := fun _ : Fin n => μ) (f := fun x : ℝ => |x|) hμ.abs
  calc -(n * ∫ x, |x| ∂μ) = ∫ x, -(∑ i, |x i|) ∂(Measure.pi fun _ : Fin n => μ) := by
        rw [integral_neg, integral_finsetSum _ (fun i _ => hi i)]
        rw [Finset.sum_congr rfl (fun i _ => integral_comp_eval (μ := fun _ : Fin n => μ) (i := i)
          (f := fun x : ℝ => |x|) hμ.abs.aestronglyMeasurable)]
        simp
    _ ≤ _ := integral_mono (integrable_finsetSum _ fun i _ => hi i).neg (int_pm μ hμ n) (pm_ge n)

lemma pois_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (Nat.factorial n) * n) (r : ℝ) := by
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h
  have h3 : HasSum (fun n : ℕ => Real.exp (-r) * r ^ (n + 1) / (Nat.factorial (n + 1)) * ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
    have e : (fun n : ℕ => Real.exp (-r) * r ^ (n + 1) / (Nat.factorial (n + 1)) * ((n + 1 : ℕ) : ℝ))
        = (fun i : ℕ => (r : ℝ) * (Real.exp (-r) * r ^ i / (Nat.factorial i))) := by
      funext n
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [e]; exact h
  have h2 := (hasSum_nat_add_iff (f := fun n : ℕ => Real.exp (-r) * r ^ n / (Nat.factorial n) * n) (g := (r : ℝ)) 1).mp h3
  simpa using h2

lemma em_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ => x) μ)
    (hm : (∫ x : ℝ, x ∂μ) < 0) (r : ℝ≥0) :
    expectedMinimum μ r ≤ (∫ x : ℝ, x ∂μ) * r := by
  set m := ∫ x : ℝ, x ∂μ
  set a := ∫ x : ℝ, |x| ∂μ
  set I : ℕ → ℝ := fun n => ∫ x, pathMinimum n x ∂(Measure.pi fun _ : Fin n => μ) with hI
  have hp : ∀ n : ℕ, 0 ≤ Real.exp (-r) * r ^ n / (Nat.factorial n) := fun n => by positivity
  have hsum : Summable (fun n : ℕ => Real.exp (-r) * r ^ n / (Nat.factorial n) * I n) := by
    refine Summable.of_norm_bounded ((pois_mean r).summable.mul_right a) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp n), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hp n)
    rw [abs_le]
    constructor
    · exact I_ge μ hμ n
    · exact (I_le μ hμ n).trans (by
        have : 0 ≤ a := integral_nonneg fun x => abs_nonneg x
        nlinarith [show (0:ℝ) ≤ n from n.cast_nonneg])
  have e : expectedMinimum μ r = ∑' n : ℕ, Real.exp (-r) * r ^ n / (Nat.factorial n) * I n := by
    unfold expectedMinimum
    rw [integral_poissonMeasure]
    rfl
  rw [e]
  have h2 := ((pois_mean r).mul_right m)
  calc _ ≤ ∑' n : ℕ, Real.exp (-r) * r ^ n / (Nat.factorial n) * n * m :=
        hsum.tsum_le_tsum (fun n => by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith [I_le μ hμ n]) (hp n))
          h2.summable
    _ = _ := by rw [h2.tsum_eq]; ring

end W231

open MeasureTheory ProbabilityTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_278936.main := by
  intro μ _ _ hμ hm k hk
  refine tendsto_atBot_mono (fun t => W231.em_le μ hμ hm (k * t)) ?_
  have : Tendsto (fun t : NNReal => ((k * t : NNReal) : ℝ)) atTop atTop := by
    rw [NNReal.tendsto_coe_atTop]
    exact tendsto_id.const_mul_atTop' hk
  exact this.const_mul_atTop_of_neg hm

