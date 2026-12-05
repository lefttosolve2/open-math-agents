import OMAStatements.S_mo_23404
import Mathlib

namespace OMA.S_mo_23404

open MeasureTheory Set
open scoped ENNReal

lemma unif_integral (g : ℝ → ℝ) : ∫ x, g x ∂uniform = (1 / 2) * ∫ x in (-1 : ℝ)..1, g x := by
  rw [uniform, integral_smul_measure, intervalIntegral.integral_of_le (by norm_num)]
  simp

lemma unif_integrable (g : ℝ → ℝ) (hg : Continuous g) : Integrable g uniform := by
  unfold uniform
  refine Integrable.smul_measure ?_ (by simp)
  exact (hg.continuousOn.integrableOn_Icc (a := -1) (b := 1)).mono_set Ioc_subset_Icc_self

lemma comp_facts {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (V : Ω → ℝ)
    (hV : MeasurePreserving V μ uniform) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun w => g (V w)) μ ∧ ∫ w, g (V w) ∂μ = ∫ x, g x ∂uniform := by
  have hmap := hV.map_eq
  have hint := unif_integrable g hg
  rw [← hmap] at hint
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hV.measurable.aemeasurable).mp hint, ?_⟩
  rw [← hmap, integral_map hV.measurable.aemeasurable hg.aestronglyMeasurable]

lemma int_lin (t : ℝ) : ∫ x, t * (t - x) ∂uniform = t ^ 2 := by
  rw [unif_integral]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num; ring

lemma int_sq (t : ℝ) : ∫ x, (t - x) ^ 2 ∂uniform = t ^ 2 + 1 / 3 := by
  rw [unif_integral]
  have : (fun x : ℝ => (t - x) ^ 2) = fun x => t ^ 2 - 2 * t * x + x ^ 2 := by funext x; ring
  rw [this, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num; ring

lemma norm_formula {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ) (u : Fin m → ℝ) :
    ‖differences known target u‖ =
      Real.sqrt (∑ j, known j ^ 2 + ∑ i, (target i - u i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [differences, Fintype.sum_sum_type, sq_abs]

lemma inner_formula {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ) (u : Fin m → ℝ) :
    inner ℝ (differences known target 0) (differences known target u) =
      ∑ j, known j ^ 2 + ∑ i, target i * (target i - u i) := by
  simp [differences, PiLp.inner_apply, Fintype.sum_sum_type, sq]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end OMA.S_mo_23404

open MeasureTheory Set OMA.S_mo_23404 in
theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by
  intro Ω _ μ _ k m known target U hU
  set K := ∑ j, known j ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hd0 : ‖differences known target 0‖ ^ 2 = K + ∑ i, target i ^ 2 := by
    rw [norm_formula, Real.sq_sqrt (add_nonneg hK0 (Finset.sum_nonneg fun i _ => sq_nonneg _))]
    simp
  set N2 : Ω → ℝ := fun w => K + ∑ i, (target i - U w i) ^ 2 with hN2
  have hN2nn : ∀ w, 0 ≤ N2 w := fun w => add_nonneg hK0 (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hX : ∀ w, ‖differences known target (U w)‖ = Real.sqrt (N2 w) := fun w => norm_formula _ _ _
  simp only [hX]
  have hsq : ∀ i, Integrable (fun w => (target i - U w i) ^ 2) μ ∧
      ∫ w, (target i - U w i) ^ 2 ∂μ = target i ^ 2 + 1 / 3 := by
    intro i
    obtain ⟨h1, h2⟩ := comp_facts μ (fun w => U w i) (hU i) (fun x => (target i - x) ^ 2) (by fun_prop)
    exact ⟨h1, by rw [h2, int_sq]⟩
  have hlin : ∀ i, Integrable (fun w => target i * (target i - U w i)) μ ∧
      ∫ w, target i * (target i - U w i) ∂μ = target i ^ 2 := by
    intro i
    obtain ⟨h1, h2⟩ := comp_facts μ (fun w => U w i) (hU i) (fun x => target i * (target i - x))
      (by fun_prop)
    exact ⟨h1, by rw [h2, int_lin]⟩
  have hN2int : Integrable N2 μ :=
    (integrable_const K).add (integrable_finset_sum _ fun i _ => (hsq i).1)
  have hN2val : ∫ w, N2 w ∂μ = ‖differences known target 0‖ ^ 2 + (m : ℝ) / 3 := by
    rw [hN2, integral_add (integrable_const K) (integrable_finset_sum _ fun i _ => (hsq i).1),
      integral_finset_sum _ fun i _ => (hsq i).1, integral_const, hd0]
    simp only [fun i => (hsq i).2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hmeasN2 : AEStronglyMeasurable N2 μ := hN2int.aestronglyMeasurable
  have hsqrt_int : Integrable (fun w => Real.sqrt (N2 w)) μ := by
    refine Integrable.mono' (hN2int.add (integrable_const 1)) (Real.continuous_sqrt.comp_aestronglyMeasurable hmeasN2) ?_
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    show Real.sqrt (N2 w) ≤ N2 w + 1
    rw [Real.sqrt_le_iff]
    constructor
    · linarith [hN2nn w]
    · nlinarith [hN2nn w]
  constructor
  · -- lower bound
    set P : Ω → ℝ := fun w => K + ∑ i, target i * (target i - U w i) with hP
    have hPint : Integrable P μ :=
      (integrable_const K).add (integrable_finset_sum _ fun i _ => (hlin i).1)
    have hPval : ∫ w, P w ∂μ = ‖differences known target 0‖ ^ 2 := by
      rw [hP, integral_add (integrable_const K) (integrable_finset_sum _ fun i _ => (hlin i).1),
        integral_finset_sum _ fun i _ => (hlin i).1, integral_const, hd0]
      simp only [fun i => (hlin i).2, probReal_univ, smul_eq_mul, one_mul]
    have hPle : ∀ w, P w ≤ ‖differences known target 0‖ * Real.sqrt (N2 w) := by
      intro w
      have := real_inner_le_norm (differences known target 0) (differences known target (U w))
      rw [inner_formula, hX] at this
      exact this
    have hmono : ∫ w, P w ∂μ ≤ ‖differences known target 0‖ * ∫ w, Real.sqrt (N2 w) ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hPint (hsqrt_int.const_mul _) hPle
    rw [hPval] at hmono
    have hI0 : 0 ≤ ∫ w, Real.sqrt (N2 w) ∂μ := integral_nonneg fun w => Real.sqrt_nonneg _
    rcases eq_or_lt_of_le (norm_nonneg (differences known target 0)) with h0 | hpos
    · rw [← h0]; exact hI0
    · nlinarith
  · -- upper bound
    set S := ‖differences known target 0‖ ^ 2 + (m : ℝ) / 3 with hS
    have hS0 : 0 ≤ S := by positivity
    have amgm : ∀ c : ℝ, 0 < c → ∫ w, Real.sqrt (N2 w) ∂μ ≤ (S + c ^ 2) / (2 * c) := by
      intro c hc
      have hpt : ∀ w, Real.sqrt (N2 w) ≤ (N2 w + c ^ 2) / (2 * c) := by
        intro w
        rw [le_div_iff₀ (by linarith)]
        have := Real.sq_sqrt (hN2nn w)
        nlinarith [sq_nonneg (Real.sqrt (N2 w) - c)]
      calc ∫ w, Real.sqrt (N2 w) ∂μ ≤ ∫ w, (N2 w + c ^ 2) / (2 * c) ∂μ :=
            integral_mono hsqrt_int ((hN2int.add (integrable_const _)).div_const _) hpt
        _ = (S + c ^ 2) / (2 * c) := by
            rw [integral_div, integral_add hN2int (integrable_const _), integral_const, hN2val]
            simp
    rcases eq_or_lt_of_le hS0 with h0 | hpos
    · rw [← h0, Real.sqrt_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := amgm (2 * ε) (by linarith)
      rw [← h0] at this
      have e : (0 + (2 * ε) ^ 2) / (2 * (2 * ε)) = ε := by field_simp; ring
      linarith
    · have hc := Real.sqrt_pos.mpr hpos
      have := amgm (Real.sqrt S) hc
      rw [Real.sq_sqrt hS0] at this
      have e : (S + S) / (2 * Real.sqrt S) = Real.sqrt S := by
        field_simp
        rw [Real.sq_sqrt hS0]; ring
      linarith
