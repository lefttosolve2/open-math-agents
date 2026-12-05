import OMAStatements.S_mo_245106
import Mathlib

open OMA.S_mo_245106
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace OMA.P_mo_245106

noncomputable def f0 (x : State 1) : State 1 := fun _ => x 0 + (1 + x 0)⁻¹

lemma f0_meas : Measurable f0 := by
  unfold f0
  fun_prop

lemma f0_coe (x : State 1) : ((f0 x 0 : ℝ≥0) : ℝ) = (x 0 : ℝ) + (1 + (x 0 : ℝ))⁻¹ := by
  simp [f0]

lemma radius_eq (x : State 1) : radius x = (x 0 : ℝ) := by
  rw [radius, Fin.sum_univ_one, Real.sqrt_sq (NNReal.coe_nonneg _)]

lemma radius_meas : Measurable (radius : State 1 → ℝ) := by
  have h : (radius : State 1 → ℝ) = fun x => (x 0 : ℝ) := funext radius_eq
  rw [h]
  fun_prop

noncomputable def K0 : Kernel (State 1) (State 1) := Kernel.deterministic f0 f0_meas

noncomputable def μ0 : Measure (State 1) :=
  Measure.sum (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac (fun _ : Fin 1 => (2 : ℝ≥0) ^ n))

lemma μ0_prob : IsProbabilityMeasure μ0 := by
  constructor
  unfold μ0
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

lemma mean_top : meanRadius μ0 = ⊤ := by
  unfold meanRadius μ0
  rw [lintegral_sum_measure]
  have h : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (radius x)
      ∂(((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac (fun _ : Fin 1 => (2 : ℝ≥0) ^ n)) = (2 : ℝ≥0∞)⁻¹ := by
    intro n
    rw [lintegral_smul_measure, lintegral_dirac, radius_eq]
    simp only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow, ENNReal.coe_ofNat, smul_eq_mul]
    rw [pow_succ, mul_right_comm, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_pow, one_mul]
  simp_rw [h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)

lemma mean_mono (ν : Measure (State 1)) : meanRadius ν ≤ meanRadius (ν.bind K0) := by
  unfold meanRadius
  rw [Measure.lintegral_bind K0.measurable.aemeasurable radius_meas.ennreal_ofReal.aemeasurable]
  apply lintegral_mono
  intro x
  simp only [K0, Kernel.deterministic_apply]
  rw [lintegral_dirac]
  apply ENNReal.ofReal_le_ofReal
  rw [radius_eq, radius_eq, f0_coe]
  have h : (0 : ℝ) ≤ (1 + (x 0 : ℝ))⁻¹ := by positivity
  linarith

lemma law_top : ∀ n : ℕ, meanRadius (lawAt K0 μ0 n) = ⊤
  | 0 => mean_top
  | n + 1 => by
    have h := mean_mono (lawAt K0 μ0 n)
    rw [law_top n] at h
    exact top_le_iff.mp h

lemma drift_eq (x : State 1) : drift K0 x = (1 + (x 0 : ℝ))⁻¹ := by
  rw [drift, K0, Kernel.deterministic_apply, integral_dirac, radius_eq, radius_eq, f0_coe]
  ring

lemma step_le (x : State 1) : stepDist x (f0 x) ≤ 1 := by
  have h : (0 : ℝ) ≤ (1 + (x 0 : ℝ))⁻¹ := by positivity
  rw [stepDist, Fin.sum_univ_one, f0_coe, add_sub_cancel_left, Real.sqrt_sq h]
  apply inv_le_one_of_one_le₀
  have h2 : (0 : ℝ) ≤ (x 0 : ℝ) := NNReal.coe_nonneg _
  linarith

end OMA.P_mo_245106

open OMA.P_mo_245106

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245106.main) := by
  intro h
  have key := h 1 K0 μ0 (by unfold K0; infer_instance) μ0_prob ?_ ?_ ?_ ?_
  · have hfun : (fun n : ℕ => meanRadius (lawAt K0 μ0 n) / (n : ℝ≥0∞)) = fun _ => ⊤ := by
      funext n
      rw [law_top n]
      exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)
    rw [hfun] at key
    exact ENNReal.top_ne_zero (tendsto_const_nhds_iff.mp key)
  · intro x
    refine ⟨{f0 x}, ?_⟩
    simp [K0, Kernel.deterministic_apply]
  · refine ⟨1, fun n => Filter.Eventually.of_forall fun x => ?_⟩
    rw [K0, Kernel.deterministic_apply, ae_dirac_eq]
    exact Filter.eventually_pure.mpr (step_le x)
  · intro x
    rw [drift_eq]
    have h2 : (0 : ℝ) ≤ (x 0 : ℝ) := NNReal.coe_nonneg _
    positivity
  · intro ε hε
    refine ⟨ε⁻¹, fun x hx => ?_⟩
    rw [drift_eq]
    rw [radius_eq] at hx
    apply inv_le_of_inv_le₀ hε
    linarith
