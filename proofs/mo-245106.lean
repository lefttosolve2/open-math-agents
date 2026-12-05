import OMAStatements.S_mo_245106
import Mathlib

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_245106
open scoped ENNReal NNReal Topology

namespace OMA.D245106

noncomputable def f (x : State 1) : State 1 := fun _ => x 0 + 1 / (1 + x 0)

lemma f_meas : Measurable f := by
  unfold f
  fun_prop

noncomputable def K : Kernel (State 1) (State 1) := Kernel.deterministic f f_meas

instance : IsMarkovKernel K := by
  unfold K
  infer_instance

noncomputable def pt (k : ℕ) : State 1 := fun _ => (2 : ℝ≥0) ^ (k + 1)

noncomputable def μ : Measure (State 1) :=
  Measure.sum fun k : ℕ => ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac (pt k)

lemma radius_one (x : State 1) : radius x = (x 0 : ℝ) := by
  unfold radius
  simp [Real.sqrt_sq]

lemma meas_g : Measurable fun x : State 1 => ENNReal.ofReal (radius x) := by
  have : (fun x : State 1 => ENNReal.ofReal (radius x)) = fun x => ((x 0 : ℝ≥0) : ℝ≥0∞) := by
    funext x
    rw [radius_one]
    simp
  rw [this]
  fun_prop

lemma mean_mono (ν : Measure (State 1)) : meanRadius ν ≤ meanRadius (ν.bind K) := by
  unfold meanRadius
  rw [Measure.lintegral_bind (Kernel.measurable K).aemeasurable meas_g.aemeasurable]
  apply lintegral_mono
  intro x
  show _ ≤ ∫⁻ y, ENNReal.ofReal (radius y) ∂(Kernel.deterministic f f_meas x)
  rw [Kernel.lintegral_deterministic' f_meas meas_g]
  apply ENNReal.ofReal_le_ofReal
  rw [radius_one, radius_one]
  simp only [f, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one]
  have h0 := (x 0).coe_nonneg
  have h1 : (0 : ℝ) ≤ 1 / (1 + (x 0 : ℝ)) := by positivity
  linarith

lemma term_one (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (radius (pt k)) = 1 := by
  rw [radius_one]
  have : ENNReal.ofReal ((pt k 0 : ℝ≥0) : ℝ) = (2 : ℝ≥0∞) ^ (k + 1) := by
    simp [pt]
  rw [this, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

lemma mean_top (n : ℕ) : meanRadius (lawAt K μ n) = ⊤ := by
  induction n with
  | zero =>
    show meanRadius μ = ⊤
    unfold meanRadius μ
    rw [lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac' _ meas_g, smul_eq_mul, term_one]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  | succ n ih =>
    show meanRadius ((lawAt K μ n).bind K) = ⊤
    exact top_le_iff.mp (ih ▸ mean_mono _)

instance : IsProbabilityMeasure μ := by
  constructor
  unfold μ
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma drift_K (x : State 1) : drift K x = 1 / (1 + (x 0 : ℝ)) := by
  unfold drift
  show ∫ y, radius y - radius x ∂(Measure.dirac (f x)) = _
  rw [integral_dirac]
  rw [radius_one, radius_one]
  simp [f]

lemma step_f (x : State 1) : stepDist x (f x) ≤ 1 := by
  unfold stepDist
  have h : ∑ i, (((f x) i : ℝ) - (x i : ℝ)) ^ 2 = (1 / (1 + (x 0 : ℝ))) ^ 2 := by
    simp [f]
  rw [h, Real.sqrt_sq (by positivity), div_le_one (by positivity)]
  have := (x 0).coe_nonneg
  linarith

end OMA.D245106

open OMA.D245106

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245106.main) := by
  intro h
  have ht := h 1 K μ inferInstance inferInstance ?_ ?_ ?_ ?_
  · have hc : (fun n : ℕ => meanRadius (lawAt K μ n) / (n : ENNReal)) = fun _ => ⊤ := by
      funext n
      rw [mean_top]
      exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)
    rw [hc] at ht
    exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  · intro x
    refine ⟨{f x}, ?_⟩
    show Measure.dirac (f x) _ = 1
    simp
  · refine ⟨1, fun n => Eventually.of_forall fun x => ?_⟩
    show ∀ᵐ y ∂(Measure.dirac (f x)), stepDist x y ≤ 1
    rw [ae_dirac_eq]
    exact step_f x
  · intro x
    rw [drift_K]
    positivity
  · intro ε hε
    refine ⟨1 / ε, fun x hx => ?_⟩
    rw [drift_K]
    rw [radius_one, div_le_iff₀ hε] at hx
    have h0 := (x 0).coe_nonneg
    rw [div_le_iff₀ (by positivity)]
    nlinarith
