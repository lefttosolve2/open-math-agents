import OMAReductions.R_mo_507357_R1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GaussianSeries507357

open OMA.S_mo_507357 OMA.R_mo_507357_R1 MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem coord_continuous (n : ℕ) :
    Continuous (fun x : WeakSequences => ((toWeakSpace ℝ BoundedSequences).symm x) n) :=
  WeakBilin.eval_continuous (topDualPairing ℝ BoundedSequences).flip
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) ⊤ n)

noncomputable def varianceTerm (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (c n) ^ 2 / (2 * Real.log (n + 2))

theorem log_den_bound (n : ℕ) : 2 * Real.log 2 ≤ 2 * Real.log (n + 2 : ℝ) := by
  have hn : (0 : ℝ) ≤ n := by positivity
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith)) (by norm_num)

theorem varianceTerm_nonneg (c : ℕ → ℝ) (n : ℕ) : 0 ≤ varianceTerm c n := by
  unfold varianceTerm
  apply div_nonneg (sq_nonneg _)
  exact (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 2))).le.trans (log_den_bound n)

theorem variance_summable {c : ℕ → ℝ} (hc : Summable (fun n => ‖c n‖)) :
    Summable (varianceTerm c) := by
  let B := ∑' n, ‖c n‖
  have hB (n : ℕ) : ‖c n‖ ≤ B := hc.le_tsum n (fun i _ => norm_nonneg (c i))
  have hd : 0 < 2 * Real.log (2 : ℝ) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine (hc.mul_right (B / (2 * Real.log 2))).of_nonneg_of_le (varianceTerm_nonneg c) fun n => ?_
  have hp := mul_nonneg (norm_nonneg (c n)) ((norm_nonneg (c n)).trans (hB n))
  have hs : (c n) ^ 2 ≤ ‖c n‖ * B := by
    calc
      _ = ‖c n‖ * ‖c n‖ := by rw [Real.norm_eq_abs, ← pow_two, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)
  unfold varianceTerm
  rw [← mul_div_assoc]
  exact div_le_div₀ hp hs hd (log_den_bound n)

end GaussianSeries507357

open OMA.S_mo_507357 OMA.R_mo_507357_R1 GaussianSeries507357 MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_507357_R1.H2 := by
  dsimp only [H2]
  intro μ hprob c hc hfinite
  letI : MeasurableSpace WeakSequences := borel WeakSequences
  letI : BorelSpace WeakSequences := ⟨rfl⟩
  letI : IsProbabilityMeasure μ := hprob
  let z (x : WeakSequences) (n : ℕ) := ((toWeakSpace ℝ BoundedSequences).symm x) n
  let F (N : ℕ) (x : WeakSequences) := ∑ n ∈ Finset.range N, c n * z x n
  let G (x : WeakSequences) := ∑' n, c n * z x n
  have hF (N : ℕ) : Measurable (F N) := Finset.measurable_sum _ fun n _ =>
    (coord_continuous n).measurable.const_mul (c n)
  have hlim (x : WeakSequences) : Tendsto (fun n => F n x) atTop (𝓝 (G x)) :=
    (series_norm_summable hc ((toWeakSpace ℝ BoundedSequences).symm x)).of_norm.hasSum.tendsto_sum_nat
  have hG : Measurable G := measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr hlim)
  change Measure.map G μ = gaussianReal 0 (Real.toNNReal (∑' n, varianceTerm c n))
  letI : IsProbabilityMeasure (Measure.map G μ) := Measure.isProbabilityMeasure_map hG.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  let T (v : ℝ) : ℂ := Complex.exp (-(v : ℂ) * (t : ℂ)^2 / 2)
  let test (x : ℝ) : ℂ := Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have ht : Continuous test := by unfold test; fun_prop
  have hT : Continuous T := by unfold T; fun_prop
  have norm_test (x : ℝ) : ‖test x‖ = 1 := by
    unfold test
    rw [← Complex.ofReal_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  have char_map (u : WeakSequences → ℝ) (hu : Measurable u) :
      charFun (Measure.map u μ) t = ∫ x, test (u x) ∂μ := by
    rw [charFun_apply_real]
    exact integral_map hu.aemeasurable ht.aestronglyMeasurable
  have char_normal (v : ℝ) (hv : 0 ≤ v) : charFun (gaussianReal 0 (Real.toNNReal v)) t = T v := by
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hv]
    congr 1
    push_cast
    ring
  have hdct : Tendsto (fun N => ∫ x, test (F N x) ∂μ) atTop (𝓝 (∫ x, test (G x) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 1)
    · exact Eventually.of_forall fun N => (ht.measurable.comp (hF N)).aestronglyMeasurable
    · exact Eventually.of_forall fun N => Eventually.of_forall fun x => (norm_test (F N x)).le
    · exact integrable_const _
    · exact Eventually.of_forall fun x => ht.continuousAt.tendsto.comp (hlim x)
  have hvar := variance_summable hc
  have hlimT : Tendsto (fun N => T (∑ n ∈ Finset.range N, varianceTerm c n))
      atTop (𝓝 (T (∑' n, varianceTerm c n))) := hT.continuousAt.tendsto.comp hvar.hasSum.tendsto_sum_nat
  have he : (fun N => T (∑ n ∈ Finset.range N, varianceTerm c n)) =
      fun N => ∫ x, test (F N x) ∂μ := by
    funext N
    have hfmap : Measure.map (F N) μ =
        gaussianReal 0 (Real.toNNReal (∑ n ∈ Finset.range N, varianceTerm c n)) := hfinite N
    rw [← char_normal _ (Finset.sum_nonneg fun n _ => varianceTerm_nonneg c n), ← hfmap]
    exact char_map (F N) (hF N)
  rw [he] at hlimT
  rw [char_map G hG, char_normal _ (tsum_nonneg (varianceTerm_nonneg c))]
  exact tendsto_nhds_unique hdct hlimT
