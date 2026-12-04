import OMAStatements.S_mo_245106

import Mathlib
open OMA.S_mo_245106 Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 700000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245106.main) := by
  classical
  intro h
  let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have hp : p≠0 := by intro eq; have := congrArg Subtype.val eq; norm_num [p] at this
  let root (j : ℕ) : State 1 := fun _ => (2:ℝ≥0)^j
  let μ := (geometricMeasure p).map root
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (measurable_of_countable root).aemeasurable
  let F (x : State 1) : State 1 := fun i => x i + (x i+1)⁻¹
  have mF : Measurable F := by dsimp [F]; fun_prop
  let K := Kernel.deterministic F mF
  have rad (x : State 1) : radius x=(x 0:ℝ) := by simp [radius,Real.sqrt_sq (x 0).coe_nonneg]
  have dF (x : State 1) : stepDist x (F x)=((x 0:ℝ)+1)⁻¹ := by
    simp [stepDist,F,Real.sqrt_sq (by positivity : 0≤((x 0:ℝ)+1)⁻¹),Real.sqrt_sq (by positivity : 0≤(x 0:ℝ)+1)]
  have dK (x : State 1) : drift K x=((x 0:ℝ)+1)⁻¹ := by
    rw [drift,show K x=Measure.dirac (F x) from Kernel.deterministic_apply _ _,integral_dirac,rad,rad]
    simp [F]
  have inf0 : meanRadius μ=⊤ := by
    unfold meanRadius μ
    simp_rw [rad]
    rw [lintegral_map (by fun_prop) (measurable_of_countable root),lintegral_countable']
    calc
      _ = ∑' _ : ℕ, ENNReal.ofReal (1/2:ℝ) := by
        apply tsum_congr
        intro n
        rw [geometricMeasure_singleton hp,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        change ((↑((2:ℝ≥0)^n):ℝ)*((1-1/2)^n*(1/2)))=_
        push_cast
        rw [← mul_assoc,← mul_pow]
        norm_num
      _ = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  have infn (n : ℕ) : meanRadius (lawAt K μ n)=⊤ := by
    induction n with
    | zero => exact inf0
    | succ n ih =>
      have he : lawAt K μ (n+1)=(lawAt K μ n).map F := Measure.bind_dirac_eq_map _ mF
      rw [he,←top_le_iff,←ih]
      unfold meanRadius
      simp_rw [rad]
      rw [lintegral_map (by fun_prop) mF]
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      simp [F] <;> positivity
  have z := h 1 K μ (by dsimp [K]; infer_instance) inferInstance
    (fun x => ⟨{F x},by simp [K,Kernel.deterministic_apply]⟩)
    (show ∃ c : ℝ,∀ n,∀ᵐ x ∂lawAt K μ n,∀ᵐ y ∂K x,stepDist x y≤c from
      ⟨1,fun _ => Filter.Eventually.of_forall fun x => by
        rw [show K x=Measure.dirac (F x) from Kernel.deterministic_apply _ _,ae_dirac_eq]
        simp only [Filter.eventually_pure]
        rw [dF]; exact inv_le_one_of_one_le₀ (by linarith [(x 0).coe_nonneg])⟩)
    (fun x => by rw [dK]; positivity)
    (fun e he => ⟨e⁻¹,fun x hx => by
      rw [rad] at hx; rw [dK]
      exact (inv_le_comm₀ (by positivity) he).mpr (by linarith)⟩)
  simp_rw [infn,ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)] at z
  exact (by simpa using (tendsto_nhds_unique z tendsto_const_nhds) : False)
