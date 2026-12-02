import OMAStatements.S_mo_311348
/- References:
Gabriele Troncone, Finding a queuing model for waste accumulation, 2018, https://mathoverflow.net/questions/311348
hristovassilev, Waste-collection overflow and parallel queue clearance, 2026, https://github.com/lefttosolve2/open-math-agents/pull/172782/files
-/

-- Problem: Finding a queuing model for waste accumulation
-- Upstream: formal-conjectures statements/mo-311348.lean:0 (declaration OMA.S_mo_311348.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory Set OMA.S_mo_311348
open scoped ENNReal NNReal

private theorem batchSum_gaussian (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    batchSum (gaussianReal m v) k = gaussianReal (k * m) (k * v) := by
  induction k with
  | zero => simp [batchSum, gaussianReal_zero_var]
  | succ k ih => simp [batchSum, ih, gaussianReal_conv_gaussianReal, add_mul]

private theorem siteLaw_apply_gaussian (m : ℝ) (v x : ℝ≥0) {S : Set ℝ}
    (hS : MeasurableSet S) :
    siteLaw x (gaussianReal m v) S =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-x) * (x : ℝ) ^ k / k.factorial) *
        gaussianReal (k * m) (k * v) S := by
  simp only [siteLaw, Measure.sum_apply _ hS, Measure.smul_apply, smul_eq_mul,
    poissonMeasure_singleton, batchSum_gaussian]

private theorem hasDerivAt_partialExp_mul (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => -(Real.exp (-t) * partialExp k t))
      (Real.exp (-x) * x ^ k / k.factorial) x := by
  have hexp : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  induction k with
  | zero => simpa [partialExp, Pi.neg_def] using hexp.neg
  | succ k ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k : ℝ) + 1) * x ^ k) x := by
      simpa using (hasDerivAt_id x).fun_pow (k + 1)
    have hfun : (fun t : ℝ => -(Real.exp (-t) * partialExp (k + 1) t)) =
        (fun t : ℝ => -(Real.exp (-t) * partialExp k t) -
          Real.exp (-t) * t ^ (k + 1) / (k + 1).factorial) := by
      funext t
      simp only [partialExp, Finset.sum_range_succ (n := k + 1)]
      ring
    have hval : Real.exp (-x) * x ^ (k + 1) / (k + 1).factorial =
        Real.exp (-x) * x ^ k / k.factorial -
          (-Real.exp (-x) * x ^ (k + 1) +
            Real.exp (-x) * (((k : ℝ) + 1) * x ^ k)) / (k + 1).factorial := by
      rw [Nat.factorial_succ]
      push_cast
      have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
      have hsucc : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp <;> ring
    rw [hfun, hval]
    exact ih.fun_sub ((hexp.fun_mul hpow).div_const ((k + 1).factorial : ℝ))

private theorem lintegral_poisson_weight {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∫⁻ x in Ioc 0 r, ENNReal.ofReal (Real.exp (-x) * x ^ k / k.factorial)) =
      ENNReal.ofReal (1 - Real.exp (-r) * partialExp k r) := by
  have hc : Continuous (fun x : ℝ => Real.exp (-x) * x ^ k / k.factorial) := by
    fun_prop
  have hi := hc.intervalIntegrable (μ := volume) 0 r
  have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := r) (fun x _ => hasDerivAt_partialExp_mul k x) hi
  have hzero : partialExp k 0 = 1 := by
    unfold partialExp
    rw [Finset.sum_eq_single 0]
    · norm_num
    · intro j _ hj
      simp [zero_pow hj]
    · simp
  rw [intervalIntegral.integral_of_le hr.le] at hcalc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 r)]
      (fun x : ℝ => Real.exp (-x) * x ^ k / k.factorial) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 r))]
      with x hx
    have hx0 := hx.1.le
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hi) hnonneg, hcalc, hzero]
  congr 1
  simp [sub_eq_add_neg, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_311348.main := by
  intro m v S hS
  refine ⟨fun x => siteLaw_apply_gaussian m v x hS, ?_⟩
  intro r hr
  let mass := fun (k : ℕ) (x : ℝ) => ENNReal.ofReal (Real.exp (-x) * x ^ k / k.factorial)
  let G := fun k : ℕ => gaussianReal (k * m) (k * v) S
  have hm (k : ℕ) : Measurable (mass k) := by
    unfold mass
    fun_prop
  have phase : (∫⁻ x in Ioc 0 r, siteLaw x.toNNReal (gaussianReal m v) S) =
      ∫⁻ x in Ioc 0 r, ∑' k : ℕ, mass k x * G k := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 r))]
      with x hx
    simpa [mass, G, Real.coe_toNNReal _ hx.1.le] using
      siteLaw_apply_gaussian m v x.toNNReal hS
  rw [phase, lintegral_tsum (f := fun k x => mass k x * G k)
    (fun k => ((hm k).mul measurable_const).aemeasurable), ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [lintegral_mul_const _ (hm k)]
  change (ENNReal.ofReal r)⁻¹ *
    ((∫⁻ x in Ioc 0 r, ENNReal.ofReal (Real.exp (-x) * x ^ k / k.factorial)) * G k) = _
  rw [lintegral_poisson_weight hr, ENNReal.ofReal_div_of_pos hr, div_eq_mul_inv]
  dsimp only [G]
  ac_rfl
