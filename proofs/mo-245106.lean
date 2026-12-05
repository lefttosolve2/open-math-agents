import OMAStatements.S_mo_245106

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace OMA.CE

open OMA.S_mo_245106

noncomputable def F (x : State 1) : State 1 := fun i => x i + (1 + x i)⁻¹

lemma F_cont : Continuous F := by
  unfold F
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun x : State 1 => x i := continuous_apply i
  refine h1.add (Continuous.inv₀ (continuous_const.add h1) ?_)
  intro x; positivity

lemma F_meas : Measurable F := F_cont.measurable

lemma radius_one (x : State 1) : radius x = (x 0 : ℝ) := by
  unfold radius
  rw [Fin.sum_univ_one, Real.sqrt_sq (by positivity)]

lemma radius_cont : Continuous (radius : State 1 → ℝ) := by
  have : (radius : State 1 → ℝ) = fun x => (x 0 : ℝ) := funext radius_one
  rw [this]; fun_prop

lemma F_coe (x : State 1) : ((F x 0 : ℝ≥0) : ℝ) = (x 0 : ℝ) + (1 + (x 0 : ℝ))⁻¹ := by
  simp [F]

lemma radius_F (x : State 1) : radius (F x) - radius x = (1 + (x 0 : ℝ))⁻¹ := by
  rw [radius_one, radius_one, F_coe]; ring

lemma stepDist_F (x : State 1) : stepDist x (F x) = (1 + (x 0 : ℝ))⁻¹ := by
  unfold stepDist
  rw [Fin.sum_univ_one]
  have : ((F x 0 : ℝ≥0) : ℝ) - (x 0 : ℝ) = (1 + (x 0 : ℝ))⁻¹ := by rw [F_coe]; ring
  rw [this, Real.sqrt_sq (by positivity)]

noncomputable def K : Kernel (State 1) (State 1) := Kernel.deterministic F F_meas

noncomputable def pt (n : ℕ) : State 1 := fun _ => (2 : ℝ≥0) ^ n

noncomputable def μ0 : Measure (State 1) :=
  Measure.sum (fun n : ℕ => ((1/2 : ℝ≥0∞) ^ (n+1)) • Measure.dirac (pt n))

lemma μ0_prob : IsProbabilityMeasure μ0 := by
  constructor
  simp only [μ0, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric_add_one]
  rw [one_div, ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel] <;> norm_num

lemma μ0_mean : meanRadius μ0 = ∞ := by
  have hm : Measurable fun x : State 1 => ENNReal.ofReal (radius x) :=
    ENNReal.measurable_ofReal.comp radius_cont.measurable
  unfold meanRadius μ0
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]
  simp only [lintegral_dirac, radius_one, pt]
  have : ∀ n : ℕ, (1/2 : ℝ≥0∞) ^ (n+1) * ENNReal.ofReal (((2:ℝ≥0) ^ n : ℝ≥0) : ℝ) = 1/2 := by
    intro n
    rw [NNReal.coe_pow, NNReal.coe_ofNat, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      pow_succ, mul_comm, ← mul_assoc, ← mul_pow, one_div, ENNReal.mul_inv_cancel] <;> norm_num
  simp only [this]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)

end OMA.CE

open OMA.CE in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245106.main) := by
  intro h
  have hK : IsMarkovKernel K := by unfold K; infer_instance
  have hKa : ∀ x, K x = Measure.dirac (F x) := fun x => Kernel.deterministic_apply _ x
  have hm : Measurable fun x : OMA.S_mo_245106.State 1 => ENNReal.ofReal (OMA.S_mo_245106.radius x) :=
    ENNReal.measurable_ofReal.comp radius_cont.measurable
  have hdrift : ∀ x, OMA.S_mo_245106.drift K x = (1 + (x 0 : ℝ))⁻¹ := by
    intro x
    unfold OMA.S_mo_245106.drift
    rw [hKa, integral_dirac, radius_F]
  have T := h 1 K μ0 hK μ0_prob
    (fun x => ⟨{F x}, by rw [hKa]; simp⟩)
    ⟨1, fun n => Eventually.of_forall fun x => by
      rw [hKa, ae_dirac_eq]
      show OMA.S_mo_245106.stepDist x (F x) ≤ 1
      rw [stepDist_F]
      apply inv_le_one_of_one_le₀
      have : (0:ℝ) ≤ x 0 := by positivity
      linarith⟩
    (fun x => by rw [hdrift]; positivity)
    (fun ε hε => ⟨1/ε, fun x hx => by
      rw [hdrift]
      rw [radius_one] at hx
      have h0 : (0:ℝ) < 1 + x 0 := by positivity
      rw [inv_le_iff_one_le_mul₀ h0]
      have := (div_le_iff₀ hε).mp hx
      nlinarith⟩)
  have hinf : ∀ n, OMA.S_mo_245106.meanRadius (OMA.S_mo_245106.lawAt K μ0 n) = ∞ := by
    intro n
    induction n with
    | zero => exact μ0_mean
    | succ n ih =>
      apply top_le_iff.mp
      rw [← ih]
      unfold OMA.S_mo_245106.meanRadius
      simp only [OMA.S_mo_245106.lawAt]
      rw [Measure.lintegral_bind K.measurable.aemeasurable hm.aemeasurable]
      apply lintegral_mono
      intro x
      show _ ≤ ∫⁻ y, ENNReal.ofReal (OMA.S_mo_245106.radius y) ∂K x
      rw [hKa, lintegral_dirac]
      apply ENNReal.ofReal_le_ofReal
      have := radius_F x
      have : (0:ℝ) ≤ (1 + (x 0 : ℝ))⁻¹ := by positivity
      linarith
  have hT : (fun n : ℕ => OMA.S_mo_245106.meanRadius (OMA.S_mo_245106.lawAt K μ0 n) / (n : ℝ≥0∞))
      = fun _ => ∞ := funext fun n => by
    rw [hinf]; exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)
  rw [hT, tendsto_const_nhds_iff] at T
  exact ENNReal.top_ne_zero T
