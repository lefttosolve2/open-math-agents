import OMAStatements.S_mo_253004

open MeasureTheory

namespace OMA.S_mo_253004

noncomputable def cutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

lemma cutoff_at_zero : cutoff 0 = 1 :=
  cutoff.one_of_mem_closedBall (Metric.mem_closedBall_self cutoff.rIn_pos.le)

noncomputable def oscillation (r : ℝ) (x : ℝ) : ℝ :=
  cutoff x * Real.sin (r * x)

lemma oscillation_isTest (r : ℝ) : IsTest (oscillation r) := by
  refine ⟨cutoff.contDiff.mul ?_, cutoff.hasCompactSupport.mul_right⟩
  exact (contDiff_const.mul contDiff_id).sin

lemma oscillation_deriv (r : ℝ) : deriv (oscillation r) 0 = r := by
  have hb : ContDiff ℝ 1 (cutoff : ℝ → ℝ) := cutoff.contDiff
  have hs := ((hasDerivAt_id (0 : ℝ)).const_mul r).sin
  have hd := ((hb.differentiable one_ne_zero 0).hasDerivAt.mul hs).deriv
  change deriv ((cutoff : ℝ → ℝ) * fun x => Real.sin (r * x)) 0 = r
  simpa [cutoff_at_zero] using hd

lemma oscillation_integral_bound (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (r : ℝ) :
    |∫ x, oscillation r x ∂μ| ≤ ∫ x, cutoff x ∂μ := by
  simp only [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
    (cutoff.continuous.integrable_of_hasCompactSupport cutoff.hasCompactSupport)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, oscillation, abs_mul, abs_of_nonneg cutoff.nonneg]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (r * x)) (cutoff.nonneg' x)

lemma derivative_not_measure (p q : Measure ℝ) [IsLocallyFiniteMeasure p]
    [IsLocallyFiniteMeasure q] :
    ¬ ∀ φ, IsTest φ → pair p q φ = -deriv φ 0 := by
  intro h
  let r : ℝ := (∫ x, cutoff x ∂p) + (∫ x, cutoff x ∂q) + 1
  have hp := neg_le_of_abs_le (oscillation_integral_bound p r)
  have hq := le_of_abs_le (oscillation_integral_bound q r)
  have he := h (oscillation r) (oscillation_isTest r)
  rw [pair, oscillation_deriv] at he
  dsimp [r] at he
  linarith

lemma test_deriv_continuous {φ : ℝ → ℝ} (h : IsTest φ) : Continuous (deriv φ) :=
  h.1.continuous_deriv (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

lemma test_integral_deriv {φ : ℝ → ℝ} (h : IsTest φ) : (∫ x, deriv φ x) = 0 := by
  have hφ : ContDiff ℝ 1 φ :=
    h.1.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (hφ.differentiable one_ne_zero x).hasDerivAt)
    ((test_deriv_continuous h).integrable_of_hasCompactSupport h.2.deriv)
    (hφ.continuous.integrable_of_hasCompactSupport h.2)

lemma dirac_add_volume_locallyFinite :
    IsLocallyFiniteMeasure (Measure.dirac (0 : ℝ) + volume) := by
  have : IsFiniteMeasureOnCompacts (Measure.dirac (0 : ℝ) + volume) := by
    constructor
    intro K hK
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩
  infer_instance

lemma pair_dirac_add_volume {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    pair (Measure.dirac (0 : ℝ) + volume) 0 f = f 0 + ∫ x, f x := by
  simp only [pair, integral_zero_measure, sub_zero,
    integral_add_measure (hc.integrable_of_hasCompactSupport hs)
      (hc.integrable_of_hasCompactSupport hs), integral_dirac]

noncomputable def firstDerivativeRep (p : Measure ℝ) (hp : IsLocallyFiniteMeasure p) : Rep where
  n := 1
  pos k := if k = 1 then p else 0
  neg _ := 0
  pos_lf k := by
    split
    · exact hp
    · infer_instance
  neg_lf _ := inferInstance

lemma firstDerivativeRep_act (p : Measure ℝ) (hp : IsLocallyFiniteMeasure p) (φ : ℝ → ℝ) :
    (firstDerivativeRep p hp).act φ = -pair p 0 (deriv φ) := by
  simp [Rep.act, firstDerivativeRep, Finset.sum_range_succ, pair, iteratedDeriv_one]

lemma firstDerivativeRep_normalized (p : Measure ℝ) (hp : IsLocallyFiniteMeasure p)
    (h : ∀ φ, IsTest φ → pair p 0 (deriv φ) = deriv φ 0) :
    MinimalOrder (firstDerivativeRep p hp) ∧ SummandsMinimal (firstDerivativeRep p hp) := by
  constructor
  · intro R hR
    change 1 ≤ R.n
    by_contra! hlt
    have hn : R.n = 0 := by omega
    apply @derivative_not_measure (R.pos 0) (R.neg 0) (R.pos_lf 0) (R.neg_lf 0)
    intro φ hφ
    have he := hR φ hφ
    rw [firstDerivativeRep_act, h φ hφ] at he
    simpa [Rep.act, hn, iteratedDeriv_zero] using he
  · intro k hk hkn
    change k ≤ 1 at hkn
    have he : k = 1 := by omega
    subst k
    rintro ⟨j, q, s, hj, hq, hs, hact⟩
    have hj0 : j = 0 := by omega
    subst j
    apply @derivative_not_measure q s hq hs
    intro φ hφ
    simpa [firstDerivativeRep, iteratedDeriv_one, iteratedDeriv_zero, h φ hφ] using
      (hact φ hφ).symm

end OMA.S_mo_253004

open OMA.S_mo_253004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro unique
  let p : Measure ℝ := Measure.dirac 0
  let q : Measure ℝ := Measure.dirac 0 + volume
  have hp : IsLocallyFiniteMeasure p :=
    inferInstanceAs (IsLocallyFiniteMeasure (Measure.dirac (0 : ℝ)))
  have hq : IsLocallyFiniteMeasure q := dirac_add_volume_locallyFinite
  have hp_act (φ : ℝ → ℝ) (_ : IsTest φ) : pair p 0 (deriv φ) = deriv φ 0 := by
    simp [p, pair, integral_dirac]
  have hq_act (φ : ℝ → ℝ) (hφ : IsTest φ) : pair q 0 (deriv φ) = deriv φ 0 := by
    change pair (Measure.dirac (0 : ℝ) + volume) 0 (deriv φ) = deriv φ 0
    rw [pair_dirac_add_volume (test_deriv_continuous hφ) hφ.2.deriv,
      test_integral_deriv hφ, add_zero]
  obtain ⟨hp_min, hp_summands⟩ := firstDerivativeRep_normalized p hp hp_act
  obtain ⟨hq_min, hq_summands⟩ := firstDerivativeRep_normalized q hq hq_act
  have hsame : SameDist (firstDerivativeRep p hp) (firstDerivativeRep q hq) := by
    intro φ hφ
    rw [firstDerivativeRep_act, firstDerivativeRep_act, hp_act φ hφ, hq_act φ hφ]
  have hcoeff := unique _ _ hp_min hp_summands hq_min hq_summands hsame 1 (by rfl)
    (cutoff : ℝ → ℝ) ⟨cutoff.contDiff, cutoff.hasCompactSupport⟩
  have he : pair p 0 cutoff = pair q 0 cutoff := by
    simpa [firstDerivativeRep] using hcoeff
  change pair p 0 cutoff = pair (Measure.dirac (0 : ℝ) + volume) 0 cutoff at he
  rw [pair_dirac_add_volume cutoff.continuous cutoff.hasCompactSupport] at he
  have hpos : 0 < ∫ x, cutoff x :=
    cutoff.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      cutoff.hasCompactSupport cutoff.nonneg' (by rw [cutoff_at_zero]; exact one_ne_zero)
  have hpair : pair p 0 cutoff = cutoff 0 := by simp [p, pair, integral_dirac]
  linarith
