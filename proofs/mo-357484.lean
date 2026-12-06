import OMAStatements.S_mo_357484
import Mathlib

/-!
# Disproof of OMA.S_mo_357484.main

We refute `Claim1a ∨ Claim1b ∨ Claim2a ∨ Claim2b` using a 4-point uniform probability space
`CΩ` (with the discrete measurable space `⊤`) and coordinate vectors
`cX n ω i = 0` on two points and `±√2` on the other two points.
Each coordinate is centered with variance `1`, every vector `X n ω` is bounded, and every linear
combination is bounded (hence subgaussian). Yet `‖X n ω‖₂ = 0` on half the space and `√(2n)` on
the other half, so:
- `𝔼‖X n‖ = (√2 / 2) √n`, refuting `Claim1a` and `Claim1b`;
- `‖X n‖ - √n = -√n` and `‖X n‖ / √n - 1 = -1` on a set of probability `1/2`, bounding
  `psi2` away from `0` and refuting `Claim2a` and `Claim2b`.
-/

namespace OMA.S_mo_357484

open MeasureTheory Filter Topology

section Counterexample

/-- Four-element sample space for the counterexample. -/
inductive CΩ : Type
  | tt | tf | ft | ff
  deriving DecidableEq

instance : MeasurableSpace CΩ := ⊤

/-- Uniform probability measure on `CΩ`. -/
noncomputable def cP : Measure CΩ :=
  (1 / 4 : ENNReal) •
    (Measure.dirac .tt + Measure.dirac .tf + Measure.dirac .ft + Measure.dirac .ff)

lemma cΩ_measurable {α : Type*} [MeasurableSpace α] (f : CΩ → α) : Measurable f :=
  fun _ _ => trivial

lemma cP_apply (s : Set CΩ) :
    cP s = (1 / 4 : ENNReal) *
      (s.indicator 1 CΩ.tt + s.indicator 1 CΩ.tf + s.indicator 1 CΩ.ft + s.indicator 1 CΩ.ff) := by
  simp only [cP, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply' _ (by trivial : MeasurableSet s), smul_eq_mul]

lemma cP_univ : cP Set.univ = 1 := by
  rw [cP_apply]
  simp only [Set.indicator_univ, Pi.one_apply]
  rw [show (1 + 1 + 1 + 1 : ENNReal) = 4 by norm_num, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : IsProbabilityMeasure cP := ⟨cP_univ⟩

lemma cP_le_one (s : Set CΩ) : cP s ≤ 1 := by
  calc
    cP s ≤ cP Set.univ := measure_mono (Set.subset_univ s)
    _ = 1 := cP_univ

lemma cDirac_integrable (f : CΩ → ℝ) (a : CΩ) : Integrable f (Measure.dirac a) :=
  integrable_dirac (f := f) (a := a) (by simp)

lemma cP_integrable (f : CΩ → ℝ) : Integrable f cP := by
  have hi : Integrable f (Measure.dirac .tt + Measure.dirac .tf + Measure.dirac .ft + Measure.dirac .ff) :=
    (((cDirac_integrable f .tt).add_measure (cDirac_integrable f .tf)).add_measure
      (cDirac_integrable f .ft)).add_measure (cDirac_integrable f .ff)
  exact hi.smul_measure (by norm_num)

lemma cP_integral (f : CΩ → ℝ) :
    ∫ ω, f ω ∂cP = (f .tt + f .tf + f .ft + f .ff) / 4 := by
  have hmf : StronglyMeasurable f := (cΩ_measurable f).stronglyMeasurable
  have h1 : Integrable f (Measure.dirac .tt + Measure.dirac .tf) :=
    (cDirac_integrable f .tt).add_measure (cDirac_integrable f .tf)
  unfold cP
  rw [integral_smul_measure]
  rw [integral_add_measure (h1.add_measure (cDirac_integrable f .ft)) (cDirac_integrable f .ff)]
  rw [integral_add_measure h1 (cDirac_integrable f .ft)]
  rw [integral_add_measure (cDirac_integrable f .tt) (cDirac_integrable f .tf)]
  rw [integral_dirac' f .tt hmf, integral_dirac' f .tf hmf,
    integral_dirac' f .ft hmf, integral_dirac' f .ff hmf]
  have hr : ((1 / 4 : ENNReal)).toReal = 1 / 4 := by norm_num
  rw [smul_eq_mul, hr]
  ring

lemma cP_lintegral (g : CΩ → ENNReal) :
    ∫⁻ ω, g ω ∂cP = (1 / 4 : ENNReal) * (g .tt + g .tf + g .ft + g .ff) := by
  have hmg : Measurable g := cΩ_measurable g
  unfold cP
  rw [lintegral_smul_measure]
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_add_measure]
  rw [lintegral_dirac' .tt hmg, lintegral_dirac' .tf hmg,
    lintegral_dirac' .ft hmg, lintegral_dirac' .ff hmg]
  ring

/-- Counterexample vector sequence: `0` on `tt`/`tf`, `√2` on `ft`, `-√2` on `ff`. -/
noncomputable def cX (n : ℕ) (ω : CΩ) (_ : Fin n) : ℝ :=
  match ω with
  | .tt | .tf => 0
  | .ft => Real.sqrt 2
  | .ff => -Real.sqrt 2

lemma tailBound_of_bound (V : CΩ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hV : ∀ ω, |V ω| ≤ M) :
    TailBound cP V (Real.log 2 / (M ^ 2 + 1)) := by
  intro t ht
  by_cases hMt : M < t
  · have hempty : {ω : CΩ | t ≤ |V ω|} = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      exact not_le_of_gt (lt_of_le_of_lt (hV ω) hMt)
    rw [hempty, measure_empty]
    exact zero_le
  · have htM : t ≤ M := le_of_not_gt hMt
    have ht2 : t ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith) htM
    have hden : 0 < M ^ 2 + 1 := by positivity
    have hlog : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    have hct : Real.log 2 / (M ^ 2 + 1) * t ^ 2 ≤ Real.log 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith
    have hexp : 1 / 2 ≤ Real.exp (-(Real.log 2 / (M ^ 2 + 1) * t ^ 2)) := by
      have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      rw [h12]
      exact Real.exp_le_exp.mpr (neg_le_neg hct)
    have h2 : (1 : ENNReal) ≤ ENNReal.ofReal (2 * Real.exp (-(Real.log 2 / (M ^ 2 + 1) * t ^ 2))) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (cP_le_one _).trans h2

lemma subgaussian_of_bound (V : CΩ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hV : ∀ ω, |V ω| ≤ M) :
    Subgaussian cP V := by
  refine ⟨Real.log 2 / (M ^ 2 + 1), ?_, tailBound_of_bound V hM hV⟩
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

lemma cX_abs_le (n : ℕ) (i : Fin n) (ω : CΩ) : |cX n ω i| ≤ Real.sqrt 2 := by
  cases ω <;> simp [cX, abs_of_nonneg (Real.sqrt_nonneg 2)]

lemma cX_admissible : Admissible cP cX := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact cΩ_measurable (cX n)
  · intro n i
    refine ⟨cP_integrable _, ?_⟩
    rw [cP_integral]
    simp only [cX]
    ring
  · intro n i
    refine ⟨cP_integrable _, ?_⟩
    rw [cP_integral]
    simp only [cX]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [show (-Real.sqrt 2) ^ 2 = Real.sqrt 2 ^ 2 by ring]
  · refine ⟨Real.log 2 / (Real.sqrt 2 ^ 2 + 1),
      div_pos (Real.log_pos (by norm_num)) (by positivity), ?_⟩
    intro n i
    exact tailBound_of_bound (fun ω => cX n ω i) (Real.sqrt_nonneg 2) (cX_abs_le n i)
  · intro n x
    refine subgaussian_of_bound (fun ω => ∑ i, cX n ω i * x i)
      (M := ∑ i, Real.sqrt 2 * |x i|) (Finset.sum_nonneg fun i _ => by positivity) ?_
    intro ω
    calc
      |∑ i, cX n ω i * x i| ≤ ∑ i, |cX n ω i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |cX n ω i| * |x i| := by
        refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i, Real.sqrt 2 * |x i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (cX_abs_le n i ω) (abs_nonneg _)

lemma euclNorm_cX (n : ℕ) (ω : CΩ) :
    euclNorm (cX n ω) = match ω with
      | .tt | .tf => 0
      | .ft | .ff => Real.sqrt 2 * Real.sqrt n := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  cases ω
  · simp [euclNorm, cX]
  · simp [euclNorm, cX]
  · simp only [euclNorm, cX, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, h2]
    rw [← Real.sqrt_mul (by norm_num), mul_comm]
  · simp only [euclNorm, cX, neg_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, h2]
    rw [← Real.sqrt_mul (by norm_num), mul_comm]

lemma expected_euclNorm_cX (n : ℕ) :
    ∫ ω, euclNorm (cX n ω) ∂cP = (Real.sqrt 2 / 2) * Real.sqrt n := by
  rw [cP_integral]
  simp only [euclNorm_cX]
  ring

lemma psi2_ge_of_tt (V : CΩ → ℝ) {a : ℝ} (ha : 0 ≤ a) (hVtt : a ^ 2 ≤ V .tt ^ 2) :
    a / Real.sqrt (Real.log 8) ≤ psi2 cP V := by
  set S : Set ℝ := {t : ℝ | 0 < t ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / t ^ 2)) ∂cP ≤ 2}
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  let B : ℝ := max |V .tt| (max |V .tf| (max |V .ft| |V .ff|)) + 1
  have hB_pos : 0 < B := by positivity
  have hle : ∀ ω, |V ω| ≤ B := by
    intro ω
    cases ω
    · exact le_trans (le_max_left _ _) (by linarith)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith)
    · exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        (by linarith)
    · exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        (by linarith)
  have hV_le_B : ∀ ω, V ω ^ 2 ≤ B ^ 2 := fun ω => by
    calc
      V ω ^ 2 = |V ω| ^ 2 := (sq_abs _).symm
      _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hle ω) 2
  have hne : S.Nonempty := by
    let t0 : ℝ := B / Real.sqrt (Real.log 2) + 1
    have ht0_pos : 0 < t0 := by positivity
    have hsqrt2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
    have hB_le : B ≤ Real.sqrt (Real.log 2) * t0 := by
      have hdiv : B / Real.sqrt (Real.log 2) ≤ t0 := by dsimp [t0]; linarith
      exact (div_le_iff₀ hsqrt2).mp hdiv |>.trans_eq (mul_comm _ _)
    have hB2_le : B ^ 2 ≤ Real.log 2 * t0 ^ 2 := by
      calc
        B ^ 2 ≤ (Real.sqrt (Real.log 2) * t0) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hB_pos) hB_le 2
        _ = Real.log 2 * t0 ^ 2 := by rw [mul_pow, Real.sq_sqrt (le_of_lt hlog2)]
    refine ⟨t0, ht0_pos, ?_⟩
    rw [cP_lintegral]
    have hg_le : ∀ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / t0 ^ 2)) ≤ 2 := by
      intro ω
      have hdiv : V ω ^ 2 / t0 ^ 2 ≤ Real.log 2 := by
        calc
          V ω ^ 2 / t0 ^ 2 ≤ B ^ 2 / t0 ^ 2 :=
            div_le_div_of_nonneg_right (hV_le_B ω) (by positivity)
          _ ≤ Real.log 2 := (div_le_iff₀ (pow_pos ht0_pos 2)).mpr hB2_le
      have hexp : Real.exp (V ω ^ 2 / t0 ^ 2) ≤ 2 := by
        calc
          Real.exp (V ω ^ 2 / t0 ^ 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hdiv
          _ = 2 := Real.exp_log (by norm_num)
      calc
        ENNReal.ofReal (Real.exp (V ω ^ 2 / t0 ^ 2)) ≤ ENNReal.ofReal 2 :=
          ENNReal.ofReal_le_ofReal hexp
        _ = 2 := by norm_num
    have hsum :
        ENNReal.ofReal (Real.exp (V .tt ^ 2 / t0 ^ 2)) +
          ENNReal.ofReal (Real.exp (V .tf ^ 2 / t0 ^ 2)) +
          ENNReal.ofReal (Real.exp (V .ft ^ 2 / t0 ^ 2)) +
          ENNReal.ofReal (Real.exp (V .ff ^ 2 / t0 ^ 2)) ≤ 2 + 2 + 2 + 2 :=
      add_le_add (add_le_add (add_le_add (hg_le .tt) (hg_le .tf)) (hg_le .ft)) (hg_le .ff)
    calc
      (1 / 4 : ENNReal) *
          (ENNReal.ofReal (Real.exp (V .tt ^ 2 / t0 ^ 2)) +
            ENNReal.ofReal (Real.exp (V .tf ^ 2 / t0 ^ 2)) +
            ENNReal.ofReal (Real.exp (V .ft ^ 2 / t0 ^ 2)) +
            ENNReal.ofReal (Real.exp (V .ff ^ 2 / t0 ^ 2)))
        ≤ (1 / 4 : ENNReal) * (2 + 2 + 2 + 2) := mul_le_mul_of_nonneg_left hsum zero_le
      _ = 2 := by
        rw [show (2 + 2 + 2 + 2 : ENNReal) = 4 * 2 by norm_num, ← mul_assoc, one_div,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  refine le_csInf hne ?_
  intro t ht
  rcases ht with ⟨ht_pos, hint⟩
  rw [cP_lintegral] at hint
  have htt_le : ENNReal.ofReal (Real.exp (V .tt ^ 2 / t ^ 2)) ≤
      ENNReal.ofReal (Real.exp (V .tt ^ 2 / t ^ 2)) +
        ENNReal.ofReal (Real.exp (V .tf ^ 2 / t ^ 2)) +
        ENNReal.ofReal (Real.exp (V .ft ^ 2 / t ^ 2)) +
        ENNReal.ofReal (Real.exp (V .ff ^ 2 / t ^ 2)) :=
    le_self_add.trans (le_self_add.trans le_self_add)
  have h14 : (1 / 4 : ENNReal) * ENNReal.ofReal (Real.exp (V .tt ^ 2 / t ^ 2)) ≤ 2 :=
    (mul_le_mul_of_nonneg_left htt_le zero_le).trans hint
  have h8e : ENNReal.ofReal (Real.exp (V .tt ^ 2 / t ^ 2)) ≤ ENNReal.ofReal 8 := by
    calc
      ENNReal.ofReal (Real.exp (V .tt ^ 2 / t ^ 2)) =
          4 * ((1 / 4 : ENNReal) * ENNReal.ofReal (Real.exp (V .tt ^ 2 / t ^ 2))) := by
        rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left h14 zero_le
      _ = ENNReal.ofReal 8 := by norm_num
  have h8 : Real.exp (V .tt ^ 2 / t ^ 2) ≤ 8 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h8e
  have hlog : V .tt ^ 2 / t ^ 2 ≤ Real.log 8 := by
    calc
      V .tt ^ 2 / t ^ 2 = Real.log (Real.exp (V .tt ^ 2 / t ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 8 := Real.log_le_log (Real.exp_pos _) h8
  have ha2 : a ^ 2 / Real.log 8 ≤ t ^ 2 := by
    have hdiv : a ^ 2 / t ^ 2 ≤ Real.log 8 :=
      (div_le_div_of_nonneg_right hVtt (by positivity)).trans hlog
    have hmul : a ^ 2 ≤ Real.log 8 * t ^ 2 := (div_le_iff₀ (pow_pos ht_pos 2)).mp hdiv
    exact (div_le_iff₀ hlog8).mpr (by linarith)
  have hsq : (a / Real.sqrt (Real.log 8)) ^ 2 ≤ t ^ 2 := by
    rwa [div_pow, Real.sq_sqrt (le_of_lt hlog8)]
  by_contra hlt
  have hlt' : t < a / Real.sqrt (Real.log 8) := lt_of_not_ge hlt
  have hnonneg : 0 ≤ a / Real.sqrt (Real.log 8) := by positivity
  nlinarith

lemma sqrt2_lt_three_halves : Real.sqrt 2 < 3 / 2 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

lemma not_claim1a : ¬ Claim1a := by
  intro h1a
  have h := h1a CΩ cP cX cX_admissible
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  let n : ℕ := max N 100
  have hn := hN n (le_max_left N 100)
  rw [expected_euclNorm_cX, Real.dist_eq, sub_zero, abs_lt] at hn
  have h100 : (10 : ℝ) ≤ Real.sqrt n := by
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 100
    calc
      (10 : ℝ) = Real.sqrt 100 := by norm_num
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn100
  have h2 := sqrt2_lt_three_halves
  nlinarith

lemma not_claim1b : ¬ Claim1b := by
  intro h1b
  have h := h1b CΩ cP cX cX_admissible
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 4) (by norm_num)
  let n : ℕ := max N 1
  have hn := hN n (le_max_left N 1)
  have hn_pos : (0 : ℝ) < Real.sqrt n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
    exact Real.sqrt_pos.mpr (by linarith)
  rw [expected_euclNorm_cX, mul_div_cancel_right₀ _ (ne_of_gt hn_pos),
    Real.dist_eq, abs_lt] at hn
  linarith [sqrt2_lt_three_halves]

lemma not_claim2a : ¬ Claim2a := by
  intro h2a
  have h := h2a CΩ cP cX cX_admissible
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  let c : ℝ := 1 / Real.sqrt (Real.log 8)
  have hc : 0 < c := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h c hc
  let n : ℕ := max N 1
  have hn := hN n (le_max_left N 1)
  have hn1 : (1 : ℝ) ≤ Real.sqrt n := by
    have hle : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
    calc
      (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hle
  have hpsi : 1 / Real.sqrt (Real.log 8) ≤
      psi2 cP (fun ω => euclNorm (cX n ω) - Real.sqrt n) := by
    have h1 : (1 : ℝ) ^ 2 ≤ (euclNorm (cX n .tt) - Real.sqrt n) ^ 2 := by
      simp only [euclNorm_cX, zero_sub, neg_sq, Real.sq_sqrt (Nat.cast_nonneg n), one_pow]
      exact_mod_cast le_max_right N 1
    exact psi2_ge_of_tt _ zero_le_one h1
  rw [Real.dist_eq, sub_zero, abs_lt] at hn
  linarith

lemma not_claim2b : ¬ Claim2b := by
  intro h2b
  have h := h2b CΩ cP cX cX_admissible
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  let c : ℝ := 1 / Real.sqrt (Real.log 8)
  have hc : 0 < c := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h c hc
  let n : ℕ := max N 1
  have hn := hN n (le_max_left N 1)
  have hpsi : 1 / Real.sqrt (Real.log 8) ≤
      psi2 cP (fun ω => euclNorm (cX n ω) / Real.sqrt n - 1) := by
    have h1 : (1 : ℝ) ^ 2 ≤ (euclNorm (cX n .tt) / Real.sqrt n - 1) ^ 2 := by
      simp [euclNorm_cX]
    exact psi2_ge_of_tt _ zero_le_one h1
  rw [Real.dist_eq, sub_zero, abs_lt] at hn
  linarith

end Counterexample

end OMA.S_mo_357484

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357484.main) := by
  intro h
  rcases h with h1a | h1b | h2a | h2b
  · exact OMA.S_mo_357484.not_claim1a h1a
  · exact OMA.S_mo_357484.not_claim1b h1b
  · exact OMA.S_mo_357484.not_claim2a h2a
  · exact OMA.S_mo_357484.not_claim2b h2b
