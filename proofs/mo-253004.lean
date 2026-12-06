import OMAStatements.S_mo_253004
import Mathlib

/-!
# Disproof for MathOverflow 253004: Non-uniqueness of minimal-order measure representations

We disprove `OMA.S_mo_253004.main` by exhibiting two order-1 representations `R` and `R'` of the
distribution `u = δ₀'` on `ℝ`:
* `R`: `μ₀ = 0`, `μ₁ = δ₀` (so `R.act φ = -φ'(0)`).
* `R'`: `μ'₀ = δ₁ - δ₀`, `μ'₁ = δ₀ + 1_{[0,1]} dx`
  (so `R'.act φ = (φ(1) - φ(0)) - (φ'(0) + ∫₀¹ φ'(x) dx) = -φ'(0)` by FTC).

Both satisfy `MinimalOrder` (`R''.n ≥ 1`, since `δ₀'` is not a Radon measure) and
`SummandsMinimal` (`D¹ μ₁` and `D¹ μ'₁ = δ₀' + δ₀ - δ₁` are not of order `0`), witnessed by
compactly supported bump functions `x ↦ x * b (m * x)`, while `μ₀ ≠ μ'₀` on a bump at `1`.
-/

namespace OMA.P_mo_253004

open MeasureTheory OMA.S_mo_253004

private noncomputable def bumpHalf : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def bumpTest : ℝ → ℝ := bumpHalf

private lemma bumpTest_isTest : IsTest bumpTest :=
  ⟨bumpHalf.contDiff, bumpHalf.hasCompactSupport⟩

private lemma bumpTest_zero : bumpTest 0 = 1 :=
  bumpHalf.one_of_mem_closedBall (by simp [bumpHalf])

private lemma bumpTest_eq_zero_of_abs_ge {x : ℝ} (hx : 1 / 2 ≤ |x|) : bumpTest x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support bumpHalf := hne
  rw [bumpHalf.support_eq] at hmem
  simp only [bumpHalf, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  linarith

private noncomputable def scaledTest (m : ℕ) (x : ℝ) : ℝ :=
  x * bumpTest ((m : ℝ) * x)

private lemma scaledTest_isTest {m : ℕ} (hm : 1 ≤ m) : IsTest (scaledTest m) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  refine ⟨contDiff_id.mul (bumpTest_isTest.1.comp (contDiff_const.mul contDiff_id)), ?_⟩
  exact (bumpTest_isTest.2.comp_smul hm0).mul_left

private lemma scaledTest_zero (m : ℕ) : scaledTest m 0 = 0 := by
  simp [scaledTest]

private lemma scaledTest_one {m : ℕ} (hm : 1 ≤ m) : scaledTest m 1 = 0 := by
  have hge : (1 : ℝ) / 2 ≤ |(m : ℝ)| := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonneg (by positivity)]
    linarith
  rw [scaledTest, mul_one, bumpTest_eq_zero_of_abs_ge hge, mul_zero]

private lemma deriv_scaledTest_zero {m : ℕ} (hm : 1 ≤ m) : deriv (scaledTest m) 0 = 1 := by
  have hmpos : (0 : ℝ) < m := by positivity
  have hev : scaledTest m =ᶠ[nhds 0] id := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 (1 / (4 * (m : ℝ))), ?_, ?_⟩
    · exact Metric.ball_mem_nhds 0 (by positivity)
    · intro x hx
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      have hmem : (m : ℝ) * x ∈ Metric.closedBall (0 : ℝ) bumpHalf.rIn := by
        simp only [bumpHalf, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
          abs_of_pos hmpos]
        rw [lt_div_iff₀ (by positivity)] at hx
        linarith
      simp [scaledTest, bumpTest, bumpHalf.one_of_mem_closedBall hmem]
  rw [hev.deriv_eq]
  simp

private lemma norm_scaledTest_le {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ‖scaledTest m x‖ ≤ (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ) / m) x := by
  have hmpos : (0 : ℝ) < m := by positivity
  by_cases hx : |(m : ℝ) * x| < 1 / 2
  · have hmx : (m : ℝ) * |x| < 1 / 2 := by
      simpa [abs_mul, abs_of_pos hmpos] using hx
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hxabs : |x| ≤ 1 := by
      have : (1 : ℝ) * |x| ≤ (m : ℝ) * |x| := by gcongr
      linarith
    have hxmem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hxabs
    rw [Set.indicator_of_mem hxmem]
    have hx_le : |x| ≤ 1 / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hb0 : 0 ≤ bumpTest ((m : ℝ) * x) := bumpHalf.nonneg' _
    have hb1 : bumpTest ((m : ℝ) * x) ≤ 1 := bumpHalf.le_one
    calc
      ‖scaledTest m x‖ = |x| * |bumpTest ((m : ℝ) * x)| := by simp [scaledTest, Real.norm_eq_abs]
      _ ≤ (1 / (2 * (m : ℝ))) * 1 := by
          gcongr
          rw [abs_of_nonneg hb0]
          exact hb1
      _ ≤ 1 / (m : ℝ) := by
          rw [mul_one, div_le_div_iff₀ (by positivity) hmpos]
          linarith
  · have hb0 : bumpTest ((m : ℝ) * x) = 0 := bumpTest_eq_zero_of_abs_ge (not_lt.mp hx)
    simp only [scaledTest, hb0, mul_zero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) x

private lemma not_dist_eq_pair (c : ℝ) (p q : Measure ℝ)
    [IsLocallyFiniteMeasure p] [IsLocallyFiniteMeasure q] :
    ¬ ∀ φ, IsTest φ → -(deriv φ 0 + c * (φ 1 - φ 0)) = pair p q φ := by
  intro h
  obtain ⟨m, hmgt⟩ := exists_nat_gt (2 * (p.real (Set.Icc (-1 : ℝ) 1) + q.real (Set.Icc (-1 : ℝ) 1)) + 1)
  have hm : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    have hnonneg : 0 ≤ p.real (Set.Icc (-1 : ℝ) 1) + q.real (Set.Icc (-1 : ℝ) 1) := by positivity
    rw [hm0, Nat.cast_zero] at hmgt
    linarith
  have hmpos : (0 : ℝ) < m := by positivity
  have htest := scaledTest_isTest hm
  have heq := h (scaledTest m) htest
  rw [deriv_scaledTest_zero hm, scaledTest_one hm, scaledTest_zero, sub_zero, mul_zero, add_zero] at heq
  have hbound : ∀ μ : Measure ℝ, [IsLocallyFiniteMeasure μ] →
      ‖∫ x, scaledTest m x ∂μ‖ ≤ (1 / (m : ℝ)) * μ.real (Set.Icc (-1 : ℝ) 1) := by
    intro μ hμ
    have hint_phi : Integrable (scaledTest m) μ :=
      htest.1.continuous.integrable_of_hasCompactSupport htest.2
    have hfin : μ (Set.Icc (-1 : ℝ) 1) < ⊤ := isCompact_Icc.measure_lt_top
    have hint_ind : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ) / m)) μ := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const hfin.ne
    calc
      ‖∫ x, scaledTest m x ∂μ‖ ≤ ∫ x, ‖scaledTest m x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ) / m) x ∂μ :=
          integral_mono hint_phi.norm hint_ind (norm_scaledTest_le hm)
      _ = ∫ x in Set.Icc (-1 : ℝ) 1, ((1 : ℝ) / m) ∂μ := integral_indicator measurableSet_Icc
      _ = (1 / (m : ℝ)) * μ.real (Set.Icc (-1 : ℝ) 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hp := hbound p
  have hq := hbound q
  have hpair : ‖pair p q (scaledTest m)‖ ≤
      (1 / (m : ℝ)) * (p.real (Set.Icc (-1 : ℝ) 1) + q.real (Set.Icc (-1 : ℝ) 1)) := by
    calc
      ‖pair p q (scaledTest m)‖ = ‖∫ x, scaledTest m x ∂p - ∫ x, scaledTest m x ∂q‖ := rfl
      _ ≤ ‖∫ x, scaledTest m x ∂p‖ + ‖∫ x, scaledTest m x ∂q‖ := norm_sub_le _ _
      _ ≤ (1 / (m : ℝ)) * p.real (Set.Icc (-1 : ℝ) 1) +
            (1 / (m : ℝ)) * q.real (Set.Icc (-1 : ℝ) 1) := add_le_add hp hq
      _ = (1 / (m : ℝ)) * (p.real (Set.Icc (-1 : ℝ) 1) + q.real (Set.Icc (-1 : ℝ) 1)) := by ring
  rw [← heq, norm_neg, norm_one] at hpair
  have hlt1 : (1 / (m : ℝ)) * (p.real (Set.Icc (-1 : ℝ) 1) + q.real (Set.Icc (-1 : ℝ) 1)) < 1 / 2 := by
    rw [one_div, inv_mul_eq_div, div_lt_div_iff₀ hmpos (by norm_num)]
    linarith
  linarith

private lemma integral_Icc_deriv_eq_sub {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∫ x in Set.Icc (0 : ℝ) 1, deriv φ x = φ 1 - φ 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hφ.1.differentiable (by simp)).differentiableAt)
    ((hφ.1.continuous_deriv (by simp)).intervalIntegrable 0 1)

private noncomputable def repA : Rep where
  n := 1
  pos k := if k = 1 then Measure.dirac 0 else 0
  neg _ := 0
  pos_lf k := by split_ifs <;> infer_instance
  neg_lf _ := inferInstance

private noncomputable def repB : Rep where
  n := 1
  pos k := if k = 0 then Measure.dirac 1 else if k = 1 then Measure.dirac 0 + volume.restrict (Set.Icc 0 1) else 0
  neg k := if k = 0 then Measure.dirac 0 else 0
  pos_lf k := by
    split_ifs
    · infer_instance
    · have : IsFiniteMeasure (Measure.dirac (0 : ℝ) + volume.restrict (Set.Icc 0 1)) := by
        refine ⟨?_⟩
        simp only [Measure.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter]
        exact ENNReal.add_lt_top.mpr ⟨by simp, isCompact_Icc.measure_lt_top⟩
      infer_instance
    · infer_instance
  neg_lf k := by split_ifs <;> infer_instance

private lemma repA_act (φ : ℝ → ℝ) : repA.act φ = -deriv φ 0 := by
  simp only [Rep.act, repA, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp [pair, iteratedDeriv_zero, iteratedDeriv_one]

private lemma repB_act {φ : ℝ → ℝ} (hφ : IsTest φ) : repB.act φ = -deriv φ 0 := by
  have hcont_d : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  have hint1 : Integrable (deriv φ) (Measure.dirac 0) := integrable_dirac (by simp)
  have hint2 : Integrable (deriv φ) (volume.restrict (Set.Icc 0 1)) :=
    hcont_d.continuousOn.integrableOn_Icc
  simp only [Rep.act, repB, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [↓reduceIte, one_ne_zero, iteratedDeriv_zero, iteratedDeriv_one, pair]
  rw [integral_add_measure hint1 hint2,
    integral_dirac' (deriv φ) 0 hcont_d.stronglyMeasurable,
    integral_Icc_deriv_eq_sub hφ, integral_dirac' φ 1 hφ.1.continuous.stronglyMeasurable,
    integral_dirac' φ 0 hφ.1.continuous.stronglyMeasurable, integral_zero_measure]
  ring

private lemma sameDist_repA_repB : SameDist repA repB := by
  intro φ hφ
  rw [repA_act, repB_act hφ]

private lemma minimalOrder_repA : MinimalOrder repA := by
  intro R'' hdist
  by_contra hlt
  have hn0 : R''.n = 0 := by
    change ¬ repA.n ≤ R''.n at hlt
    dsimp [repA] at hlt
    omega
  have := R''.pos_lf 0
  have := R''.neg_lf 0
  have hpair : ∀ φ, IsTest φ → -(deriv φ 0 + 0 * (φ 1 - φ 0)) = pair (R''.pos 0) (R''.neg 0) φ := by
    intro φ hφ
    have hact := hdist φ hφ
    rw [repA_act] at hact
    simpa [Rep.act, hn0, iteratedDeriv_zero] using hact.symm
  exact not_dist_eq_pair 0 (R''.pos 0) (R''.neg 0) hpair

private lemma minimalOrder_repB : MinimalOrder repB := by
  intro R'' hdist
  apply minimalOrder_repA
  intro φ hφ
  exact (hdist φ hφ).trans (sameDist_repA_repB φ hφ).symm

private lemma summandsMinimal_repA : SummandsMinimal repA := by
  rintro k hk1 hk2 ⟨j, p, q, hjk, hp, hq, hEq⟩
  have hk : k = 1 := by dsimp [repA] at hk2; omega
  have hj : j = 0 := by omega
  subst hk hj
  have hpair : ∀ φ, IsTest φ → -(deriv φ 0 + 0 * (φ 1 - φ 0)) = pair p q φ := by
    intro φ hφ
    have := hEq φ hφ
    simpa [repA, pair, iteratedDeriv_zero, iteratedDeriv_one] using this
  exact not_dist_eq_pair 0 p q hpair

private lemma summandsMinimal_repB : SummandsMinimal repB := by
  rintro k hk1 hk2 ⟨j, p, q, hjk, hp, hq, hEq⟩
  have hk : k = 1 := by dsimp [repB] at hk2; omega
  have hj : j = 0 := by omega
  subst hk hj
  have hpair : ∀ φ, IsTest φ → -(deriv φ 0 + 1 * (φ 1 - φ 0)) = pair p q φ := by
    intro φ hφ
    have hcont_d : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
    have hint1 : Integrable (deriv φ) (Measure.dirac 0) := integrable_dirac (by simp)
    have hint2 : Integrable (deriv φ) (volume.restrict (Set.Icc 0 1)) :=
      hcont_d.continuousOn.integrableOn_Icc
    have hev := hEq φ hφ
    simp only [repB, one_ne_zero, ↓reduceIte, iteratedDeriv_one, iteratedDeriv_zero, pow_one,
      pow_zero, one_mul, neg_one_mul] at hev
    rw [pair, integral_add_measure hint1 hint2,
      integral_dirac' (deriv φ) 0 hcont_d.stronglyMeasurable,
      integral_Icc_deriv_eq_sub hφ, integral_zero_measure, sub_zero] at hev
    simpa [one_mul] using hev
  exact not_dist_eq_pair 1 p q hpair

private lemma not_sameMeasure_zero :
    ¬ SameMeasure (repA.pos 0) (repA.neg 0) (repB.pos 0) (repB.neg 0) := by
  intro hsame
  let φ₁ : ℝ → ℝ := fun x => bumpTest (x - 1)
  have htest1 : IsTest φ₁ :=
    ⟨bumpTest_isTest.1.comp (contDiff_id.sub contDiff_const),
      bumpTest_isTest.2.comp_homeomorph (Homeomorph.subRight 1)⟩
  have heq := hsame φ₁ htest1
  have hφ1 : φ₁ 1 = 1 := by simp [φ₁, bumpTest_zero]
  have hφ0 : φ₁ 0 = 0 := by
    dsimp [φ₁]
    exact bumpTest_eq_zero_of_abs_ge (by norm_num)
  simp only [repA, repB, zero_ne_one, ↓reduceIte, pair, integral_zero_measure, sub_self] at heq
  rw [integral_dirac' φ₁ 1 htest1.1.continuous.stronglyMeasurable,
    integral_dirac' φ₁ 0 htest1.1.continuous.stronglyMeasurable, hφ1, hφ0, sub_zero] at heq
  norm_num at heq

private lemma disproof_body : ¬ (∀ R R' : Rep, MinimalOrder R → SummandsMinimal R →
    MinimalOrder R' → SummandsMinimal R' → SameDist R R' →
    ∀ k ≤ R.n, SameMeasure (R.pos k) (R.neg k) (R'.pos k) (R'.neg k)) := by
  intro hmain
  have h0 := hmain repA repB minimalOrder_repA summandsMinimal_repA
    minimalOrder_repB summandsMinimal_repB sameDist_repA_repB 0 (by simp [repA])
  exact not_sameMeasure_zero h0

end OMA.P_mo_253004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) :=
  OMA.P_mo_253004.disproof_body
