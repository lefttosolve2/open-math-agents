import OMAStatements.S_mo_456991
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.Aux456991

open OMA.S_mo_456991
open scoped NNReal ENNReal

section general

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The signed measure `c (δ_a - δ_b)`. -/
noncomputable def dm (c : ℝ≥0) (a b : X) : SignedMeasure X :=
  (c • Measure.dirac a).toSignedMeasure - (c • Measure.dirac b).toSignedMeasure

lemma sInt_sub (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] (f : X → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    sInt (α.toSignedMeasure - β.toSignedMeasure) f = ∫ x, f x ∂α - ∫ x, f x ∂β := by
  have hi : ∀ (ν : Measure X) [IsFiniteMeasure ν], Integrable f ν := fun ν _ =>
    Integrable.of_bound hf.aestronglyMeasurable B
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hB x))
  unfold sInt
  set j := (α.toSignedMeasure - β.toSignedMeasure).toJordanDecomposition with hj
  have h1 : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure
      = α.toSignedMeasure - β.toSignedMeasure :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition (α.toSignedMeasure - β.toSignedMeasure)
  have h2 : (j.posPart + β).toSignedMeasure = (j.negPart + α).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    rw [sub_eq_sub_iff_add_eq_add] at h1
    rw [h1, add_comm]
  have h3 : j.posPart + β = j.negPart + α := Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 h2
  have h4 : ∫ x, f x ∂(j.posPart + β) = ∫ x, f x ∂(j.negPart + α) := by rw [h3]
  rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)] at h4
  linarith

lemma sInt_dm_sub (c : ℝ≥0) (a x₀ : X) (μ : SignedMeasure X) (f : X → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) (h0 : f x₀ = 0) :
    sInt (dm c a x₀ - μ) f = c * f a - sInt μ f := by
  have hi : ∀ (ν : Measure X) [IsFiniteMeasure ν], Integrable f ν := fun ν _ =>
    Integrable.of_bound hf.aestronglyMeasurable B
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hB x))
  have h1 : μ.toJordanDecomposition.posPart.toSignedMeasure -
      μ.toJordanDecomposition.negPart.toSignedMeasure = μ :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition μ
  have e : dm c a x₀ - μ =
      (c • Measure.dirac a + μ.toJordanDecomposition.negPart).toSignedMeasure -
        (c • Measure.dirac x₀ + μ.toJordanDecomposition.posPart).toSignedMeasure := by
    calc dm c a x₀ - μ
        = dm c a x₀ - (μ.toJordanDecomposition.posPart.toSignedMeasure -
            μ.toJordanDecomposition.negPart.toSignedMeasure) := by rw [h1]
      _ = _ := by
        rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, dm]
        abel
  rw [e, sInt_sub _ _ f hf B hB, integral_add_measure (hi _) (hi _),
    integral_add_measure (hi _) (hi _), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac, h0]
  unfold sInt
  simp only [NNReal.smul_def, smul_eq_mul, mul_zero]
  ring

lemma sInt_neg (ν : SignedMeasure X) (f : X → ℝ) : sInt ν (-f) = - sInt ν f := by
  simp only [sInt, Pi.neg_apply, integral_neg]
  ring

lemma innerRegular_dirac (a : X) : (Measure.dirac a).InnerRegular := by
  refine ⟨fun U hU r hr => ?_⟩
  by_cases ha : a ∈ U
  · have h1 : Measure.dirac a U = 1 := Measure.dirac_apply_of_mem ha
    rw [h1] at hr
    refine ⟨{a}, Set.singleton_subset_iff.2 ha, isCompact_singleton, ?_⟩
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton a)]
    exact hr
  · have h0 : Measure.dirac a U = 0 := by
      rw [Measure.dirac_apply' a hU]
      simp [ha]
    rw [h0] at hr
    exact absurd hr ENNReal.not_lt_zero

lemma dm_mem (c : ℝ≥0) (a x₀ : X) (hne : a ≠ x₀) (hc : (c : ℝ) ≤ 1 / 2)
    (hm : (c : ℝ) * dist a x₀ ≤ 1) : dm c a x₀ ∈ M x₀ := by
  have hms : (c • Measure.dirac a) ⟂ₘ (c • Measure.dirac x₀) := by
    refine ⟨{x₀}, measurableSet_singleton x₀, ?_, ?_⟩
    · simp [hne]
    · simp
  have hj : (dm c a x₀).toJordanDecomposition =
      { posPart := c • Measure.dirac a, negPart := c • Measure.dirac x₀,
        mutuallySingular := hms } :=
    SignedMeasure.toJordanDecomposition_eq rfl
  have htv : (dm c a x₀).totalVariation = c • Measure.dirac a + c • Measure.dirac x₀ := by
    rw [SignedMeasure.totalVariation, hj]
  have := innerRegular_dirac a
  have := innerRegular_dirac x₀
  have hcc : c + c ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htv]
    infer_instance
  · rw [dm, Measure.toSignedMeasure_sub_apply MeasurableSet.univ]
    simp [Measure.real]
  · rw [htv, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      measure_univ]
    have : (c : ℝ≥0∞) + c ≤ 1 := by exact_mod_cast hcc
    calc c • (1 : ℝ≥0∞) + c • (1 : ℝ≥0∞) = (c : ℝ≥0∞) + c := by
          rw [ENNReal.smul_def, smul_eq_mul, mul_one]
      _ ≤ 1 := this
  · rw [htv, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, dist_self]
    have : (c : ℝ≥0∞) * ENNReal.ofReal (dist a x₀) ≤ 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
      exact ENNReal.ofReal_le_one.2 hm
    simpa [ENNReal.smul_def] using this

lemma not_compact (x₀ : X) (a : ℕ → X) (c : ℕ → ℝ≥0)
    (ha : ∀ n, a n ≠ x₀) (hc : ∀ n, (c n : ℝ) ≤ 1 / 2)
    (hm : ∀ n, (c n : ℝ) * dist (a n) x₀ ≤ 1)
    (hsep : ∀ n m, n < m → ∃ f : X → ℝ, LipschitzWith 1 f ∧ f x₀ = 0 ∧
        (∃ B : ℝ, ∀ x, |f x| ≤ B) ∧ (1 : ℝ) / 4 ≤ c n * f (a n) - c m * f (a m)) :
    ¬ KRCompact X x₀ := by
  intro h
  obtain ⟨μ, -, φ, hφ, hlim⟩ := h (fun n => dm (c n) (a n) x₀)
    (fun n => dm_mem (c n) (a n) x₀ (ha n) (hc n) (hm n))
  have hev := (tendsto_order.1 hlim).2 (((1 / 8 : ℝ) : ℝ) : EReal)
    (EReal.coe_pos.2 (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨f, hf1, hf0, ⟨B, hB⟩, hsepf⟩ := hsep (φ N) (φ (N + 1)) (hφ (Nat.lt_succ_self N))
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (Nat.le_succ N)
  have e1 : ((sInt (dm (c (φ N)) (a (φ N)) x₀ - μ) f : ℝ) : EReal) ≤
      KR x₀ (dm (c (φ N)) (a (φ N)) x₀ - μ) :=
    le_iSup (fun g : {f : X → ℝ // LipschitzWith 1 f ∧ f x₀ = 0} =>
      ((sInt (dm (c (φ N)) (a (φ N)) x₀ - μ) g.1 : ℝ) : EReal)) ⟨f, hf1, hf0⟩
  have e2 : ((sInt (dm (c (φ (N + 1))) (a (φ (N + 1))) x₀ - μ) (-f) : ℝ) : EReal) ≤
      KR x₀ (dm (c (φ (N + 1))) (a (φ (N + 1))) x₀ - μ) :=
    le_iSup (fun g : {f : X → ℝ // LipschitzWith 1 f ∧ f x₀ = 0} =>
      ((sInt (dm (c (φ (N + 1))) (a (φ (N + 1))) x₀ - μ) g.1 : ℝ) : EReal))
      ⟨-f, hf1.neg, by simp [hf0]⟩
  have r1 := EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt e1 h1)
  have r2 := EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt e2 h2)
  have hfm : Measurable f := hf1.continuous.measurable
  rw [sInt_dm_sub _ _ _ _ f hfm B hB hf0] at r1
  rw [sInt_neg, sInt_dm_sub _ _ _ _ f hfm B hB hf0] at r2
  linarith

end general

lemma not_real : ¬ KRCompact ℝ 0 := by
  refine not_compact (0 : ℝ) (fun n => (4 : ℝ) ^ n)
    (fun n => ⟨(1 / 2) * (1 / 4) ^ n, by positivity⟩) ?_ ?_ ?_ ?_
  · intro n
    positivity
  · intro n
    show (1 / 2 : ℝ) * (1 / 4) ^ n ≤ 1 / 2
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  · intro n
    show (1 / 2 : ℝ) * (1 / 4) ^ n * dist ((4 : ℝ) ^ n) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), mul_assoc, ← mul_pow]
    norm_num
  · intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    refine ⟨fun x => min ((4 : ℝ) ^ n) ‖x‖, lipschitzWith_one_norm.const_min _, ?_, ⟨(4 : ℝ) ^ n, ?_⟩, ?_⟩
    · simp
    · intro x
      rw [abs_of_nonneg (le_min (by positivity) (norm_nonneg x))]
      exact min_le_left _ _
    · show (1 : ℝ) / 4 ≤ (1 / 2 : ℝ) * (1 / 4) ^ n * min ((4 : ℝ) ^ n) ‖(4 : ℝ) ^ n‖ -
          (1 / 2 : ℝ) * (1 / 4) ^ (n + k + 1) * min ((4 : ℝ) ^ n) ‖(4 : ℝ) ^ (n + k + 1)‖
      have h4 : (0 : ℝ) < 4 ^ n := by positivity
      have hle : (4 : ℝ) ^ n ≤ 4 ^ (n + k + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [Real.norm_of_nonneg h4.le, Real.norm_of_nonneg (by positivity), min_self,
        min_eq_left hle]
      have e1 : (1 / 4 : ℝ) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
      have e2 : (1 / 4 : ℝ) ^ (n + k + 1) * 4 ^ n = (1 / 4) ^ (k + 1) := by
        rw [add_assoc, pow_add, mul_right_comm, e1, one_mul]
      have e3 : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
      nlinarith [e1, e2, e3]

/-- The Hilbert space of square summable sequences. -/
abbrev E2 : Type := lp (fun _ : ℕ => ℝ) 2

section ball

variable [MeasurableSpace E2] [BorelSpace E2]

lemma norm_e (n : ℕ) : ‖(lp.single 2 n (1 : ℝ) : E2)‖ = 1 := by
  rw [lp.norm_single (by norm_num)]
  simp

lemma not_ball : ¬ KRCompact (Metric.closedBall (0 : E2) 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
  have hmem : ∀ n : ℕ, (lp.single 2 n (1 : ℝ) : E2) ∈ Metric.closedBall (0 : E2) 1 := fun n => by
    rw [mem_closedBall_zero_iff, norm_e]
  refine not_compact _ (fun n => ⟨lp.single 2 n (1 : ℝ), hmem n⟩)
    (fun _ => ⟨1 / 2, by norm_num⟩) ?_ ?_ ?_ ?_
  · intro n h
    have h' : (lp.single 2 n (1 : ℝ) : E2) = 0 := congrArg Subtype.val h
    have := norm_e n
    rw [h', norm_zero] at this
    exact zero_ne_one this
  · intro n
    show (1 / 2 : ℝ) ≤ 1 / 2
    exact le_rfl
  · intro n
    show (1 / 2 : ℝ) * dist (lp.single 2 n (1 : ℝ) : E2) 0 ≤ 1
    rw [dist_zero_right, norm_e]
    norm_num
  · intro n m hnm
    refine ⟨fun x => (x : E2) n, LipschitzWith.mk_one fun x y => ?_, rfl, ⟨1, fun x => ?_⟩, ?_⟩
    · have := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) ((x : E2) - (y : E2)) n
      calc dist ((x : E2) n) ((y : E2) n) = ‖((x : E2) - (y : E2)) n‖ := by
            rw [dist_eq_norm]; rfl
        _ ≤ ‖(x : E2) - (y : E2)‖ := this
        _ = dist x y := by rw [Subtype.dist_eq, dist_eq_norm]
    · have h1 := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (x : E2) n
      have h2 : ‖(x : E2)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
      rw [Real.norm_eq_abs] at h1
      exact h1.trans h2
    · show (1 : ℝ) / 4 ≤ (1 / 2 : ℝ) * (lp.single 2 n (1 : ℝ) : E2) n -
          (1 / 2 : ℝ) * (lp.single 2 m (1 : ℝ) : E2) n
      have ho : (lp.single 2 n (1 : ℝ) : E2) n = 1 :=
        lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ)
      have hz : (lp.single 2 m (1 : ℝ) : E2) n = 0 :=
        lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 m (1 : ℝ) (Nat.ne_of_lt hnm)
      linarith [ho, hz]

end ball

end OMA.Aux456991

open OMA.Aux456991 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456991.main) := by
  rintro (h | h | h)
  · exact not_real (h ℝ 0)
  · let _ : MeasurableSpace E2 := borel E2
    have : BorelSpace E2 := ⟨rfl⟩
    exact not_ball (h E2)
  · exact not_real (h ℝ)
