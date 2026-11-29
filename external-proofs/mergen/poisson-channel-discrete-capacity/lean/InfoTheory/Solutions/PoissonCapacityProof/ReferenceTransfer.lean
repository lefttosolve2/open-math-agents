import InfoTheory.Solutions.PoissonCapacityProof.ReferenceDensity
import InfoTheory.Solutions.PoissonCapacityProof.FrozenInterface
import Mathlib.Analysis.Normed.Group.FunctionSeries

open MeasureTheory Set Filter
open scoped BigOperators Topology
open InfoTheory
open InfoTheory.Problems.PoissonChannelDiscreteCapacity

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

private theorem poisson_le_one_ref {x : ℝ} (hx : 0 ≤ x) (y : ℕ) :
    poissonTrans 0 x y ≤ 1 := by
  rw [← (poisson_hasSum_one hx).tsum_eq]
  exact (poisson_hasSum_one hx).summable.le_tsum y (fun n _ => poisson_nonneg hx n)

theorem poisson_le_geometric_ref {x A : ℝ} (hx : 0 ≤ x) (hxA : x ≤ A) (y : ℕ) :
    poissonTrans 0 x y ≤ Real.exp A * (1 / 2 : ℝ) ^ y := by
  have heq : poissonTrans 0 x y =
      Real.exp x * (1 / 2 : ℝ) ^ y * poissonTrans 0 (2 * x) y := by
    rw [poisson_formula, poisson_formula, mul_pow]
    calc
      Real.exp (-x) * x ^ y / (y.factorial : ℝ) =
          Real.exp (-x) * (((1 / 2 : ℝ) * 2) ^ y * x ^ y) / (y.factorial : ℝ) := by norm_num
      _ = Real.exp x * (1 / 2 : ℝ) ^ y *
          (Real.exp (-(2 * x)) * (2 ^ y * x ^ y) / (y.factorial : ℝ)) := by
        rw [mul_pow, show -x = x + -(2 * x) by ring, Real.exp_add]
        ring
  rw [heq]
  calc
    Real.exp x * (1 / 2 : ℝ) ^ y * poissonTrans 0 (2 * x) y
        ≤ Real.exp x * (1 / 2 : ℝ) ^ y :=
      mul_le_of_le_one_right (by positivity) (poisson_le_one_ref (by positivity) y)
    _ ≤ Real.exp A * (1 / 2 : ℝ) ^ y :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxA) (by positivity)

private theorem geometricMoment_summable_ref :
    Summable (fun y : ℕ => (y : ℝ) * (1 / 2 : ℝ) ^ y) := by
  simpa only [pow_one] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num))

theorem rootReference_le_geometric {m : ℝ} (hm : 0 < m) (y : ℕ) :
    rootReference m y ≤ Real.exp (m ^ 2) * (1 / 2 : ℝ) ^ y := by
  apply (div_le_iff₀ hm).2
  let b := Real.exp (m ^ 2) * (1 / 2 : ℝ) ^ y
  change (∫ t in (0 : ℝ)..m, poissonTrans 0 (t ^ 2) y) ≤ b * m
  have hcont : Continuous (fun t : ℝ => poissonTrans 0 (t ^ 2) y) := by
    unfold poissonTrans
    fun_prop
  calc
    (∫ t in (0 : ℝ)..m, poissonTrans 0 (t ^ 2) y) ≤ ∫ _ in (0 : ℝ)..m, b :=
      intervalIntegral.integral_mono_on hm.le (hcont.intervalIntegrable _ _)
        (intervalIntegrable_const (c := b)) (fun t ht => by
          have ht₂ : t ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
          exact poisson_le_geometric_ref (sq_nonneg _) ht₂ y)
    _ = b * m := by simp [mul_comm]

/-- The reference count distribution, with its finite first moment. -/
noncomputable def rootReferenceLaw (m : ℝ) (hm : 0 < m) : CountableLaw where
  pmf := rootReference m
  nonneg := rootReference_nonneg hm.le
  hasSum := rootReference_hasSum_one hm (fun _ hx => poisson_hasSum_one hx)
  firstMoment := by
    apply (geometricMoment_summable_ref.mul_left (Real.exp (m ^ 2))).of_nonneg_of_le
    · intro y
      exact mul_nonneg (Nat.cast_nonneg y) (rootReference_nonneg hm.le y)
    · intro y
      simpa only [mul_left_comm] using
        mul_le_mul_of_nonneg_left (rootReference_le_geometric hm y) (Nat.cast_nonneg y)

private noncomputable def entropyEnvelope (A : ℝ) (y : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ y + (Real.log 2 * Real.exp A) * ((y : ℝ) * (1 / 2 : ℝ) ^ y)

private theorem entropyEnvelope_summable (A : ℝ) : Summable (entropyEnvelope A) :=
  (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).add
    (geometricMoment_summable_ref.mul_left _)

private theorem norm_entropyTerm_le_envelope {p A : ℝ} {y : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hle : p ≤ Real.exp A * (1 / 2 : ℝ) ^ y) :
    ‖entropyTerm p‖ ≤ entropyEnvelope A y := by
  rw [Real.norm_of_nonneg (entropyTerm_nonneg hp hp')]
  refine (entropyTerm_le_geometric hp y).trans ?_
  unfold entropyEnvelope
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg y))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  apply add_le_add_right
  exact h.trans_eq (by ring)

private theorem continuous_entropyTerm_ref : Continuous entropyTerm := by
  convert Real.continuous_negMulLog using 1
  funext p
  simp [entropyTerm, Real.negMulLog_eq_neg, neg_mul]

/-- The conditional count entropy as a function of the input's square root. -/
noncomputable def rootConditionalEntropy (t : ℝ) : ℝ :=
  ∑' y, entropyTerm (poissonTrans 0 (t ^ 2) y)

theorem continuousOn_rootConditionalEntropy (m : ℝ) :
    ContinuousOn rootConditionalEntropy (Icc 0 m) := by
  unfold rootConditionalEntropy
  refine continuousOn_tsum (u := entropyEnvelope (m ^ 2)) ?_
    (entropyEnvelope_summable (m ^ 2)) ?_
  · intro y
    have hp : Continuous (fun t : ℝ => poissonTrans 0 (t ^ 2) y) := by
      unfold poissonTrans
      fun_prop
    exact (continuous_entropyTerm_ref.comp hp).continuousOn
  · intro y t ht
    have ht₂ : t ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    exact norm_entropyTerm_le_envelope (poisson_nonneg (sq_nonneg t) y)
      (poisson_le_one_ref (sq_nonneg t) y) (poisson_le_geometric_ref (sq_nonneg t) ht₂ y)

private theorem finite_mix_le_geometric_ref {k : ℕ} {p : Fin k → ℝ} (w : ProbDist (Fin k))
    {A : ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ A) (y : ℕ) :
    (∑ i, w.pmf i * poissonTrans 0 (p i) y) ≤ Real.exp A * (1 / 2 : ℝ) ^ y := by
  calc
    (∑ i, w.pmf i * poissonTrans 0 (p i) y)
        ≤ ∑ i, w.pmf i * (Real.exp A * (1 / 2 : ℝ) ^ y) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (poisson_le_geometric_ref (hp i).1 (hp i).2 y) (w.nonneg i))
    _ = _ := by rw [← Finset.sum_mul, w.sum_one, one_mul]

/-- The mutual information in nats of the continuous uniform-root reference input. -/
noncomputable def rootReferenceMI (m : ℝ) : ℝ :=
  (∑' y, entropyTerm (rootReference m y)) - (∫ t in (0 : ℝ)..m, rootConditionalEntropy t) / m

private theorem finite_approx_set {m : ℝ} (hm : 0 < m) (n : ℕ) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i, t i ∈ Icc 0 m) ∧
      |(∑ i, w.pmf i * rootConditionalEntropy (t i)) -
        (∫ t0 in (0 : ℝ)..m, rootConditionalEntropy t0) / m| < 1 / ((n : ℝ) + 1) ∧
      ∀ y : ℕ, y < n →
        |(∑ i, w.pmf i * poissonTrans 0 (t i ^ 2) y) - rootReference m y| <
          1 / ((n : ℝ) + 1) := by
  let F (t : ℝ) : Fin (n + 1) → ℝ :=
    Fin.lastCases (rootConditionalEntropy t) (fun j => poissonTrans 0 (t ^ 2) (j : ℕ))
  have hF : ContinuousOn F (Icc 0 m) := by
    rw [continuousOn_pi]
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [F] using continuousOn_rootConditionalEntropy m
    · simp only [F, Fin.lastCases_castSucc]
      unfold poissonTrans
      fun_prop
  obtain ⟨k, t, w, ht, happ⟩ := exists_rootReference_finite_approx hm
    (show 0 < 1 / ((n : ℝ) + 1) by positivity) F hF
  refine ⟨k, t, w, ht, ?_, ?_⟩
  · simpa only [F, Fin.lastCases_last] using happ (Fin.last n)
  · intro y hy
    simpa only [F, Fin.lastCases_castSucc, rootReference] using happ ((⟨y, hy⟩ : Fin n).castSucc)

private theorem tendsto_of_abs_sub_le_ref {u : ℕ → ℝ} {a : ℝ}
    (hu : ∀ᶠ n in atTop, |u n - a| ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto u atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun n => dist_nonneg))
  · simpa only [Real.dist_eq] using hu
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The continuous reference lower-bounds the exact finite-input supremum in the catalogue. -/
theorem rootReferenceMI_le_capacity {m : ℝ} (hm : 0 < m) :
    rootReferenceMI m ≤ Real.log 2 * dtpcCapacity 0 (m ^ 2) (m ^ 2) := by
  classical
  choose k t w ht hcond hcounts using finite_approx_set hm
  have hpeak (n : ℕ) (i : Fin (k n)) : 0 ≤ t n i ^ 2 ∧ t n i ^ 2 ≤ m ^ 2 := by
    have h₁ := (ht n i).1
    have h₂ := (ht n i).2
    exact ⟨sq_nonneg _, pow_le_pow_left₀ h₁ h₂ 2⟩
  let p (n : ℕ) : Fin (k n) → CountableLaw :=
    poissonRows (fun i => t n i ^ 2) (fun i => (hpeak n i).1)
  have hpoint (y : ℕ) : Tendsto (fun n => (mixLaw (w n) (p n)).pmf y) atTop
      (𝓝 (rootReference m y)) := by
    apply tendsto_of_abs_sub_le_ref
    filter_upwards [eventually_gt_atTop y] with n hn
    exact (hcounts n y hn).le
  have hY : Tendsto (fun n => countableEntropy (mixLaw (w n) (p n))) atTop
      (𝓝 (∑' y, entropyTerm (rootReference m y))) := by
    apply tendsto_tsum_of_dominated_convergence (entropyEnvelope_summable (m ^ 2))
    · intro y
      exact continuous_entropyTerm_ref.continuousAt.tendsto.comp (hpoint y)
    · apply Eventually.of_forall
      intro n y
      exact norm_entropyTerm_le_envelope ((mixLaw (w n) (p n)).nonneg y)
        ((mixLaw (w n) (p n)).le_one y) (finite_mix_le_geometric_ref (w n) (hpeak n) y)
  have hX : Tendsto (fun n => ∑ i, (w n).pmf i * countableEntropy (p n i)) atTop
      (𝓝 ((∫ u in (0 : ℝ)..m, rootConditionalEntropy u) / m)) :=
    tendsto_of_abs_sub_le_ref (Eventually.of_forall (fun n => (hcond n).le))
  unfold rootReferenceMI
  apply le_of_tendsto' (hY.sub hX)
  intro n
  change countableMI (w n) (p n) ≤ _
  dsimp only [p]
  rw [countableMI_eq_frozen]
  exact mul_le_mul_of_nonneg_left
    (frozen_feasible_le_capacity (fun i => t n i ^ 2) (w n) (hpeak n))
    (Real.log_nonneg (by norm_num))

/-- Averaging a count statistic against the continuous input commutes with summation
when the statistic is summable against the fixed-peak geometric envelope. -/
theorem rootReference_expectation_exchange {m : ℝ} (hm : 0 < m) (c : ℕ → ℝ)
    (hc : Summable (fun y => (1 / 2 : ℝ) ^ y * |c y|)) :
    (∫ t in (0 : ℝ)..m, ∑' y, poissonTrans 0 (t ^ 2) y * c y) / m =
      ∑' y, rootReference m y * c y := by
  let I := Ioc (0 : ℝ) m
  let F (y : ℕ) (t : ℝ) := poissonTrans 0 (t ^ 2) y * c y
  let b (y : ℕ) := Real.exp (m ^ 2) * ((1 / 2 : ℝ) ^ y * |c y|)
  have hb : Summable b := hc.mul_left _
  have hbound (t : ℝ) (ht : t ∈ I) (y : ℕ) : ‖F y t‖ ≤ b y := by
    have ht₂ : t ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
    rw [Real.norm_eq_abs, show F y t = _ from rfl, abs_mul,
      abs_of_nonneg (poisson_nonneg (sq_nonneg t) y)]
    exact (mul_le_mul_of_nonneg_right (poisson_le_geometric_ref (sq_nonneg t) ht₂ y)
      (abs_nonneg (c y))).trans_eq (by unfold b; ring)
  have hbound' (y : ℕ) : ∀ᵐ t ∂volume.restrict I, ‖F y t‖ ≤ b y :=
    ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => hbound t ht y)
  have hmeas (y : ℕ) : AEStronglyMeasurable (F y) (volume.restrict I) := by
    apply Continuous.aestronglyMeasurable
    unfold F poissonTrans
    fun_prop
  have hI : volume I ≠ ⊤ := by simp [I, Real.volume_Ioc]
  have hs : ∀ᵐ t ∂volume.restrict I, HasSum (fun y => F y t) (∑' y, F y t) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (hb.of_norm_bounded (hbound t ht)).hasSum
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict I)
    (fun y _ => b y) hmeas hbound' (ae_of_all _ fun _ => hb) (integrableOn_const hI) hs
  rw [intervalIntegral.integral_of_le hm.le, ← key.tsum_eq, ← tsum_div_const]
  congr 1
  funext y
  rw [rootReference, intervalIntegral.integral_of_le hm.le]
  change (∫ t in I, poissonTrans 0 (t ^ 2) y * c y) / m =
    ((∫ t in I, poissonTrans 0 (t ^ 2) y) / m) * c y
  rw [integral_mul_const]
  ring

/-- A convenient geometric-statistic hypothesis for functions of at most linear growth. -/
theorem geometric_statistic_summable {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ y, |c y| ≤ C * ((y : ℝ) + 1)) :
    Summable (fun y => (1 / 2 : ℝ) ^ y * |c y|) := by
  have hgeo := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  apply ((geometricMoment_summable_ref.add hgeo).mul_left C).of_nonneg_of_le
    (fun y => by positivity)
  intro y
  have h := mul_le_mul_of_nonneg_left (hc y) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ y)
  convert h using 1
  ring

theorem rootReference_statistic_summable {m : ℝ} (hm : 0 < m) (c : ℕ → ℝ)
    (hc : Summable (fun y => (1 / 2 : ℝ) ^ y * |c y|)) :
    Summable (fun y => rootReference m y * c y) := by
  apply (hc.mul_left (Real.exp (m ^ 2))).of_norm_bounded
  intro y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rootReference_nonneg hm.le y)]
  exact (mul_le_mul_of_nonneg_right (rootReference_le_geometric hm y)
    (abs_nonneg (c y))).trans_eq (by ring)

theorem continuousOn_root_expectation (m : ℝ) (c : ℕ → ℝ)
    (hc : Summable (fun y => (1 / 2 : ℝ) ^ y * |c y|)) :
    ContinuousOn (fun t => ∑' y, poissonTrans 0 (t ^ 2) y * c y) (Icc 0 m) := by
  refine continuousOn_tsum (u := fun y => Real.exp (m ^ 2) * ((1 / 2 : ℝ) ^ y * |c y|)) ?_ ?_ ?_
  · intro y
    have hh : Continuous (fun t : ℝ => poissonTrans 0 (t ^ 2) y * c y) := by
      unfold poissonTrans
      fun_prop
    exact hh.continuousOn
  · exact hc.mul_left _
  · intro y t ht
    have ht₂ := pow_le_pow_left₀ ht.1 ht.2 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson_nonneg (sq_nonneg t) y)]
    exact (mul_le_mul_of_nonneg_right (poisson_le_geometric_ref (sq_nonneg t) ht₂ y)
      (abs_nonneg (c y))).trans_eq (by ring)

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
