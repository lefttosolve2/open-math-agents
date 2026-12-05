import OMAStatements.S_mo_109384
import Mathlib

/-! The first two observations repeat the same fair draw, either 8 or −14.
Continue for a second observation exactly when the first was 8. All later
observations are zero. The survival event at time two is independent of its
constant future, although it selects the positive second observation. -/
open MeasureTheory ProbabilityTheory Set OMA.S_mo_109384
open scoped ENNReal


private noncomputable def coin : Measure Bool :=
  ENNReal.ofReal (1/2) • Measure.dirac false + ENNReal.ofReal (1/2) • Measure.dirac true

private theorem mass (s : Set Bool) [DecidablePred (· ∈ s)] :
    coin s = ENNReal.ofReal ((if false ∈ s then 1/2 else 0) + (if true ∈ s then 1/2 else 0)) := by
  rw [coin, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply,
    Measure.dirac_apply]
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
    norm_num [Set.indicator, hf, ht, smul_eq_mul]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private instance : IsProbabilityMeasure coin := ⟨by rw [mass]; norm_num⟩

private theorem coinInt (f : Bool → ℝ) : Integrable f coin := by
  have h (b : Bool) : Integrable f (ENNReal.ofReal (1/2) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact (h false).add_measure (h true)

private theorem coinMean (f : Bool → ℝ) : ∫ b, f b ∂coin = (f false + f true) / 2 := by
  have h (b : Bool) : Integrable f (ENNReal.ofReal (1/2) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [coin, integral_add_measure (h false) (h true)]
  simp [integral_smul_measure, smul_eq_mul]
  ring

private def draw (b : Bool) : ℝ := if b then 8 else -14
private def X (i : ℕ) (b : Bool) : ℝ := if i < 2 then draw b else 0
private def T (b : Bool) : ℕ := if b then 2 else 1
private def tag (i : ℕ) (_ : Bool) : Bool := decide (i < 2)
private theorem mX (i : ℕ) : Measurable (X i) := measurable_of_countable _

private theorem not_independent : ¬ iIndepFun X coin := by
  classical
  intro ind
  have h := (ind.indepFun (show (0:ℕ) ≠ 1 by decide)).measure_inter_preimage_eq_mul
    ({8}:Set ℝ) {8} (measurableSet_singleton _) (measurableSet_singleton _)
  rw [mass, mass, mass] at h
  have := congrArg ENNReal.toReal h
  norm_num [X, draw, ENNReal.toReal_mul, ENNReal.toReal_ofReal] at this

private theorem stopping : IsStoppingTime (past X mX) (fun b => (T b : WithTop ℕ)) := by
  intro i
  change MeasurableSet[past X mX i] {b | WithTop.some (T b) ≤ WithTop.some i}
  simp only [WithTop.coe_le_coe]
  rcases i with _ | i
  · have h : {b | T b ≤ 0} = ∅ := by ext b; cases b <;> simp [T]
    rw [h]; exact @MeasurableSet.empty _ (past X mX 0)
  rcases i with _ | i
  · change MeasurableSet[(⨆ j ≤ (1:ℕ), MeasurableSpace.comap (observed X j) inferInstance)] _
    apply (le_iSup₂_of_le (1:ℕ) (le_refl (1:ℕ)) le_rfl :
      MeasurableSpace.comap (observed X 1) inferInstance ≤
        ⨆ j ≤ (1:ℕ), MeasurableSpace.comap (observed X j) inferInstance) _
    refine ⟨{-14}, measurableSet_singleton _, ?_⟩
    ext b; cases b <;> norm_num [observed, X, draw, T]
  · have h : {b | T b ≤ i+2} = univ := by ext b; cases b <;> simp [T] <;> omega
    rw [h]; exact @MeasurableSet.univ _ (past X mX (i+2))

private theorem future : survivalIndependentOfFuture coin X T := by
  intro j s _
  dsimp only
  by_cases hj : j ≤ 1
  · have h : {b | j ≤ T b} = univ := by ext b; cases b <;> simp [T] <;> omega
    simp only [h, univ_inter, measure_univ, one_mul]
  · have h : (fun b k => X (j+k) b) = fun (_ : Bool) (_ : ℕ) => (0 : ℝ) := by
      funext b k; simp [X, show ¬ j+k<2 by omega]
    rw [h]
    by_cases hm : (fun _ : ℕ => (0:ℝ)) ∈ s <;> simp [-Bool.univ_eq, hm, Set.preimage]

private theorem lawA : classLaw coin X tag true (coin.map draw) := by
  intro i s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  by_cases h : i < 2 <;> simp [-Bool.univ_eq, X, tag, h, Set.preimage]

private theorem lawB : classLaw coin X tag false (coin.map (fun _ => (0:ℝ))) := by
  intro i s hs
  rw [Measure.map_apply measurable_const hs]
  by_cases h : i < 2 <;> simp [-Bool.univ_eq, X, tag, h, Set.preimage]

private theorem diffLaw : coin.map draw ≠ coin.map (fun _ => (0:ℝ)) := by
  intro eqn
  have h := congrArg (fun μ : Measure ℝ => μ {0}) eqn
  classical
  change (coin.map draw) {0} = (coin.map (fun _ => (0:ℝ))) {0} at h
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.map_apply measurable_const (measurableSet_singleton _), mass, mass] at h
  norm_num [draw] at h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109384.main) := by
  classical
  intro claim
  let A := coin.map draw
  let B := coin.map (fun _ => (0:ℝ))
  let _ : IsProbabilityMeasure A := Measure.isProbabilityMeasure_map (measurable_of_countable draw).aemeasurable
  let _ : IsProbabilityMeasure B := Measure.isProbabilityMeasure_map measurable_const.aemeasurable
  have int (g : Bool → ℝ) : Integrable (fun x : ℝ => x) (coin.map g) :=
    (integrable_map_measure (by fun_prop) (measurable_of_countable g).aemeasurable).2 (coinInt _)
  have mean (g : Bool → ℝ) : (∫ x : ℝ, x ∂coin.map g) = (g false + g true)/2 := by
    rw [integral_map (measurable_of_countable g).aemeasurable (by fun_prop)]
    exact coinMean g
  have ma : (∫ x : ℝ, x ∂A) = -3 := by unfold A; rw [mean]; norm_num [draw]
  have mb : (∫ x : ℝ, x ∂B) = 0 := by unfold B; rw [mean]; norm_num
  have hc := claim coin X tag T A B 14 mX (fun _ => measurable_of_countable _)
    (fun i b => by cases b <;> by_cases h : i < 2 <;> norm_num [X,h,draw])
    not_independent ⟨0,2,by exact diffLaw⟩ stopping (coinInt _) future diffLaw
    lawA lawB (int _) (int _) (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun b => by cases b <;> decide)
  have hs : (∫ b, stoppedSum X T b ∂coin) = 1 := by
    rw [coinMean]; norm_num [stoppedSum, T, X, draw, Finset.sum_range_succ]
  have ht : (∫ b, (T b : ℝ) ∂coin) = 3/2 := by rw [coinMean]; norm_num [T]
  have hA : (∫ b, (labeledCount tag T true b : ℝ) ∂coin) = 3/2 := by
    rw [coinMean, show labeledCount tag T true false = 1 by decide,
      show labeledCount tag T true true = 2 by decide]; norm_num
  have hB : (∫ b, (labeledCount tag T false b : ℝ) ∂coin) = 0 := by
    rw [coinMean, show labeledCount tag T false false = 0 by decide,
      show labeledCount tag T false true = 0 by decide]; norm_num
  rw [hs, ht, hA, hB, ma, mb] at hc
  norm_num at hc
