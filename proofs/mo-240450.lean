import OMAStatements.S_mo_240450

open MeasureTheory ProbabilityTheory Filter Set Finset NNReal OMA.S_mo_240450
open scoped BigOperators ENNReal

namespace TrimmedEstimates

theorem trim_measurable (a b : ℝ) : Measurable (trimInterval a b) :=
  measurable_id.indicator measurableSet_Icc

theorem trim_mem (a b x : ℝ) : trimInterval a b x ∈ Set.Icc (min 0 a) (max 0 b) := by
  by_cases hx : x ∈ Set.Icc a b
  · rw [trimInterval, indicator_of_mem hx]
    exact ⟨(min_le_right _ _).trans hx.1, hx.2.trans (le_max_right _ _)⟩
  · rw [trimInterval, indicator_of_notMem hx]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

theorem two_sided {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : ℝ)
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, centered μ a b (X i) ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * n * varianceProxy a b)) := by
  let Y := fun i => centered μ a b (X i)
  let c := varianceProxy a b
  have hSub (i : ℕ) : HasSubgaussianMGF (Y i) c μ := by
    exact hasSubgaussianMGF_of_mem_Icc
      ((trim_measurable a b).comp (hm i)).aemeasurable (Eventually.of_forall fun ω =>
        trim_mem a b (X i ω))
  have hIndep : iIndepFun Y μ :=
    hi.comp (fun i x => trimInterval a b x - ∫ y, trimInterval a b (X i y) ∂μ)
      (fun _ => (trim_measurable a b).sub_const _)
  have hUpper : μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-ε ^ 2 / (2 * n * c)) :=
    HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hIndep (fun i _ => hSub i) hε
  have hNeg : iIndepFun (fun i ω => -(Y i ω)) μ := by
    change iIndepFun (fun i => (fun x : ℝ => -x) ∘ Y i) μ
    exact hIndep.comp (fun (_ : ℕ) (x : ℝ) => -x) (fun _ =>
      (measurable_neg : Measurable (fun x : ℝ => -x)))
  have hLower : μ.real {ω | ε ≤ -∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-ε ^ 2 / (2 * n * c)) := by
    simpa only [Finset.sum_neg_distrib] using
      (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hNeg (fun i _ => (hSub i).neg) hε)
  have hInc : {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ⊆
      {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ∪ {ω | ε ≤ -∑ i ∈ Finset.range n, Y i ω} := by
    intro ω h
    simp only [Set.mem_ofPred_eq, Set.mem_union] at h ⊢
    exact le_abs.mp h
  calc
    _ ≤ μ.real ({ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ∪
        {ω | ε ≤ -∑ i ∈ Finset.range n, Y i ω}) := measureReal_mono hInc
    _ ≤ μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} +
        μ.real {ω | ε ≤ -∑ i ∈ Finset.range n, Y i ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem cdf_coverage (empLo empHi trueLo trueHi δ m : ℝ)
    (hLo : |empLo - trueLo| ≤ δ) (hHi : |empHi - trueHi| ≤ δ)
    (hMass : m ≤ empHi - empLo) :
    m - 2 * δ ≤ trueHi - trueLo := by
  have h1 := (abs_le.mp hLo).1
  have h2 := (abs_le.mp hHi).2
  linarith

theorem bracket_positive_negative (x : ℝ) (insideLo inside insideHi : Bool)
    (hLo : insideLo = true → inside = true) (hHi : inside = true → insideHi = true) :
    ((if insideLo then max x 0 else 0) - (if insideHi then max (-x) 0 else 0)) ≤
      (if inside then x else 0) ∧
    (if inside then x else 0) ≤
      ((if insideHi then max x 0 else 0) - (if insideLo then max (-x) 0 else 0)) := by
  by_cases hx : 0 ≤ x
  · have hp : max x 0 = x := max_eq_left hx
    have hn : max (-x) 0 = 0 := max_eq_right (by linarith)
    cases insideLo <;> cases inside <;> cases insideHi <;>
      simp [hp, hn] at * <;> linarith
  · have hp : max x 0 = 0 := max_eq_right (by linarith)
    have hn : max (-x) 0 = -x := max_eq_left (by linarith)
    cases insideLo <;> cases inside <;> cases insideHi <;>
      simp [hp, hn] at * <;> linarith

theorem quantile_bracket (F empirical : ℝ → ℝ) (p δ q qLo qHi : ℝ)
    (hBand : ∀ x, |F x - empirical x| ≤ δ) (hAt : p ≤ F q)
    (hMin : ∀ x, p ≤ F x → q ≤ x)
    (hLo : ∀ x, p - δ ≤ empirical x → qLo ≤ x)
    (hHi : p + δ ≤ empirical qHi) :
    qLo ≤ q ∧ q ≤ qHi := by
  constructor
  · apply hLo
    have h := (abs_le.mp (hBand q)).2
    linarith
  · apply hMin
    have h := (abs_le.mp (hBand qHi)).1
    linarith

theorem integrate_conditional_failure {P Ω : Type*}
    [MeasurableSpace P] [MeasurableSpace Ω] (π : Measure P) (μ : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (bad : Set (P × Ω)) (hMeas : MeasurableSet bad) (δ : ℝ≥0∞)
    (hBound : ∀ pilot, μ {ω | (pilot, ω) ∈ bad} ≤ δ) :
    (π.prod μ) bad ≤ δ := by
  rw [Measure.prod_apply hMeas]
  calc
    _ ≤ ∫⁻ _ : P, δ ∂π := lintegral_mono hBound
    _ = δ := by simp


end TrimmedEstimates

open TrimmedEstimates

theorem OMA.solution : type_of% @OMA.S_mo_240450.main := by
  refine ⟨?_, cdf_coverage, bracket_positive_negative, quantile_bracket, ?_⟩
  · intro Ω _ μ _ a b X hm hi n ε hε
    exact two_sided μ a b X hm hi n ε hε
  · intro P Ω _ _ π μ _ _ bad hMeas δ hBound
    exact integrate_conditional_failure π μ bad hMeas δ hBound
