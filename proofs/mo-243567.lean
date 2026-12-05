import OMAStatements.S_mo_243567
import Mathlib

/-!
The Gaussian and centering hypotheses are not needed. The set of square-summable sequences is the
union over R of the intersection over n of the sets where the n-th partial sum of squares is at most R.
Its preimage under Q is a countable union of closed sets; continuity of the measure from below (in R)
and from above (in n) gives the equality of the two quantities.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_243567.main := by
  intro _ _ μ _ _ _ Q
  have hS : ∀ y : ℕ → ℝ, Summable (fun i => (y i)^2) ↔
      ∃ R : ℕ, ∀ n, ∑ i ∈ Finset.range n, (y i)^2 ≤ (R : ℝ) := by
    intro y
    constructor
    · intro hsum
      refine ⟨⌈∑' i, (y i)^2⌉₊, fun n => ?_⟩
      exact le_trans (hsum.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg _)) (Nat.le_ceil _)
    · rintro ⟨R, h⟩
      exact summable_of_sum_range_le (fun i => sq_nonneg _) h
  have hpre : Q ⁻¹' {y : ℕ → ℝ | Summable (fun i : ℕ => (y i)^2)} =
      ⋃ R : ℕ, ⋂ n : ℕ, {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter]
    exact hS (Q x)
  have hSmeas : MeasurableSet {y : ℕ → ℝ | Summable (fun i : ℕ => (y i)^2)} := by
    have : {y : ℕ → ℝ | Summable (fun i : ℕ => (y i)^2)} =
        ⋃ R : ℕ, ⋂ n : ℕ, {y : ℕ → ℝ | ∑ i ∈ Finset.range n, (y i)^2 ≤ (R : ℝ)} := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_iInter]
      exact hS y
    rw [this]
    exact MeasurableSet.iUnion fun R => MeasurableSet.iInter fun n =>
      measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)
        measurable_const
  have hAmeas : ∀ R n : ℕ,
      MeasurableSet {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)} := by
    intro R n
    have hcont : Continuous fun x => ∑ i ∈ Finset.range n, (Q x i)^2 :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp Q.continuous).pow 2
    exact (isClosed_le hcont continuous_const).measurableSet
  have key : (μ.map Q) {y : ℕ → ℝ | Summable (fun i : ℕ => (y i)^2)} =
      ⨆ R : ℕ, ⨅ n : ℕ, μ {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)} := by
    rw [Measure.map_apply Q.continuous.measurable hSmeas, hpre]
    have hmono : Monotone fun R : ℕ =>
        ⋂ n : ℕ, {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)} := by
      intro R R' hRR'
      exact Set.iInter_mono fun n x (hx : _ ≤ (R : ℝ)) =>
        show _ ≤ (R' : ℝ) from le_trans hx (Nat.cast_le.2 hRR')
    rw [hmono.measure_iUnion]
    refine iSup_congr fun R => ?_
    have hanti : Antitone fun n : ℕ =>
        {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)} := by
      intro n m hnm x (hx : _ ≤ (R : ℝ))
      show _ ≤ (R : ℝ)
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
        fun i _ _ => sq_nonneg _) hx
    exact hanti.measure_iInter (fun n => (hAmeas R n).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩
  rw [key]
