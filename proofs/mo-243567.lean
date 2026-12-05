import OMAStatements.S_mo_243567
open OMA.S_mo_243567
open MeasureTheory ProbabilityTheory
namespace OMAAux_S_mo_243567
open MeasureTheory ProbabilityTheory
theorem main_aux : ∀ [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsProbabilityMeasure μ] [IsGaussian μ],
    (∀ L : H →L[ℝ] ℝ, ∫ x, L x ∂μ = 0) → ∀ Q : H →L[ℝ] (ℕ → ℝ),
    (μ.map Q) {y | Summable (fun i : ℕ => (y i)^2)} = 1 ↔
    (⨆ R : ℕ, ⨅ n : ℕ, μ {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)}) = 1  := by
  intro _ _ μ _ _ _ Q
  have hQ : Measurable Q := Q.continuous.measurable
  let T : ℕ → ℕ → Set (ℕ → ℝ) := fun R n => {y | ∑ i ∈ Finset.range n, (y i)^2 ≤ (R : ℝ)}
  have hTm : ∀ R n, MeasurableSet (T R n) := by
    intro R n
    exact measurableSet_le (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).pow_const 2))
      measurable_const
  have hS : {y : ℕ → ℝ | Summable (fun i => (y i)^2)} = ⋃ R, ⋂ n, T R n := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, T]
    constructor
    · intro h
      obtain ⟨R, hR⟩ := exists_nat_ge (∑' i, (y i)^2)
      exact ⟨R, fun n => (h.sum_le_tsum _ (fun i _ => sq_nonneg _)).trans hR⟩
    · rintro ⟨R, hR⟩
      exact summable_of_sum_range_le (fun i => sq_nonneg _) hR
  have hSm : MeasurableSet {y : ℕ → ℝ | Summable (fun i => (y i)^2)} := by
    rw [hS]
    exact MeasurableSet.iUnion (fun R => MeasurableSet.iInter (hTm R))
  have hmono : Monotone (fun R => ⋂ n, T R n) := by
    intro R R' h y hy
    rw [Set.mem_iInter] at hy ⊢
    intro n
    show ∑ i ∈ Finset.range n, (y i)^2 ≤ (R' : ℝ)
    have h1 : ∑ i ∈ Finset.range n, (y i)^2 ≤ (R : ℝ) := hy n
    exact h1.trans (by exact_mod_cast h)
  have hanti : ∀ R, Antitone (fun n => Q ⁻¹' T R n) := by
    intro R n m h x hx
    have h1 : ∑ i ∈ Finset.range m, (Q x i)^2 ≤ (R : ℝ) := hx
    show ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun i _ _ => sq_nonneg _)).trans h1
  have key : (μ.map Q) {y | Summable (fun i => (y i)^2)} =
      ⨆ R : ℕ, ⨅ n : ℕ, μ {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)} := by
    rw [Measure.map_apply hQ hSm, hS, Set.preimage_iUnion]
    have hm : Monotone (fun R => Q ⁻¹' ⋂ n, T R n) := fun R R' h => Set.preimage_mono (hmono h)
    rw [hm.measure_iUnion]
    refine iSup_congr (fun R => ?_)
    rw [Set.preimage_iInter, (hanti R).measure_iInter
      (fun n => (hQ (hTm R n)).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
    rfl
  rw [key]
end OMAAux_S_mo_243567

theorem OMA.solution : type_of% @OMA.S_mo_243567.main := by exact @OMAAux_S_mo_243567.main_aux
