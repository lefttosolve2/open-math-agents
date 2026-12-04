import OMAStatements.S_arxiv_2302_01156

namespace OMA.P_arxiv_2302_01156

open OMA.S_arxiv_2302_01156 MeasureTheory
open scoped BigOperators

theorem solution : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : ℕ → Sphere → Ω → ℝ) (a n : ℕ), a ≤ n →
    (∀ i j x y, Integrable (fun ω => T i x ω * T j y ω) μ) →
    (∀ i j x y, (∫ ω, T i x ω * T j y ω ∂μ) = if j = i then kernel i x y else 0) →
    ∀ x y, (∫ ω, bandField T a n x ω * bandField T a n y ω ∂μ) =
      (normalization a n) ^ 2 * ∑ l ∈ Finset.Icc a n, kernel l x y := by
  intro Ω _ μ _ T a n _ hint hcov x y
  have hexp : ∀ ω : Ω, bandField T a n x ω * bandField T a n y ω =
      (normalization a n) ^ 2 *
        ∑ i ∈ Finset.Icc a n, ∑ j ∈ Finset.Icc a n, T i x ω * T j y ω := by
    intro ω
    unfold bandField
    rw [show (normalization a n * ∑ l ∈ Finset.Icc a n, T l x ω) *
        (normalization a n * ∑ l ∈ Finset.Icc a n, T l y ω) =
        (normalization a n) ^ 2 *
          ((∑ i ∈ Finset.Icc a n, T i x ω) * (∑ j ∈ Finset.Icc a n, T j y ω)) by ring]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j x y))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j x y)]
  simp_rw [hcov i _ x y]
  rw [Finset.sum_ite_eq' (Finset.Icc a n) i (fun _ => kernel i x y), if_pos hi]

end OMA.P_arxiv_2302_01156

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main := @OMA.P_arxiv_2302_01156.solution
