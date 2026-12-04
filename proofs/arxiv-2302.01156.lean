import OMAStatements.S_arxiv_2302_01156

open MeasureTheory OMA.S_arxiv_2302_01156 in
open scoped BigOperators in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main := by
  intro Ω _ μ _ T a n _ hint hcov x y
  have hfun : (fun ω => bandField T a n x ω * bandField T a n y ω) =
      fun ω => (normalization a n) ^ 2 *
        ∑ i ∈ Finset.Icc a n, ∑ j ∈ Finset.Icc a n, T i x ω * T j y ω := by
    ext ω
    unfold bandField
    rw [show normalization a n * (∑ l ∈ Finset.Icc a n, T l x ω) *
        (normalization a n * ∑ l ∈ Finset.Icc a n, T l y ω) =
        (normalization a n) ^ 2 *
        ((∑ i ∈ Finset.Icc a n, T i x ω) * ∑ j ∈ Finset.Icc a n, T j y ω) by ring]
    rw [Finset.sum_mul_sum]
  rw [hfun, integral_const_mul]
  congr 1
  rw [integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => hint i j x y))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum _ (fun j _ => hint i j x y)]
  simp only [hcov]
  rw [Finset.sum_ite_eq']
  simp [hi]
