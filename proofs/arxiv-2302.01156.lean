import OMAStatements.S_arxiv_2302_01156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main := by
  intro Ω _ μ _ T a n _ hint hcov x y
  have key : ∀ ω, OMA.S_arxiv_2302_01156.bandField T a n x ω *
      OMA.S_arxiv_2302_01156.bandField T a n y ω
      = (OMA.S_arxiv_2302_01156.normalization a n) ^ 2 *
        ∑ i ∈ Finset.Icc a n, ∑ j ∈ Finset.Icc a n, T i x ω * T j y ω := by
    intro ω
    simp only [OMA.S_arxiv_2302_01156.bandField]
    rw [← Finset.sum_mul_sum]
    ring
  simp_rw [key]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finset_sum _
    (fun i _ => MeasureTheory.integrable_finset_sum _ (fun j _ => hint i j x y))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [MeasureTheory.integral_finset_sum _ (fun j _ => hint i j x y)]
  simp_rw [hcov]
  rw [Finset.sum_ite_eq' (Finset.Icc a n) i (fun _ => OMA.S_arxiv_2302_01156.kernel i x y)]
  simp [hi]
