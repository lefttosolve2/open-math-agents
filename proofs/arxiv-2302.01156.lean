import OMAStatements.S_arxiv_2302_01156

open MeasureTheory OMA.S_arxiv_2302_01156
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main := by
  intro Ω _ μ _ T a n _ hintegrable hkernel x y
  let s := Finset.Icc a n
  have expand (ω : Ω) :
      bandField T a n x ω * bandField T a n y ω =
        normalization a n ^ 2 * ∑ i ∈ s, ∑ j ∈ s, T i x ω * T j y ω := by
    calc
      _ = normalization a n ^ 2 * ((∑ i ∈ s, T i x ω) * (∑ j ∈ s, T j y ω)) := by
        unfold bandField s
        ring
      _ = _ := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  simp_rw [expand]
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hintegrable i j x y))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [integral_finsetSum s (fun j _ => hintegrable i j x y)]
  simp_rw [hkernel]
  rw [Finset.sum_ite_eq', if_pos (show i ∈ s from hi)]
