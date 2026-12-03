import OMAStatements.S_arxiv_2302_01156

open OMA.S_arxiv_2302_01156 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main := by
  intro Ω _ μ _ T a n _ hi hk x y
  let S := Finset.Icc a n
  let c := normalization a n
  have hp (ω : Ω) : bandField T a n x ω * bandField T a n y ω =
      c ^ 2 * ∑ i ∈ S, ∑ j ∈ S, T i x ω * T j y ω := by
    change (c * ∑ i ∈ S, T i x ω) * (c * ∑ j ∈ S, T j y ω) = _
    rw [← Finset.sum_mul_sum]
    ring
  simp_rw [hp]
  rw [integral_const_mul,
    integral_finsetSum S (fun i _ => integrable_finsetSum S (fun j _ => hi i j x y))]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi'
  rw [integral_finsetSum S (fun j _ => hi i j x y)]
  simp_rw [hk]
  simp [hi']
