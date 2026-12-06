import OMAStatements.S_arxiv_2302_01156

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main := by
  intro Ω _ μ _ T a n _ h_int h_cov x y
  have h_eq : (fun ω => OMA.S_arxiv_2302_01156.bandField T a n x ω *
      OMA.S_arxiv_2302_01156.bandField T a n y ω) =
      fun ω => (OMA.S_arxiv_2302_01156.normalization a n) ^ 2 *
        ∑ i ∈ Finset.Icc a n, ∑ j ∈ Finset.Icc a n, T i x ω * T j y ω := by
    ext ω
    simp only [OMA.S_arxiv_2302_01156.bandField]
    rw [mul_mul_mul_comm, ← sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [h_eq, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [MeasureTheory.integral_finsetSum _ (fun j _ => h_int i j x y)]
    simp_rw [h_cov i _ x y]
    simp [hi]
  · intro i _
    exact MeasureTheory.integrable_finsetSum _ fun j _ => h_int i j x y
