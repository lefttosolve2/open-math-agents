import OMAStatements.S_arxiv_1908_00806

open OMA.S_arxiv_1908_00806

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806.main := by
  intro N h hh a _ _ k f z
  unfold differenceOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hcard := (Finset.mem_powersetCard.mp hI).2
  have hshift : gaussianExponent h (shift h I z) =
      gaussianExponent h z + ∑ i ∈ I, z i + (I.card : ℂ)*h/2 := by
    unfold gaussianExponent
    have he (i : Fin N) : (shift h I z i)^2/(2*h) =
        z i^2/(2*h) + if i∈I then z i+h/2 else 0 := by
      by_cases hi : i ∈ I
      · simp [shift,hi]
        field_simp
        ring
      · simp [shift,hi]
    simp only [he,Finset.sum_add_distrib]
    rw [← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter,Finset.sum_add_distrib,nsmul_eq_mul]
    ring
  simp only [zpow_zero,one_mul,gaussian,← Complex.exp_sum,← Complex.exp_int_mul,hshift,hcard,Int.cast_neg]
  have he : -(a : ℂ)*(k : ℂ)*h/2 + (-(k : ℂ))*gaussianExponent h z +
      (k : ℂ)*(gaussianExponent h z+(∑ i ∈ I,z i)+(a : ℂ)*h/2) = (k : ℂ)*∑ i ∈ I,z i := by ring
  rw [← he,Complex.exp_add,Complex.exp_add]
  ring
