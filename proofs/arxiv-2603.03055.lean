import OMAStatements.S_arxiv_2603_03055

open OMA.S_arxiv_2603_03055 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main := by
  intro p hp h
  let d := (p-1)/2
  have hw : (legendreHW p).natDegree = d := by
    unfold legendreHW
    change (∑ j ∈ range (d+1), monomial j (((d.choose j : ℕ) : ZMod p)^2)).natDegree = d
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (by simpa using hi)
    · rw [finsetSum_coeff, sum_eq_single d]
      · simp
      · intro b _ hne
        simp [coeff_monomial, hne]
      · simp
  have hparameter : (parameter p).natDegree = 3 := by
    unfold parameter
    rw [natDegree_add_eq_right_of_natDegree_lt (by simp), natDegree_pow, natDegree_X, Nat.mul_one]
  have hcut : (truncatedPeriod p).natDegree ≤ p-1 := by
    unfold truncatedPeriod
    exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_monomial_le _).trans (by have := mem_range.mp hi; omega)
  have hc : p ≤ ((legendreHW p).comp (parameter p)).natDegree := by
    rw [natDegree_comp, hw, hparameter]
    dsimp [d]
    omega
  constructor
  · intro he
    rw [he] at hc
    omega
  · intro he
    rw [he, natDegree_neg] at hc
    omega
