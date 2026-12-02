import OMAStatements.S_arxiv_1910_11723

open MvPolynomial OMA.S_arxiv_1910_11723

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  classical
  intro n k A B α f
  have commute (i j : Fin (n - 1)) (p : MvPolynomial (Fin (n - 1)) ℝ) :
      pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
    by_cases hij : i = j
    · simp [hij]
    ext d
    simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    rw [add_right_comm]
    ring
  have hu (S : Finset (Fin (n - 1))) : pderiv α (uSum S) = C (delta α S) := by
    unfold uSum delta
    simp only [map_sum, pderiv_X]
    by_cases hα : α ∈ S <;> simp [hα, Finset.sum_ite_eq', eq_comm]
  have hE : pderiv α (Eop k f) = Eop k (pderiv α f) + pderiv α f := by
    simp only [Eop, map_sub, map_sum, pderiv_mul, pderiv_C, zero_mul, add_zero, mul_zero]
    simp_rw [commute α]
    rw [Finset.sum_add_distrib]
    have he : (∑ i : Fin (n - 1), pderiv α (X i) * pderiv i f) = pderiv α f := by
      simp [pderiv_X, Pi.single_apply, ite_mul, Finset.sum_ite_eq', eq_comm]
    rw [he]
    ring
  constructor
  · rw [pderiv_mul, hu, hE]
    ring
  · rw [pderiv_mul, hu]
    ring
