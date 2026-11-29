import OMAStatements.S_mo_472701

open OMA.S_mo_472701

private theorem count_weight {n d : ℕ} (e : ℕ) (s l : Bool) (w : Fin n → Row n d → ℕ) :
    coefficient e s l w = ∑ g ∈ tables n d e s l, ∏ v, w v (g v) := by
  classical
  unfold coefficient
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  unfold tables
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  have term (T : Finset (Fin n)) :
      (∏ v ∈ T, MvPolynomial.monomial (profile (g v)) (w v (g v))) =
      MvPolynomial.monomial (∑ v ∈ T, profile (g v)) (∏ v ∈ T, w v (g v)) := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty]; rfl
    | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih, MvPolynomial.monomial_mul]
  rw [term, MvPolynomial.coeff_monomial]

theorem OMA.solution : type_of% @OMA.S_mo_472701.main := by
  classical
  intro n d e k _ s l
  dsimp only
  intro _
  have denom := count_weight (n := n) (d := d) e s l (fun _ _ => 1)
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at denom
  have weigh (g : Fin n → Row n d) (f : Fin k ↪ Fin n) :
      (∏ v, mark f v (g v)) = ∏ j, multiplicity (g (f j)) (f (j+1)) := by
    unfold mark
    rw [← Finset.prod_fiberwise Finset.univ (fun j => f j)
      (fun j => multiplicity (g (f j)) (f (j+1)))]
    apply Finset.prod_congr rfl
    intro v _
    apply Finset.prod_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  simp_rw [count_weight, weigh]
  rw [Finset.sum_comm (s := tables n d e s l)]
  simp
