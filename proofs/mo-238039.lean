import OMAStatements.S_mo_238039

open Polynomial OMA.S_mo_238039

private theorem prod_monomials {ι R : Type} [CommSemiring R] (s : Finset ι)
    (d : ι → ℕ) (a : ι → R) :
    (∏ i ∈ s, Polynomial.monomial (d i) (a i)) =
      Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
      Polynomial.monomial_mul_monomial]

theorem OMA.solution : type_of% @OMA.S_mo_238039.main := by
  intro n k G
  dsimp only [G, partitionWeight]
  rw [Fintype.prod_sum (fun (i : Fin n) (j : Fin (k + 1)) =>
    Polynomial.monomial j.val (Polynomial.monomial ((i.val + 1) * j.val)
      ((i.val + 1).factorial ^ j.val)))]
  simp only [prod_monomials, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hn : (∑ i : Fin n, (i.val + 1) * (m i).val) = n <;>
    by_cases hk : (∑ i : Fin n, (m i).val) = k <;>
    simp [Polynomial.coeff_monomial, hn, hk]
