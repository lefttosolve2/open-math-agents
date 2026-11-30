import OMAStatements.S_mo_302535
import Mathlib

namespace OMA.S_mo_302535
open Finset MvPolynomial
noncomputable section

theorem coeff_eq_count (n : ℕ) (p : Equiv.Perm (Fin 4)) :
    coeff (target n) (monomial (staircase p) 1 * schur ^ (2*n)) = count n p := by
  unfold schur count
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  have h : (monomial (staircase p) (1:ℕ)) * ↑(Nat.multinomial univ k) * ∏ i : Tableau, (monomial (weight i)) (1:ℕ) ^ k i = monomial (staircase p + ∑ t, k t • weight t) (Nat.multinomial univ k) := by
    have : ∀ i : Tableau, (monomial (weight i)) (1:ℕ) ^ k i = monomial (k i • weight i) 1 := fun i => by
      rw [monomial_pow, one_pow]
    rw [Finset.prod_congr rfl fun i _ => this i, ← monomial_sum_one, mul_comm _ (monomial (∑ i, k i • weight i) 1), ← mul_assoc, monomial_mul, mul_one, add_comm (∑ i, k i • weight i)]
    rw [mul_comm, ← nsmul_eq_mul, smul_monomial, smul_eq_mul, mul_one]
  rw [h, coeff_monomial]

end
end OMA.S_mo_302535

theorem OMA.solution : type_of% @OMA.S_mo_302535.main := by
  intro n
  unfold OMA.S_mo_302535.degree
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [OMA.S_mo_302535.coeff_eq_count]
