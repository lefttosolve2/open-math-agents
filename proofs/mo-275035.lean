import OMAStatements.S_mo_275035
import Mathlib

/-!
# MO 275035: `∑ ε_{abc} σ^a_{ij} σ^b_{kl} σ^c_{pq} = 2i (δ_{jk} δ_{lp} δ_{qi} - δ_{il} δ_{kq} δ_{pj})`

Every index ranges over a finite set, so the identity is checked case by case: expand the three sums,
evaluate the Levi-Civita symbol and the Pauli entries, and compare (using `I * I = -1`).
-/

namespace OMA.P275035

open OMA.S_mo_275035 Complex

lemma p0 : pauli 0 = !![0, 1; 1, 0] := rfl
lemma p1 : pauli 1 = !![0, -I; I, 0] := rfl
lemma p2 : pauli 2 = !![1, 0; 0, -1] := rfl

theorem main' : ∀ i j k l p q : Fin 2,
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c * pauli a i j * pauli b k l * pauli c p q =
    2 * Complex.I * (kronecker j k * kronecker l p * kronecker q i -
      kronecker i l * kronecker k q * kronecker p j) := by
  intro i j k l p q
  simp only [Fin.sum_univ_three, leviCivita, p0, p1, p2]
  simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, and_self, or_false,
    or_true, ite_true, ite_false, zero_mul, add_zero, zero_add, one_mul, neg_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases p <;> fin_cases q <;>
    simp [kronecker] <;> ring_nf

end OMA.P275035

theorem OMA.solution : type_of% @OMA.S_mo_275035.main := OMA.P275035.main'
