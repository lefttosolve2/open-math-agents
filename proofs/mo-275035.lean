import OMAStatements.S_mo_275035

/-!
# Proof of the three-Pauli Fierz-like identity (MO 275035)
-/

namespace OMA.P_mo_275035

open OMA.S_mo_275035

private lemma leviCivita_expand (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c * f a b c) =
      f 0 1 2 + f 1 2 0 + f 2 0 1 - f 0 2 1 - f 2 1 0 - f 1 0 2 := by
  simp only [Fin.sum_univ_three, leviCivita, Fin.reduceEq, and_false, false_and, or_false,
    false_or, and_true, true_and, ↓reduceIte, one_mul, neg_mul, zero_mul, add_zero, zero_add]
  ring

theorem proof_main : ∀ i j k l p q : Fin 2,
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c * pauli a i j * pauli b k l * pauli c p q =
    2 * Complex.I * (kronecker j k * kronecker l p * kronecker q i -
      kronecker i l * kronecker k q * kronecker p j) := by
  intro i j k l p q
  have h :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        leviCivita a b c * pauli a i j * pauli b k l * pauli c p q) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        leviCivita a b c * (pauli a i j * pauli b k l * pauli c p q) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  rw [h, leviCivita_expand]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases p <;> fin_cases q <;>
    simp [pauli, kronecker] <;> ring

end OMA.P_mo_275035

theorem OMA.solution : type_of% @OMA.S_mo_275035.main := OMA.P_mo_275035.proof_main
