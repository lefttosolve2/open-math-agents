import OMAStatements.S_mo_29266

/-!
# Solution to mo-29266

We verify that the explicit permutation-sign times exponential formula satisfies
the adjacent-swap recursion by computing the sign flip under a transposition
and reducing the exponent difference to the two swapped indices.
-/

open scoped BigOperators

namespace OMA.S_mo_29266_Proof

private lemma sum_swap_sub {n : ℕ} (k : Fin n → ℂ) (P : Equiv.Perm (Fin n))
    (i j : Fin n) (hij : j.val = i.val + 1) :
    (∑ t : Fin n, (t.val : ℂ) * k ((P * Equiv.swap i j) t)) -
      (∑ t : Fin n, (t.val : ℂ) * k (P t)) = k (P i) - k (P j) := by
  have hne : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    omega
  rw [← Finset.sum_sub_distrib]
  have hsub :
      ∑ t : Fin n, ((t.val : ℂ) * k ((P * Equiv.swap i j) t) - (t.val : ℂ) * k (P t)) =
      ∑ t ∈ ({i, j} : Finset (Fin n)),
        ((t.val : ℂ) * k ((P * Equiv.swap i j) t) - (t.val : ℂ) * k (P t)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ht.1 ht.2]
  rw [hsub, Finset.sum_pair hne]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hj : (j.val : ℂ) = (i.val : ℂ) + 1 := by exact_mod_cast hij
  rw [hj]
  ring

end OMA.S_mo_29266_Proof

theorem OMA.solution : type_of% @OMA.S_mo_29266.main := by
  intro n k A P i j hij
  have hne : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    omega
  have hsign : (((P * Equiv.swap i j).sign : ℤ) : ℂ) = -((P.sign : ℤ) : ℂ) := by
    rw [map_mul, Equiv.Perm.sign_swap hne]
    push_cast
    ring
  have hsign_ne : ((P.sign : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or P.sign with h | h <;> simp [h]
  dsimp only [A]
  rw [hsign, neg_mul, neg_div, mul_div_mul_left _ _ hsign_ne, ← Complex.exp_sub]
  congr 2
  rw [← mul_sub, OMA.S_mo_29266_Proof.sum_swap_sub k P i j hij]
