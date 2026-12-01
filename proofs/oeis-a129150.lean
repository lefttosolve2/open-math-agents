import OMAStatements.S_oeis_a129150

open OMA.S_oeis_a129150

private lemma arithDeriv_four_mul {m : ℕ} (hm : m ≠ 0) :
    arithDeriv (4 * m) = 4 * (m + arithDeriv m) := by
  change (4 * m).factorization.sum (fun p k => (4 * m / p) * k) = _
  rw [Nat.factorization_mul (by decide) hm,
    show (4 : ℕ).factorization = Finsupp.single 2 2 by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.factorization_pow, Nat.prime_two.factorization]; simp,
    Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),
    Finsupp.sum_single_index (mul_zero _), mul_add]
  congr 1
  · omega
  · rw [Finsupp.sum, Nat.support_factorization, arithDeriv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by
      rw [Nat.mul_div_assoc 4 (Nat.dvd_of_mem_primeFactors hp), mul_assoc]

theorem OMA.solution : type_of% @OMA.S_oeis_a129150.main := by
  have hform : ∀ n, ∃ m, 2 ≤ m ∧ a n = 4 * m :=
    Nat.rec ⟨2, le_rfl, rfl⟩ fun _ ⟨m, hm, h⟩ =>
      ⟨m + arithDeriv m, by omega, by rw [a, h, arithDeriv_four_mul (by omega)]⟩
  intro n
  obtain ⟨m, hm, h⟩ := hform n
  have hpos : 0 < arithDeriv m :=
    Finset.sum_pos (fun p hp => Nat.mul_pos
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)))
      (Finset.nonempty_iff_ne_empty.mpr (by simp; omega))
  rw [a, h, arithDeriv_four_mul (by omega)]
  omega
