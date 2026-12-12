import OMAStatements.S_oeis_a051222

-- Counterexample from the preceding proof at
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a051222.lean (via LTS Wiki).
-- Use the same residue lemma for both primes, and check fourth powers on one period.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a051222.main) := fun h => by
  have six {n : ℕ} (a : n.Prime) (b : 5 ≤ n) : n%6=1 ∨ n%6=5 := by
    have := a.eq_one_or_self_of_dvd 2
    have := a.eq_one_or_self_of_dvd 3
    omega
  have := (h 4).2 fun p q hp hq h5 h2 hr => by
    have := six hq h5
    have c : q^4%12=1 := by
      rw [Nat.pow_mod]
      exact (show ∀ x < 12, x%6=1 ∨ x%6=5 → x^4%12=1 by decide) _ (by omega) (by omega)
    have := Nat.le_self_pow (by decide : 4 ≠ 0) q
    have := six hr (by omega)
    have := hp.eq_one_or_self_of_dvd 3
    omega
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four] at this
  norm_num at this
