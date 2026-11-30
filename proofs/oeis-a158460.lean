import OMAStatements.S_oeis_a158460

open OMA.S_oeis_a158460 Nat

private lemma shape (i : ℕ) :
    prime i = 2 ∨ prime i = 5 ∨ prime i % 2 = 1 ∧ prime i % 5 > 0 := by
  have hdiv := (prime_nth_prime (i - 1)).eq_one_or_self_of_dvd
  have := hdiv 2
  have := hdiv 5
  unfold prime
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a158460.main := by
  intro k _ ⟨s, _⟩ _
  have := shape (k - 1)
  have := shape k
  have := shape (k + 1)
  set p := prime (k - 1)
  set q := prime k
  have h := nth_strictMono infinite_setOfPred_prime
  have : p < q := h (by omega)
  have : q < prime (k + 1) := h (by omega)
  have := pow_mod s 2 20
  have : s % 20 < 20 := by omega
  -- The two outer primes and the square restrict p to one residue modulo 20.
  have : p % 20 = 11 := by interval_cases s % 20 <;> omega
  have : q = p + 2 := by omega
  omega
