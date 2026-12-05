import OMAStatements.S_oeis_a229086

/-!
297883 = 89 * 3347 is composite and its divisors 1, 89, 3347, 297883 have binary words whose
concatenation is a palindrome, so it lies in A229086. Since A161387 contains only primes, the tail of
A229086 differs from A161387. Shorter version of the merged proof: the divisors come from
Nat.divisors_mul and Nat.Prime.divisors.
-/

open OMA.S_oeis_a229086 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229086.main := by
  have p : ¬ Nat.Prime 297883 := by norm_num
  have h : 297883 ∈ a229086 := by
    refine ⟨by decide, ?_⟩
    rw [divisorWord, show Nat.divisors 297883 = [1, 89, 3347, 297883].toFinset by
      rw [show 297883 = 89 * 3347 by rfl, Nat.divisors_mul, Nat.Prime.divisors (by norm_num),
        Nat.Prime.divisors (by norm_num)]; decide, (List.toFinset_sort _ (by decide)).2 (by decide)]
    decide
  refine ⟨fun e => p ?_, _, h, by decide, p⟩
  have : 297883 ∈ a229086Tail := ⟨by decide, h⟩
  exact (e ▸ this).1
