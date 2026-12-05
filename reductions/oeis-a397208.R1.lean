import OMAStatements.S_oeis_a397208

-- Reduction oeis-a397208.R1 of A397208: a(n) is the number of primes q < p = prime(n) such that (p + q)/4 is prime.
-- Credit: @hafidh561
-- Split: H1 is the "no further zeros" direction (a Goldbach-type statement: for every prime p outside
-- {2,3,11,19,43,67} there is a prime q < p with 4 | p+q and (p+q)/4 prime); H2 is the surjectivity
-- conjecture.  The remaining easy direction of the first equivalence, prime n in the exceptional set
-- implies a n = 0, is proved here completely by computation (the six cases n = 1,2,5,8,14,19).
-- Proving H1 and H2 closes the problem.

namespace OMA.R_oeis_a397208_R1
open OMA.S_oeis_a397208

/-- H1: no prime outside the exceptional set has a zero count. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → prime n ∉ ({2, 3, 11, 19, 43, 67} : Finset ℕ) → a n ≠ 0

/-- H2: every nonnegative integer occurs as a term. -/
def H2 : Prop := ∀ m : ℕ, ∃ n : ℕ, 0 < n ∧ a n = m

/-- The `n`-th prime in the input's indexing, reconstructed from a prime count. -/
theorem nth_prime_eq (p n : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = n) : prime (n + 1) = p := by
  have h : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  rw [hc] at h
  simpa [prime] using h

/-- `prime` is injective on positive indices. -/
theorem prime_inj {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : prime n = prime m) : n = m := by
  unfold prime at h
  have h' := Nat.nth_injective Nat.infinite_setOfPred_prime h
  omega

theorem prime_1 : prime 1 = 2 := by
  have h := nth_prime_eq 2 0 (by norm_num) (by decide +kernel)
  simpa using h

theorem zero_1 : a 1 = 0 := by
  have hp : prime 1 = 2 := prime_1
  have hc : ((Finset.range 2).filter fun q => q.Prime ∧ 4 ∣ 2 + q ∧ ((2 + q) / 4).Prime).card = 0 := by
    decide +kernel
  simpa [a, hp] using hc

theorem prime_2 : prime 2 = 3 := by
  have h := nth_prime_eq 3 1 (by norm_num) (by decide +kernel)
  simpa using h

theorem zero_2 : a 2 = 0 := by
  have hp : prime 2 = 3 := prime_2
  have hc : ((Finset.range 3).filter fun q => q.Prime ∧ 4 ∣ 3 + q ∧ ((3 + q) / 4).Prime).card = 0 := by
    decide +kernel
  simpa [a, hp] using hc

theorem prime_5 : prime 5 = 11 := by
  have h := nth_prime_eq 11 4 (by norm_num) (by decide +kernel)
  simpa using h

theorem zero_5 : a 5 = 0 := by
  have hp : prime 5 = 11 := prime_5
  have hc : ((Finset.range 11).filter fun q => q.Prime ∧ 4 ∣ 11 + q ∧ ((11 + q) / 4).Prime).card = 0 := by
    decide +kernel
  simpa [a, hp] using hc

theorem prime_8 : prime 8 = 19 := by
  have h := nth_prime_eq 19 7 (by norm_num) (by decide +kernel)
  simpa using h

theorem zero_8 : a 8 = 0 := by
  have hp : prime 8 = 19 := prime_8
  have hc : ((Finset.range 19).filter fun q => q.Prime ∧ 4 ∣ 19 + q ∧ ((19 + q) / 4).Prime).card = 0 := by
    decide +kernel
  simpa [a, hp] using hc

theorem prime_14 : prime 14 = 43 := by
  have h := nth_prime_eq 43 13 (by norm_num) (by decide +kernel)
  simpa using h

theorem zero_14 : a 14 = 0 := by
  have hp : prime 14 = 43 := prime_14
  have hc : ((Finset.range 43).filter fun q => q.Prime ∧ 4 ∣ 43 + q ∧ ((43 + q) / 4).Prime).card = 0 := by
    decide +kernel
  simpa [a, hp] using hc

theorem prime_19 : prime 19 = 67 := by
  have h := nth_prime_eq 67 18 (by norm_num) (by decide +kernel)
  simpa using h

theorem zero_19 : a 19 = 0 := by
  have hp : prime 19 = 67 := prime_19
  have hc : ((Finset.range 67).filter fun q => q.Prime ∧ 4 ∣ 67 + q ∧ ((67 + q) / 4).Prime).card = 0 := by
    decide +kernel
  simpa [a, hp] using hc

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397208.main := by
  intro h1 h2
  refine ⟨?_, h2⟩
  intro n hn
  constructor
  · intro hz
    by_contra hmem
    exact h1 n hn hmem hz
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · have hn1 : n = 1 := prime_inj hn (by norm_num) (by rw [h, prime_1])
      rw [hn1]
      exact zero_1
    · have hn2 : n = 2 := prime_inj hn (by norm_num) (by rw [h, prime_2])
      rw [hn2]
      exact zero_2
    · have hn5 : n = 5 := prime_inj hn (by norm_num) (by rw [h, prime_5])
      rw [hn5]
      exact zero_5
    · have hn8 : n = 8 := prime_inj hn (by norm_num) (by rw [h, prime_8])
      rw [hn8]
      exact zero_8
    · have hn14 : n = 14 := prime_inj hn (by norm_num) (by rw [h, prime_14])
      rw [hn14]
      exact zero_14
    · have hn19 : n = 19 := prime_inj hn (by norm_num) (by rw [h, prime_19])
      rw [hn19]
      exact zero_19

end OMA.R_oeis_a397208_R1
