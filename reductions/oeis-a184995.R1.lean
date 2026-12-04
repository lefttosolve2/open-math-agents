import OMAStatements.S_oeis_a184995

-- Reduction oeis-a184995.R1 of A184995: Irregular triangle T, read by rows, in which row n lists the primes p <= n such that 2n-p is also prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A184995: a finite Goldbach verification plus a residue-class split of the tail

Row `n` of the irregular Goldbach triangle is nonempty exactly when `2n = p + q` with `p, q`
prime and `p ≤ n`: take `p` to be the smaller of the two summands.  The target is therefore the
binary Goldbach conjecture for the even integers `2n ≥ 4`.

This file proves it for every `n` with `2 ≤ n ≤ 3000` by computation (`decide +kernel` over a
`Finset.Icc`), using the bounded primality criterion `Nat.prime_def_le_sqrt`: the divisor
search only runs up to `√p` instead of up to `p`, which is what makes the kernel evaluation
cheap.  It also proves the infinite family `n` prime: then `p = n` works because `2n - n = n`.

The unproved tail is split by the residue class of `n` modulo `3`:

* `H1`, `n ≡ 0 (mod 3)`: then `2n ≡ 0 (mod 3)`, so for `p = 3` the complement `2n - 3` is
  divisible by `3` and greater than `3`; the prime `3` can never occur in a decomposition and
  the whole class has to be done with primes `≢ 0 (mod 3)`.
* `H2`, `n ≢ 0 (mod 3)`: here `2n - 3 ≢ 0 (mod 3)`, so the prime `3` is available and the
  class reduces (when `2n - 3` happens to be prime) to a single linear form.

This is the same residue-class split that was accepted for the companion triangle A103151.
Both classes remain open, but the finite range and all prime rows are removed.

*References:*
- [A184995](https://oeis.org/A184995)
- [A103151](https://oeis.org/A103151)
-/

namespace OMA.R_oeis_a184995_R1

/-- Bounded primality criterion: for `p ≥ 2` it suffices to exclude divisors up to `√p`.
(`Nat.prime_def_le_sqrt`, restated with a bounded quantifier so that it is decidable.) -/
private lemma prime_iff_test (p : ℕ) :
    p.Prime ↔ 2 ≤ p ∧ ∀ m ∈ Finset.Icc 2 p.sqrt, ¬ m ∣ p := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm => h m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 => h m (Finset.mem_Icc.mpr ⟨hm1, hm2⟩)⟩

set_option maxHeartbeats 20000000 in
/-- The finite check: every `n` in `[2, 3000]` has a prime `p ≤ n` with `2n - p` prime.
Stated with the bounded primality criterion of `prime_iff_test` so that `decide +kernel`
searches divisors only up to `√p`. -/
private lemma base_test :
    ∀ n ∈ Finset.Icc 2 3000, ∃ p ∈ Finset.range (n + 1),
      (2 ≤ p ∧ ∀ m ∈ Finset.Icc 2 p.sqrt, ¬ m ∣ p) ∧
      (2 ≤ 2 * n - p ∧ ∀ m ∈ Finset.Icc 2 (2 * n - p).sqrt, ¬ m ∣ (2 * n - p)) := by
  decide +kernel

/-- The finite part of the target, for every `n` with `2 ≤ n ≤ 3000`. -/
private lemma base (n : ℕ) (h2 : 2 ≤ n) (h3 : n ≤ 3000) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (2 * n - p).Prime := by
  obtain ⟨p, hp, hpp, hpq⟩ := base_test n (Finset.mem_Icc.mpr ⟨h2, h3⟩)
  have hp' : p < n + 1 := Finset.mem_range.mp hp
  exact ⟨p, (prime_iff_test p).mpr hpp, by omega, (prime_iff_test (2 * n - p)).mpr hpq⟩

/-- Rows with a prime index are nonempty: `p = n` and `2n - n = n`. -/
private lemma prime_case (n : ℕ) (hn : n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (2 * n - p).Prime := by
  have hn2 : 2 ≤ n := hn.two_le
  refine ⟨n, hn, le_refl n, ?_⟩
  have h : 2 * n - n = n := by omega
  rwa [h]

/-- The tail in the class `n ≡ 0 (mod 3)`, where the prime `3` is not available. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → 3 ∣ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (2 * n - p).Prime

/-- The tail in the classes `n ≢ 0 (mod 3)`, where `p = 3` may be used. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → ¬ 3 ∣ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (2 * n - p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a184995.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3000
  · exact base n hn hle
  · have hgt : 3000 < n := by omega
    by_cases hp : n.Prime
    · exact prime_case n hp
    · by_cases h3 : 3 ∣ n
      · exact h1 n hgt h3
      · exact h2 n hgt h3

end OMA.R_oeis_a184995_R1
