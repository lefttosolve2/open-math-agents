import OMAStatements.S_oeis_a355920

/-!
OEIS A355920, https://oeis.org/A355920
Credit: @munichconnection

Use only the primes with n dividing p - 1 at each exponent n. Descent sends
any exception to this set at a divisor of n. A comparison along each prime
factor of the quotient then suffices. The seed 4 is verified below.
-/

namespace OMA.R_oeis_a355920_R1

open OMA.S_oeis_a355920

/-- Finite-field descent, including exclusion of exponents one and two. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p ∈ exceptionalPrimes n,
    3 ≤ Nat.gcd n (p - 1) ∧ p ∈ exceptionalPrimes (Nat.gcd n (p - 1))

/-- The upper bound is needed only for primes congruent to one. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → BddAbove {a ∈ exceptionalPrimes n | n ∣ a - 1}

/-- Existence at odd prime exponents. -/
def H3 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d.Prime → Set.Nonempty {a ∈ exceptionalPrimes d | d ∣ a - 1}

/-- Compare the two sets of exceptional primes across one prime multiplier. -/
def H4 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ q : ℕ, q.Prime → ∀ p ∈ {a ∈ exceptionalPrimes d | d ∣ a - 1},
    ∃ r ∈ {a ∈ exceptionalPrimes (d * q) | (d * q) ∣ a - 1}, p ≤ r

lemma seed_four : Set.Nonempty {a ∈ exceptionalPrimes 4 | 4 ∣ a - 1} := by
  refine ⟨5, ⟨by decide, 3, ?_⟩, by decide⟩
  intro x y
  fin_cases x <;> fin_cases y <;> decide

lemma along_dvd (h : H4) (d : ℕ) (hd : 3 ≤ d) (p : ℕ)
    (hp : p ∈ {a ∈ exceptionalPrimes d | d ∣ a - 1})
    (n : ℕ) (hn : 0 < n) (hdn : d ∣ n) : ∃ r ∈ {a ∈ exceptionalPrimes n | n ∣ a - 1}, p ≤ r := by
  obtain ⟨k, rfl⟩ := hdn
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  clear hn
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · exact ⟨p, by simpa [h1] using hp, le_rfl⟩
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd h1
    have hl : k / q < k := Nat.div_lt_self hk hq.one_lt
    have hpos : 0 < k / q := Nat.div_pos (Nat.le_of_dvd hk hqk) hq.pos
    obtain ⟨r, hr, hpr⟩ := ih (k / q) hl hpos
    have hd' : 3 ≤ d * (k / q) := hd.trans (Nat.le_mul_of_pos_right d hpos)
    obtain ⟨s, hs, hrs⟩ := h _ hd' q hq r hr
    rw [mul_assoc, Nat.div_mul_cancel hqk] at hs
    exact ⟨s, hs, hpr.trans hrs⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a355920.main := by
  intro h1 h2 h3 h4 n hn
  have start : ∃ d : ℕ, 3 ≤ d ∧ d ∣ n ∧ Set.Nonempty {a ∈ exceptionalPrimes d | d ∣ a - 1} := by
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hn with h | ⟨d, hd, hdv, ho⟩
    · exact ⟨4, by decide, h, seed_four⟩
    · have hmin := hd.two_le
      obtain ⟨i, hi⟩ := ho
      have h3d : 3 ≤ d := by omega
      exact ⟨d, h3d, hdv, h3 d h3d hd⟩
  obtain ⟨d, hd, hdv, p, hp⟩ := start
  obtain ⟨r, hr, _⟩ := along_dvd h4 d hd p hp n (by omega) hdv
  have hmax := Nat.sSup_mem (s := {a ∈ exceptionalPrimes n | n ∣ a - 1}) ⟨r, hr⟩ (h2 n hn)
  refine ⟨sSup {a ∈ exceptionalPrimes n | n ∣ a - 1}, ⟨hmax.1, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨hg, hga⟩ := h1 n hn a ha
    obtain ⟨b, hb, hab⟩ := along_dvd h4 _ hg a ⟨hga, Nat.gcd_dvd_right _ _⟩
      n (by omega) (Nat.gcd_dvd_left _ _)
    exact hab.trans (le_csSup (h2 n hn) hb)
  · exact ((Nat.modEq_iff_dvd' hmax.1.1.one_lt.le).2 hmax.2).symm

end OMA.R_oeis_a355920_R1
