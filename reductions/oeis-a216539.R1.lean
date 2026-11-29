import OMAStatements.S_oeis_a216539

-- Reduction oeis-a216539.R1 of A216539: primes with no 3-term arithmetic progression of primes ending with them.
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: 37 has no 3-term AP of primes ending at it (only differences d ≤ 18 matter,
-- since 37 - 2d = 0 otherwise). What remains: every prime p > 37 ends one, split into a
-- finite range (H1) and the tail (H2).

namespace OMA.R_oeis_a216539_R1

/-- Finite range: every prime `37 < p < 10^6` ends a 3-term arithmetic progression of primes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 37 < p → p < 10 ^ 6 →
    ∃ d : ℕ, 0 < d ∧ (p - d).Prime ∧ (p - 2 * d).Prime

/-- Tail: every prime `p ≥ 10^6` ends a 3-term arithmetic progression of primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 6 ≤ p →
    ∃ d : ℕ, 0 < d ∧ (p - d).Prime ∧ (p - 2 * d).Prime

open OMA.S_oeis_a216539

theorem hasAP_iff (p : ℕ) :
    HasAP 3 p ↔ ∃ d : ℕ, 0 < d ∧ p.Prime ∧ (p - d).Prime ∧ (p - 2 * d).Prime := by
  constructor
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, by simpa using h 0 (by norm_num), by simpa using h 1 (by norm_num),
      by simpa [mul_comm] using h 2 (by norm_num)⟩
  · rintro ⟨d, hd, h0, h1, h2⟩
    refine ⟨d, hd, fun i hi => ?_⟩
    interval_cases i
    · simpa using h0
    · simpa using h1
    · simpa [mul_comm] using h2

theorem thirtyseven_mem : 37 ∈ NoAPPrimes 3 := by
  refine ⟨by norm_num, ?_⟩
  rw [hasAP_iff]
  rintro ⟨d, hd, -, h1, h2⟩
  by_cases hd19 : d < 19
  · revert h1 h2; revert hd; revert d; decide
  · have : 37 - 2 * d = 0 := by omega
    rw [this] at h2
    exact Nat.not_prime_zero h2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216539.main := by
  intro h1 h2
  refine ⟨thirtyseven_mem, ?_⟩
  rintro p ⟨hp, hno⟩
  by_contra hle
  have hlt : 37 < p := not_le.mp hle
  apply hno
  rw [hasAP_iff]
  obtain ⟨d, hd, hd1, hd2⟩ :=
    if hs : p < 10 ^ 6 then h1 p hp hlt hs else h2 p hp (not_lt.mp hs)
  exact ⟨d, hd, hp, hd1, hd2⟩

end OMA.R_oeis_a216539_R1
