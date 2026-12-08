import OMAStatements.S_oeis_a373888

-- Reduction oeis-a373888.R1 of A373888: a(n) is the length of the longest arithmetic progression of primes ending with prime(n).
-- Credit: @perturbedmuffin
-- Idea: a(n) >= 3 says that p = prime(n) ends a progression of three primes q < r < p, i.e. there is a
-- prime r with p/2 < r < p and q = 2r - p prime (common difference p - r). main builds HasAP p 3 from
-- such an r and concludes 3 <= a n by Nat.le_findGreatest; prime(13) = nth Nat.Prime 12 = 41 (via
-- Nat.count Nat.Prime 41 = 12) and monotonicity of nth give p >= 41 for n >= 13. The arithmetic core
-- "every prime p >= 41 is 2r - q with primes q < r < p" is split into
--   H1 (finite): primes 41 <= p <= 1000;
--   H2 (open, binary Goldbach-type): primes p > 1000.
-- A sieve to 10^6 finds such an r for every prime 41 <= p <= 10^6 (the exceptions below 41 are
-- 2, 3, 5, 13, 37, matching the bound n >= 13).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a373888_R1
open OMA.S_oeis_a373888

/-- `q = 2r - p < r < p` is a progression of three primes ending at `p`. -/
private theorem hasAP_of {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h1 : p < 2 * r) (h2 : r < p)
    (hq : (2 * r - p).Prime) : HasAP p 3 := by
  refine ⟨p - r, Finset.mem_range.mpr (by omega), by omega, ?_⟩
  intro j hj
  interval_cases j
  · exact ⟨by simpa using hp.pos, by simpa using hp⟩
  · refine ⟨by omega, ?_⟩
    rw [show p - 1 * (p - r) = r by omega]
    exact hr
  · refine ⟨by omega, ?_⟩
    rw [show p - 2 * (p - r) = 2 * r - p by omega]
    exact hq

private theorem nth_prime_twelve : Nat.nth Nat.Prime 12 = 41 := by
  have h : Nat.count Nat.Prime 41 = 12 := by decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 41 ≤ p → p ≤ 1000 →
    ∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ r < p ∧ (2 * r - p).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p →
    ∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ r < p ∧ (2 * r - p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373888.main := by
  intro h1 h2 n hn
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime (n - 1)
  have h41 : 41 ≤ Nat.nth Nat.Prime (n - 1) := by
    rw [← nth_prime_twelve]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  obtain ⟨r, hr, hr1, hr2, hq⟩ : ∃ r : ℕ, r.Prime ∧ Nat.nth Nat.Prime (n - 1) < 2 * r ∧
      r < Nat.nth Nat.Prime (n - 1) ∧ (2 * r - Nat.nth Nat.Prime (n - 1)).Prime := by
    by_cases hP : Nat.nth Nat.Prime (n - 1) ≤ 1000
    · exact h1 _ hp h41 hP
    · exact h2 _ hp (by omega)
  unfold a
  exact Nat.le_findGreatest (by omega) (hasAP_of hp hr hr1 hr2 hq)

end OMA.R_oeis_a373888_R1
