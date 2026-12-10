import OMAStatements.S_oeis_a369713

-- Reduction oeis-a369713.R3 of A369713: a(n) is the sum over all multiplicative partitions k of n of the absolute value of the Möbius function evaluated at k,n in the pos
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The literature splits along the arithmetic shape of `n`.  arXiv:2611.18194 proves a
polynomial bound on the absolute Möbius sum only when `n` has a *simple* prime factor,
that is a prime `p` with `p ∣ n` and `p ^ 2 ∤ n`.  The complementary case, where every
prime divisor occurs to exponent at least two, contains the prime powers `2 ^ K`; there the
exact data (a(2^50) ~ 2^55.8) is far from the trivial bounds, and no exponent is known.

This reduction states that split honestly: `H1` is the simple-prime-factor case, `H2` is
the case with no simple prime factor.  The two cases are complementary and exhaustive, so
a single exponent `max c1 c2` serves everywhere.
-/

namespace OMA.R_oeis_a369713_R3

open OMA.S_oeis_a369713

/-- arXiv:2611.18194: a polynomial bound when `n` has a simple prime factor, that is a
prime `p` with `p ∣ n` and `p ^ 2 ∤ n`. -/
def H1 : Prop := ∃ c : ℝ, ∀ n : ℕ, 0 < n →
  (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p * p ∣ n) →
  ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧
    (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) c

/-- The remaining case: every prime divisor of `n` occurs to exponent at least two. -/
def H2 : Prop := ∃ c : ℝ, ∀ n : ℕ, 0 < n →
  (¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p * p ∣ n) →
  ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧
    (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) c

private lemma rpow_le_rpow_of_le_exponent {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) :
    Real.rpow (n : ℝ) a ≤ Real.rpow (n : ℝ) b := by
  have hn1 : (1 : ℕ) ≤ n := by omega
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  exact Real.rpow_le_rpow_of_exponent_le h1 hab

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369713.main := by
  rintro ⟨c1, h1⟩ ⟨c2, h2⟩
  refine ⟨max c1 c2, fun n hn => ?_⟩
  by_cases hs : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p * p ∣ n
  · obtain ⟨mu, hmu, hle⟩ := h1 n hn hs
    exact ⟨mu, hmu, hle.trans (rpow_le_rpow_of_le_exponent hn (le_max_left c1 c2))⟩
  · obtain ⟨mu, hmu, hle⟩ := h2 n hn hs
    exact ⟨mu, hmu, hle.trans (rpow_le_rpow_of_le_exponent hn (le_max_right c1 c2))⟩

end OMA.R_oeis_a369713_R3
