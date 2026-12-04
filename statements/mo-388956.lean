import Mathlib

/-!
# A common prime in two Bernoulli numerators

The source asks, among its arithmetic questions, whether the numerators of
$|B_{2\ell}|/(4\ell)$ and $|B_{4\ell}|/(8\ell)$ are always coprime. This states the
existence of a counterexample, the answer suggested in the post.

The index $\ell$ is a positive integer. Mathlib's rational numerator is in lowest terms,
and its absolute value gives the natural-number numerator used in the coprimality test.
The Bernoulli-number sign convention at index one is immaterial at the two positive even indices.

Source [MathOverflow 388956](https://mathoverflow.net/questions/388956).
-/

namespace OMA.S_mo_388956

def bernoulliNumerator (k : ℕ) : ℕ :=
  (bernoulli k / (2 * (k : ℚ))).num.natAbs

theorem main :
    ∃ l : ℕ, 0 < l ∧
      ¬ Nat.Coprime (bernoulliNumerator (2 * l)) (bernoulliNumerator (4 * l)) := by
  sorry

end OMA.S_mo_388956
