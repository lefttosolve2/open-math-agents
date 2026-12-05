import FormalConjectures.Wikipedia.SternPrime

open SternPrime

-- Reduction SternPrime.stern_primes_finite.R1
-- Credit: @DiscoCharlie

namespace OMA.R_SternPrime_stern_primes_finite_R1

/--
Structural equivalence for the finiteness of Stern primes incorporating the mod-$3$ obstruction:
whenever a prime $q \equiv 2 \pmod{3}$ admits a representation $q = p + 2b^2$ with $p$ prime and
$b \ge 1$, either $p = 3$ or $3 \mid b$.
-/
def H1 : Prop :=
  {q : ℕ | IsSternPrime q}.Finite ↔
  ∃ N : ℕ, ∀ q > N, q.Prime →
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime ∧
      (q % 3 = 2 → q - 2 * b ^ 2 = 3 ∨ 3 ∣ b)

/--
Remaining open conjecture: every sufficiently large prime $q$ admits $b \ge 1$ with
$2b^2 < q$, $q - 2b^2$ prime, and (when $q \equiv 2 \pmod 3$) either $q - 2b^2 = 3$ or $3 \mid b$.
-/
def H2 : Prop :=
  ∃ N : ℕ, ∀ q > N, q.Prime →
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime ∧
      (q % 3 = 2 → q - 2 * b ^ 2 = 3 ∨ 3 ∣ b)

theorem main : H1 → H2 → type_of% @SternPrime.stern_primes_finite :=
  fun h1 h2 => h1.mpr h2

end OMA.R_SternPrime_stern_primes_finite_R1
