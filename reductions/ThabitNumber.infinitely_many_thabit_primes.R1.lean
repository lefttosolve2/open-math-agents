import FormalConjectures.Wikipedia.ThabitNumber

open ThabitNumber

-- Reduction ThabitNumber.infinitely_many_thabit_primes.R1
-- Credit: @DiscoCharlie

namespace OMA.R_ThabitNumber_infinitely_many_thabit_primes_R1

/--
Modular-sieve equivalence for infinitely many Thabit primes: prime-divisibility obstructions at
$5, 11,$ and $13$ exclude all $n > 2$ with $n \equiv 1 \pmod{4}$, $n \equiv 2 \pmod{10}$, or
$n \equiv 8 \pmod{12}$.
-/
def H1 : Prop :=
  {n : ℕ | (thabitNumber n).Prime}.Infinite ↔
  ∀ N : ℕ, ∃ n > N, n % 4 ≠ 1 ∧ n % 10 ≠ 2 ∧ n % 12 ≠ 8 ∧ (3 * 2 ^ n - 1).Prime

/--
Remaining open conjecture: for every $N \in \mathbb{N}$ there exists $n > N$ avoiding the
excluded residue classes $n \equiv 1 \pmod 4$, $n \equiv 2 \pmod{10}$, and $n \equiv 8 \pmod{12}$
such that $3 \cdot 2^n - 1$ is prime.
-/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n > N, n % 4 ≠ 1 ∧ n % 10 ≠ 2 ∧ n % 12 ≠ 8 ∧ (3 * 2 ^ n - 1).Prime

theorem main : H1 → H2 → type_of% @ThabitNumber.infinitely_many_thabit_primes :=
  fun h1 h2 => h1.mpr h2

end OMA.R_ThabitNumber_infinitely_many_thabit_primes_R1
