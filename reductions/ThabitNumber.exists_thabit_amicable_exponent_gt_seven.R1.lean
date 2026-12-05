import FormalConjectures.Wikipedia.ThabitNumber

open ThabitNumber

-- Reduction ThabitNumber.exists_thabit_amicable_exponent_gt_seven.R1
-- Credit: @DiscoCharlie

namespace OMA.R_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1

/--
Modular sieve equivalence for Thābit ibn Qurra amicable exponents $n > 7$:
prime-divisibility obstructions at primes $5, 7, 13$ together with the composite check
$K_{10} = 3071 = 37 \cdot 83$ force every qualifying exponent to satisfy $n \ge 16$ and
$n \equiv 4, 7,$ or $11 \pmod{12}$.
-/
def H1 : Prop :=
  (∃ n > 7, (thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
    (9 * 2 ^ (2 * n - 1) - 1).Prime) ↔
  (∃ n : ℕ, 16 ≤ n ∧ (n % 12 = 4 ∨ n % 12 = 7 ∨ n % 12 = 11) ∧
    (3 * 2 ^ (n - 1) - 1).Prime ∧ (3 * 2 ^ n - 1).Prime ∧
    (9 * 2 ^ (2 * n - 1) - 1).Prime)

/--
Remaining open conjecture after the mod-$12$ sieve: there exists $n \ge 16$ with
$n \equiv 4, 7,$ or $11 \pmod{12}$ such that $3 \cdot 2^{n-1} - 1$, $3 \cdot 2^n - 1$, and
$9 \cdot 2^{2n-1} - 1$ are simultaneously prime.
-/
def H2 : Prop :=
  ∃ n : ℕ, 16 ≤ n ∧ (n % 12 = 4 ∨ n % 12 = 7 ∨ n % 12 = 11) ∧
    (3 * 2 ^ (n - 1) - 1).Prime ∧ (3 * 2 ^ n - 1).Prime ∧
    (9 * 2 ^ (2 * n - 1) - 1).Prime

theorem main : H1 → H2 → type_of% @ThabitNumber.exists_thabit_amicable_exponent_gt_seven :=
  fun h1 h2 => h1.mpr h2

end OMA.R_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1
