import Mathlib

/-!
# Increasing integral sequence of intermediate growth which is periodic modulo almost all primes

Source: Roland Bacher, MathOverflow question 212062 (July 2015),
https://mathoverflow.net/questions/212062 (CC BY-SA 3.0). Formalization: @AndrewG179.
Intermediate growth means faster than every fixed polynomial, but eventually less
than `(1+ε)^n` for every positive real ε. Periodicity is from the start, not merely
eventual. The finite exceptions may be arbitrary primes. We use nonnegative integer
values, which suffice for the increasing example sought.
-/
namespace OMA.S_mo_212062

theorem main : ∃ a : ℕ → ℕ, StrictMono a ∧
    (∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, n^d < a n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (a n : ℝ) < (1+ε)^n) ∧
    {p : ℕ | p.Prime ∧ ¬ ∃ T : ℕ, 0 < T ∧ ∀ n, a (n+T) ≡ a n [MOD p]}.Finite := by
  sorry

end OMA.S_mo_212062
