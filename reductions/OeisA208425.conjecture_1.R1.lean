import FormalConjectures.OEIS.«208425»

-- Reduction OeisA208425.conjecture_1.R1
-- Credit: @DiscoCharlie

/-!
# Pure Integer Divisibility Equivalence for OEIS A208425 Conjecture 1 (Zhi-Wei Sun)

Eliminates `ℚ` and `padicValRat` completely: for every prime $p \ge 5$ and $n \ge 1$,
$0 \le v_p((a(pn) - a(n)) / (pn)^3)$ holds if and only if
$p^{3(v_p(n) + 1)} \mid a(pn) - a(n)$ in $\mathbb{Z}$.
-/

namespace OMA.R_OeisA208425_conjecture_1_R1

open OeisA208425

/--
Exact equivalence converting `0 ≤ padicValRat p ((a (p * n) - a n) / (p * n) ^ 3)` into the
pure integer divisibility condition `((p : ℤ) ^ (3 * (padicValNat p n + 1))) ∣ (a (p * n) - a n)`
for primes $p \ge 5$ and $n \ge 1$.
-/
def H1 : Prop :=
  (∀ (p : ℕ), p.Prime → 3 < p → ∀ (n : ℕ), 0 < n →
    0 ≤ padicValRat p (((a (p * n) : ℚ) - (a n : ℚ)) / ((p * n : ℚ) ^ 3))) ↔
  (∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ (n : ℕ), 0 < n →
    ((p : ℤ) ^ (3 * (padicValNat p n + 1))) ∣ ((a (p * n) : ℤ) - (a n : ℤ)))

/--
Remaining open supercongruence purely in $\mathbb{Z}$: for every prime $p \ge 5$ and $n \ge 1$,
$p^{3(v_p(n) + 1)} \mid a(pn) - a(n)$.
-/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ (n : ℕ), 0 < n →
    ((p : ℤ) ^ (3 * (padicValNat p n + 1))) ∣ ((a (p * n) : ℤ) - (a n : ℤ))

theorem main : H1 → H2 → type_of% @OeisA208425.conjecture_1 :=
  fun h1 h2 => h1.mpr h2

end OMA.R_OeisA208425_conjecture_1_R1
