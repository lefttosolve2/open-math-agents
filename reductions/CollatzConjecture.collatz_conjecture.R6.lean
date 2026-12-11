import FormalConjectures.Wikipedia.CollatzConjecture

-- Reduction CollatzConjecture.collatz_conjecture.R6 of the Collatz Conjecture ($1,000,000)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Terras Stopping-Time & Mod-4 Congruence Reduction of the Collatz Conjecture

Reduces the Collatz Conjecture (`∀ n > 0, ∃ m, collatzStep^[m] n = 1`) into two exact steps:

1. `H1`: **Strong-Induction Stopping-Time & Mod-4 Elimination Bridge** — proves unconditionally:
   (a) every `n ≥ 2` with `n % 4 ≠ 3` (i.e. 75% of all integers: even `n` in 1 step, and
       `n ≡ 1 (mod 4)` in 3 steps `4k+1 → 12k+4 → 6k+2 → 3k+1 < 4k+1`) drops strictly below `n`,
       and
   (b) if every `n ≥ 2` drops strictly below `n` under iteration of `collatzStep`, then every
       `n > 0` reaches `1` (by strong induction on `n`).
2. `H2`: **Finite Stopping-Time Core for `n ≡ 3 (mod 4)`** — every `n ≥ 2` with `n % 4 = 3`
   eventually drops strictly below `n`: `∃ m, collatzStep^[m] n < n`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R6

open CollatzConjecture

/-- Mod-4 elimination (`n % 4 ≠ 3` drops strictly below `n` in `≤ 3` steps) and strong-induction
stopping-time bridge to `collatz_conjecture`. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → n % 4 ≠ 3 → ∃ m : ℕ, collatzStep^[m] n < n) ∧
  ((∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, collatzStep^[m] n < n) →
    ∀ n : ℕ, n > 0 → ∃ m : ℕ, collatzStep^[m] n = 1)

/-- Finite stopping-time core for `n ≡ 3 (mod 4)`: every `n ≥ 2` with `n % 4 = 3` eventually
drops strictly below `n` under `collatzStep`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 4 = 3 → ∃ m : ℕ, collatzStep^[m] n < n

theorem main : H1 → H2 → type_of% @CollatzConjecture.collatz_conjecture := by
  rintro ⟨hmod4, hind⟩ h2
  refine hind (fun n hn2 => ?_)
  by_cases h3 : n % 4 = 3
  · exact h2 n hn2 h3
  · exact hmod4 n hn2 h3

end OMA.R_CollatzConjecture_collatz_conjecture_R6
