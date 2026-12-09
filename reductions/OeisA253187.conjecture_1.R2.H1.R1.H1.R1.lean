import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R1
import Mathlib

/-!
# Step `OeisA253187…R2.H1.R1.H1.R1`: refine the residue from mod 24 to mod 48

`H1` of that reduction is a three-square representation claim for primes in a fixed residue class:

    ∀ d, Squarefree d → d % 24 = 7 → Prime d → d ∉ {7,31,103,439,871,1615,1879,1951} →
      ∃ a b c, a % 6 = 5 ∧ b % 6 = 1 ∧ 2a² + 2b² + 3c² = d

The hypothesis `d % 24 = 7` says `d ≡ 7 (mod 8)` and `d ≡ 1 (mod 3)`. Refining to **mod 48** splits that class in
two:

* `H1` — `d % 48 = 7`, i.e. `d ≡ 7 (mod 16)`;
* `H2` — `d % 48 ≠ 7`, which under `d % 24 = 7` forces `d % 48 = 31`, i.e. `d ≡ 15 (mod 16)`.

The two sub-classes are nonempty and reachable after the eight exclusions (`d = 103 ≡ 7` and `d = 439 ≡ 7` give the
first; `d = 31 ≡ 31` and `d = 871 ≡ 31` give the second), and together they exhaust `d % 24 = 7`.

The refinement matters because the representation `2a² + 2b² + 3c² = d` constrains `d` modulo `16` through the
squares: `2a² + 2b² + 3c²` takes different values mod `16` for `d ≡ 7` and `d ≡ 15`, so the congruences on `a` and
`b` (`a ≡ 5`, `b ≡ 1` mod 6) interact differently in the two cases. `main` supplies the case by `by_cases`.
-/

-- Reduction OeisA253187.conjecture_1.R2.H1.R1.H1.R1 of step OeisA253187.conjecture_1.R2.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H1_R1

/-- The residue `d ≡ 7 (mod 48)`. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → Nat.Prime d →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) → d % 48 = 7 →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

/-- The residue `d ≡ 31 (mod 48)`. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → Nat.Prime d →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) → d % 48 ≠ 7 →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_1_R2_H1_R1.H1 := by
  intro h1 h2 d hsq h24 hp hex
  by_cases h : d % 48 = 7
  · exact h1 d hsq h24 hp hex h
  · exact h2 d hsq h24 hp hex h

end OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H1_R1
