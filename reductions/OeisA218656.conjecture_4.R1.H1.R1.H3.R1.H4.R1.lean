import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1

/-!
# The inputs from 70000 to 99999, cut by file size

Each input needs its own Pocklington certificate. A leaf file holding the certificates for
4000 inputs is about 400 KB, and the lint accepts at most 512 KiB per file. So the range is cut
into a first interval of 4000 inputs (a finite certificate check that fits in one file) and
three further intervals 74000..81999, 82000..89999, 90000..99999, each again a finite check
that can be cut the same way. `main` is the case split.
-/

-- Reduction OeisA218656.conjecture_4.R1.H1.R1.H3.R1.H4.R1 of step OeisA218656.conjecture_4.R1.H1.R1.H3.R1.H4
-- Credit: @survexman

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1_H4_R1

/-- The inputs from 70000 to 73999. -/
def H1 : Prop :=
  ∀ n : ℕ, 70000 ≤ n → n ≤ 73999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 74000 to 81999. -/
def H2 : Prop :=
  ∀ n : ℕ, 74000 ≤ n → n ≤ 81999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 82000 to 89999. -/
def H3 : Prop :=
  ∀ n : ℕ, 82000 ≤ n → n ≤ 89999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 90000 to 99999. -/
def H4 : Prop :=
  ∀ n : ℕ, 90000 ≤ n → n ≤ 99999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases c1 : n ≤ 73999
  · exact h1 n hlo c1
  · by_cases c2 : n ≤ 81999
    · exact h2 n (by omega) c2
    · by_cases c3 : n ≤ 89999
      · exact h3 n (by omega) c3
      · exact h4 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1_H4_R1
