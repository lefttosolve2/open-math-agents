import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1

/-!
# The inputs from 300000 to 399999, cut by file size

Each input needs its own Pocklington certificate (about 110 bytes of certificate text). A
leaf file is limited to 512 KiB by the lint, and at this size certificates are slow to find
(about one input per second). So the range is cut into a first interval of 2000 inputs (a
finite certificate check that fits in one file) and three further intervals 302000..329999,
330000..359999, 360000..399999, each again a finite check that can be cut the same way.
`main` is the case split.
-/

-- Reduction OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H3.R1 of step OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H3
-- Credit: @survexman

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H3_R1

/-- The inputs from 300000 to 301999. -/
def H1 : Prop :=
  ∀ n : ℕ, 300000 ≤ n → n ≤ 301999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 302000 to 329999. -/
def H2 : Prop :=
  ∀ n : ℕ, 302000 ≤ n → n ≤ 329999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 330000 to 359999. -/
def H3 : Prop :=
  ∀ n : ℕ, 330000 ≤ n → n ≤ 359999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 360000 to 399999. -/
def H4 : Prop :=
  ∀ n : ℕ, 360000 ≤ n → n ≤ 399999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases c1 : n ≤ 301999
  · exact h1 n hlo c1
  · by_cases c2 : n ≤ 329999
    · exact h2 n (by omega) c2
    · by_cases c3 : n ≤ 359999
      · exact h3 n (by omega) c3
      · exact h4 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H3_R1
