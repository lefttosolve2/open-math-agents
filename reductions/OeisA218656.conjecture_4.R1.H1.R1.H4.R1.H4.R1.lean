import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1

/-!
# The inputs from 400000 to 499999, cut by file size

Each input needs its own Pocklington certificate (about 110 bytes of certificate text). A
leaf file is limited to 512 KiB by the lint, and at this size certificates are slow to find
(about one input per second). So the range is cut into a first interval of 2000 inputs (a
finite certificate check that fits in one file) and three further intervals 402000..429999,
430000..459999, 460000..499999, each again a finite check that can be cut the same way.
`main` is the case split.
-/

-- Reduction OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H4.R1 of step OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H4
-- Credit: @survexman

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H4_R1

/-- The inputs from 400000 to 401999. -/
def H1 : Prop :=
  ∀ n : ℕ, 400000 ≤ n → n ≤ 401999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 402000 to 429999. -/
def H2 : Prop :=
  ∀ n : ℕ, 402000 ≤ n → n ≤ 429999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 430000 to 459999. -/
def H3 : Prop :=
  ∀ n : ℕ, 430000 ≤ n → n ≤ 459999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 460000 to 499999. -/
def H4 : Prop :=
  ∀ n : ℕ, 460000 ≤ n → n ≤ 499999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases c1 : n ≤ 401999
  · exact h1 n hlo c1
  · by_cases c2 : n ≤ 429999
    · exact h2 n (by omega) c2
    · by_cases c3 : n ≤ 459999
      · exact h3 n (by omega) c3
      · exact h4 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H4_R1
