import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1

/-!
# The inputs from 8000 to 19999, cut by file size

Each input needs its own Pocklington certificate. The certificates for all 12000 inputs make a
proof file of about 1.06 MB, but the lint accepts at most 512 KiB. So the range is cut into three
consecutive intervals of 4000 inputs, each a finite certificate check of about 350 KB.
`main` is the case split.
-/

-- Reduction OeisA218656.conjecture_4.R1.H1.R1.H3.R1.H1.R1 of step OeisA218656.conjecture_4.R1.H1.R1.H3.R1.H1
-- Credit: @survexman

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1_H1_R1

/-- The inputs from 8000 to 11999. -/
def H1 : Prop :=
  ∀ n : ℕ, 8000 ≤ n → n ≤ 11999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 12000 to 15999. -/
def H2 : Prop :=
  ∀ n : ℕ, 12000 ≤ n → n ≤ 15999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 16000 to 19999. -/
def H3 : Prop :=
  ∀ n : ℕ, 16000 ≤ n → n ≤ 19999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 n hlo hhi
  by_cases c1 : n ≤ 11999
  · exact h1 n hlo c1
  · by_cases c2 : n ≤ 15999
    · exact h2 n (by omega) c2
    · exact h3 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1_H1_R1
