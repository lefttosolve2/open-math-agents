import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1

/-!
# The inputs from 20000 to 39999, cut by file size

Each input needs its own Pocklington certificate. A leaf file holding the certificates for
4000 inputs is about 400 KB, and the lint accepts at most 512 KiB per file. So the range is cut
into three intervals of 4000 inputs (each a finite certificate check that fits in one file) and
a last interval 32000..39999, which is again a finite check and can be cut the same way.
`main` is the case split.
-/

-- Reduction OeisA218656.conjecture_4.R1.H1.R1.H3.R1.H2.R1 of step OeisA218656.conjecture_4.R1.H1.R1.H3.R1.H2
-- Credit: @survexman

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1_H2_R1

/-- The inputs from 20000 to 23999. -/
def H1 : Prop :=
  ∀ n : ℕ, 20000 ≤ n → n ≤ 23999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 24000 to 27999. -/
def H2 : Prop :=
  ∀ n : ℕ, 24000 ≤ n → n ≤ 27999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 28000 to 31999. -/
def H3 : Prop :=
  ∀ n : ℕ, 28000 ≤ n → n ≤ 31999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 32000 to 39999. -/
def H4 : Prop :=
  ∀ n : ℕ, 32000 ≤ n → n ≤ 39999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases c1 : n ≤ 23999
  · exact h1 n hlo c1
  · by_cases c2 : n ≤ 27999
    · exact h2 n (by omega) c2
    · by_cases c3 : n ≤ 31999
      · exact h3 n (by omega) c3
      · exact h4 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1_H2_R1
