import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1

/-!
# The inputs from 40000 to 69999, cut by file size

Each input needs its own Pocklington certificate. A leaf file holding the certificates for
4000 inputs is about 400 KB, and the lint accepts at most 512 KiB per file. So the range is cut
into a first interval of 4000 inputs (a finite certificate check that fits in one file) and
three further intervals 44000..51999, 52000..59999, 60000..69999, each again a finite check
that can be cut the same way. `main` is the case split.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1_H3_R1

/-- The inputs from 40000 to 43999. -/
def H1 : Prop :=
  ∀ n : ℕ, 40000 ≤ n → n ≤ 43999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 44000 to 51999. -/
def H2 : Prop :=
  ∀ n : ℕ, 44000 ≤ n → n ≤ 51999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 52000 to 59999. -/
def H3 : Prop :=
  ∀ n : ℕ, 52000 ≤ n → n ≤ 59999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 60000 to 69999. -/
def H4 : Prop :=
  ∀ n : ℕ, 60000 ≤ n → n ≤ 69999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases c1 : n ≤ 43999
  · exact h1 n hlo c1
  · by_cases c2 : n ≤ 51999
    · exact h2 n (by omega) c2
    · by_cases c3 : n ≤ 59999
      · exact h3 n (by omega) c3
      · exact h4 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1_H3_R1
