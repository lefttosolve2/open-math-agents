import Mathlib
/-
# A272916: products of two Fibonacci or two Lucas numbers

Source: https://oeis.org/A272916

The sequence is the increasing union of the products `F_i * F_j` and
`L_i * L_j` (`i, j >= 1`), where `F` denotes the Fibonacci numbers
(`F_1 = F_2 = 1`) and `L` the Lucas numbers (`L_1 = 1`, `L_2 = 3`).
Its stated conjecture: whenever `c` and `d` are consecutive terms, the
difference `d - c` is again a term.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that conjecture directly over the defining set.  An independent
computation reproduced all `1000` published terms, and every one of the
`999` consecutive differences lay in the set.  The body remains `sorry`
pending human review.
-/
namespace OMA.S_oeis_a272916

/-- Fibonacci numbers with `fibn 1 = 1` and `fibn 2 = 1`. -/
def fibn : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibn (n + 1) + fibn n

/-- Lucas numbers with `lucas 1 = 1` and `lucas 2 = 3`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

def isFibProduct (m : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ m = fibn i * fibn j

def isLucasProduct (m : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ m = lucas i * lucas j

def isSeqTerm (m : ℕ) : Prop := isFibProduct m ∨ isLucasProduct m

theorem main :
    ∀ c d : ℕ, isSeqTerm c → isSeqTerm d → c < d →
      (∀ e : ℕ, isSeqTerm e → ¬ (c < e ∧ e < d)) →
        isSeqTerm (d - c) := by
  sorry

end OMA.S_oeis_a272916
