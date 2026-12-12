import OMAReductions.R_oeis_a227759_R1_H2_R1_H1_R1

/-!
Use the parity of the divisor sum and its odd part to restrict possible
zeros at positive odd nonprimes.
-/

namespace OMA.R_oeis_a227759_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction OMA.S_oeis_a227759

private def candidate (n : ℕ) : Prop :=
  let s := sigma 1 n
  (IsSquare n ∧ Odd s ∧ ¬ IsSquare s ∧ ¬ s.Prime) ∨
  (∃ a r : ℕ, 0 < a ∧ Odd r ∧ 2 * 2^a < r ∧
    s = 2^a * r^2 ∧ n + 1 < s ∧ s < 2*n ∧
    (2 * 2^a - 1) * (r^2 + r + 1) ≤ n + s)

/-- Every zero at an odd composite index satisfies the divisor-sum constraints. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → f n = 0 → candidate n

/-- Exclude zeros among the two surviving types of odd composite index. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → candidate n → f n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a227759_R1_H2_R1_H1_R1.H2 := by
  intro shape residual n hn ho hnp hz
  by_cases h : 1 < n
  · exact residual n h ho hnp (shape n h ho hnp hz) hz
  · have hn1 : n = 1 := by omega
    subst n
    norm_num [f, sigma_one] at hz

end OMA.R_oeis_a227759_R1_H2_R1_H1_R1_H2_R1
