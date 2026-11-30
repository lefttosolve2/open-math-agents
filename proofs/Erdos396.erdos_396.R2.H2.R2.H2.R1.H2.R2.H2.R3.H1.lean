import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R3.H1.

Doubling commutes with floor division up to an error: writing `n = p ^ j * q + r` with
`q = n / p ^ j` and `r < p ^ j` gives `2 * n = p ^ j * (2 * q) + 2 * r`, so the quotient of
`2 * n` by `p ^ j` is at least `2 * q`. This is the inequality `2 * (n / p ^ j) ≤ (2 * n) / p ^ j`.
-/

namespace OMA.StepDiv2

/-- `2 * (n / p ^ j) ≤ (2 * n) / p ^ j` for `0 < p`. -/
lemma two_mul_div_le (n p j : ℕ) (hp : 0 < p) :
    2 * (n / p ^ j) ≤ (2 * n) / p ^ j := by
  have hpos : 0 < p ^ j := pow_pos hp j
  have hmul : p ^ j * (2 * (n / p ^ j)) ≤ 2 * n := by
    have h := Nat.div_mul_le_self n (p ^ j)
    calc p ^ j * (2 * (n / p ^ j)) = 2 * (n / p ^ j * p ^ j) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 h
  calc 2 * (n / p ^ j) = p ^ j * (2 * (n / p ^ j)) / p ^ j := (Nat.mul_div_right _ hpos).symm
    _ ≤ (2 * n) / p ^ j := Nat.div_le_div_right hmul

end OMA.StepDiv2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R3.H1 :=
  fun n p j hp => OMA.StepDiv2.two_mul_div_le n p j hp
