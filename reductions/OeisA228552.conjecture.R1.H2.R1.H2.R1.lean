import OMAReductions.R_OeisA228552_conjecture_R1_H2_R1

-- Reduction OeisA228552.conjecture.R1.H2.R1.H2.R1 of step OeisA228552.conjecture.R1.H2.R1.H2
-- Credit: @zim07

/-! Split the odd-block step by range. The orders `200 ≤ k ≤ 500` are a finite computation (one modular
column-elimination certificate covers every leading block of order 8 to 500 of the `500 × 500` matrix
`[2(i+j)+5 prime]` at once); the orders above 500 remain the open part. -/

namespace OMA.R_OeisA228552_conjecture_R1_H2_R1_H2_R1

/-- The orders from 200 to 500: a finite check. -/
def H1 : Prop :=
  ∀ k : ℕ, 200 ≤ k → k ≤ 500 →
    Matrix.det (fun i j : Fin k => if Nat.Prime (2 * (i.val + j.val) + 5) then (1 : ℤ) else 0) ≠ 0

/-- The orders above 500: the open tail. -/
def H2 : Prop :=
  ∀ k : ℕ, 500 < k →
    Matrix.det (fun i j : Fin k => if Nat.Prime (2 * (i.val + j.val) + 5) then (1 : ℤ) else 0) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA228552_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 500
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_OeisA228552_conjecture_R1_H2_R1_H2_R1
