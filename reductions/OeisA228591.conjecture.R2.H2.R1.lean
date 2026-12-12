import OMAReductions.R_OeisA228591_conjecture_R2

-- Reduction OeisA228591.conjecture.R2.H2.R1 of step OeisA228591.conjecture.R2.H2
-- Credit: @zim07

/-! Split the step by range. The orders `15 < n ≤ 300` (blocks of size 8 to 150 in both parities) are a
finite computation, done by a modular column-elimination certificate for each parity; the orders above
300 remain the open part. -/

namespace OMA.R_OeisA228591_conjecture_R2_H2_R1

/-- The orders from 16 to 300: a finite check. -/
def H1 : Prop := ∀ n : ℕ, 15 < n → n ≤ 300 →
  let hd : ℤ := if n % 2 = 0 then
      Matrix.det (Matrix.of (fun i j : Fin (n / 2) =>
        if (2 * i.val + 2 * j.val + 3).Prime then (0 : ℤ) else 1))
    else
      Matrix.det (Matrix.of (fun i j : Fin ((n - 1) / 2) =>
        if (2 * i.val + 2 * j.val + 5).Prime then (0 : ℤ) else 1))
  hd ≠ 0

/-- The orders above 300: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 300 < n →
  let hd : ℤ := if n % 2 = 0 then
      Matrix.det (Matrix.of (fun i j : Fin (n / 2) =>
        if (2 * i.val + 2 * j.val + 3).Prime then (0 : ℤ) else 1))
    else
      Matrix.det (Matrix.of (fun i j : Fin ((n - 1) / 2) =>
        if (2 * i.val + 2 * j.val + 5).Prime then (0 : ℤ) else 1))
  hd ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA228591_conjecture_R2.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_OeisA228591_conjecture_R2_H2_R1
