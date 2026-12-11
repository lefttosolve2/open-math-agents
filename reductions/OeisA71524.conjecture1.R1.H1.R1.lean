import OMAReductions.R_OeisA71524_conjecture1_R1

-- Reduction OeisA71524.conjecture1.R1.H1.R1 of step OeisA71524.conjecture1.R1.H1
-- Credit: @zim07

/-! Split the even-order step by range. The blocks of order 201 to 450 are a finite computation
(one modular column-elimination certificate covers every leading block at once); the orders above 450
remain the open part. -/

namespace OMA.R_OeisA71524_conjecture1_R1_H1_R1

/-- The even-order blocks of order 201 to 450 are nonsingular (a finite check). -/
def H1 : Prop := ∀ m : ℕ, 201 ≤ m → m ≤ 450 →
  Matrix.det (fun (i j : Fin m) => if ((2*i.val+1)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ≠ 0

/-- The even-order blocks of every order above 450 are nonsingular (the open tail). -/
def H2 : Prop := ∀ m : ℕ, 450 < m →
  Matrix.det (fun (i j : Fin m) => if ((2*i.val+1)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA71524_conjecture1_R1.H1 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 450
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_OeisA71524_conjecture1_R1_H1_R1
