import OMAReductions.R_oeis_a291624_R1_H2_R1

namespace OMA.R_oeis_a291624_R1_H2_R1_H2_R1

/-- The extension from 401 through 40000. -/
def H1 : Prop := ∀ n : ℕ, 400 < n → n ≤ 40000 → ¬ 4 ∣ n →
  ∃ x y z w : ℕ, x^2 + y^2 + z^2 + w^2 = n ∧ Nat.Prime (x + 2*y + 5*z) ∧
    Nat.Prime (x + 2*y + 5*z - 2) ∧ Nat.Prime (x + 2*y + 5*z + 4)

/-- The remaining inputs beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 40000 < n → ¬ 4 ∣ n →
  ∃ x y z w : ℕ, x^2 + y^2 + z^2 + w^2 = n ∧ Nat.Prime (x + 2*y + 5*z) ∧
    Nat.Prime (x + 2*y + 5*z - 2) ∧ Nat.Prime (x + 2*y + 5*z + 4)

theorem main : H1 → H2 → OMA.R_oeis_a291624_R1_H2_R1.H2 := by
  intro first rest n hlo _ hn
  exact (le_or_gt n 40000).elim (fun h => first n hlo h hn) (fun h => rest n h hn)

end OMA.R_oeis_a291624_R1_H2_R1_H2_R1
