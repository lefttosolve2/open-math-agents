import OMAReductions.R_oeis_a338019_R1_H2_R1

namespace OMA.R_oeis_a338019_R1_H2_R1_H2_R1

/-- The extension from 451 through 40000. -/
def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 40000 → ¬ 8 ∣ n →
  ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
    0 < 3*x + 10*y + 36*z ∧ IsSquare (3*x + 10*y + 36*z)

/-- The remaining inputs beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 40000 < n → ¬ 8 ∣ n →
  ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
    0 < 3*x + 10*y + 36*z ∧ IsSquare (3*x + 10*y + 36*z)

theorem main : H1 → H2 → OMA.R_oeis_a338019_R1_H2_R1.H2 := by
  intro first rest n hlo hn
  exact (le_or_gt n 40000).elim (fun h => first n hlo h hn) (fun h => rest n h hn)

end OMA.R_oeis_a338019_R1_H2_R1_H2_R1
