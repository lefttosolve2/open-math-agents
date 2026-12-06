import OMAReductions.R_oeis_a205531_R1

/-! A square denominator cannot meet the Kronecker condition. -/

namespace OMA.R_oeis_a205531_R1_H2_R1

open OMA.S_oeis_a205531

/-- No square, including zero, admits an Underwood witness. -/
def H1 : Prop := ∀ m y : ℕ, ¬ IsUnderwoodWitness (m ^ 2) y

/-- A witness on a nonsquare still has to certify primality. -/
def H2 : Prop :=
  ∀ n : ℕ, (∀ m : ℕ, n ≠ m ^ 2) → (∃ y : ℕ, IsUnderwoodWitness n y) → Nat.Prime n

theorem main : H1 → H2 → OMA.R_oeis_a205531_R1.H2 := by
  intro squares remaining n witness
  by_cases square : ∃ m : ℕ, n = m ^ 2
  · obtain ⟨m, rfl⟩ := square
    obtain ⟨y, hy⟩ := witness
    exact (squares m y hy).elim
  · exact remaining n (fun m hm => square ⟨m, hm⟩) witness

end OMA.R_oeis_a205531_R1_H2_R1
