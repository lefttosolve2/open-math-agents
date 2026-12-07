import OMAReductions.R_oeis_a338696_R1_H2_R1

namespace OMA.R_oeis_a338696_R1_H2_R1_H1_R1

/-- Signed-square witnesses for the finite interval in the class 1 modulo 4. -/
def H1 : Prop := ∀ n : ℕ, 125 ≤ n → n ≤ 65000 → n % 4 = 1 →
  ∃ (x y : ℕ) (z : ℤ), (x:ℤ)^3 + (y:ℤ)^2 + z*(3*z+2) = (n:ℤ)

/-- The remaining inputs with no witness in the three middle values of z. -/
def H2 : Prop := ∀ n : ℕ, 65000 < n → n % 4 = 1 →
  (¬ ∃ (x y : ℕ) (z : ℤ), -1 ≤ z ∧ z ≤ 1 ∧ (x:ℤ)^3 + (y:ℤ)^2 + z*(3*z+2) = (n:ℤ)) →
  ∃ (x y : ℕ) (z : ℤ), (z ≤ -2 ∨ 2 ≤ z) ∧ (x:ℤ)^3 + (y:ℤ)^2 + z*(3*z+2) = (n:ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a338696_R1_H2_R1.H1 := by
  intro first rest n hlo hmod hsmall
  rcases le_or_gt n 65000 with h | h
  · obtain ⟨x,y,z,eq⟩ := first n hlo h hmod
    refine ⟨x,y,z,?_,eq⟩
    by_contra houter
    exact hsmall ⟨x,y,z,by omega,by omega,eq⟩
  · exact rest n h hmod hsmall

end OMA.R_oeis_a338696_R1_H2_R1_H1_R1
