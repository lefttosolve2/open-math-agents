import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    a 1 = 1 ∧
    (∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) ∧
    (∀ p : ℕ, Nat.Prime p → a (p ^ 2) ≠ (a p) ^ 2 →
      ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - (p : ℂ) * a (p ^ k)) ∧
    (∀ p : ℕ, Nat.Prime p → a (p ^ 2) = (a p) ^ 2 →
      ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    a 1 = 1 ∧
    (∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) ∧
    (∀ p : ℕ, Nat.Prime p → a (p ^ 2) ≠ (a p) ^ 2 →
      ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - (p : ℂ) * a (p ^ k)) ∧
    (∀ p : ℕ, Nat.Prime p → a (p ^ 2) = (a p) ^ 2 →
      ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)))

theorem main (h1 : H1) (h2 : H2) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1.H2 := by
  intro E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  · by_cases hj1728 : E.j = 1728
    · exact h1 E (Or.inr hj1728)
    · exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1_H2_R1
