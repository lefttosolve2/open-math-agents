import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let c : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        c 1 = 1 ∧
        (∀ m n : ℕ, Nat.Coprime m n → c (m * n) = c m * c n) ∧
        (∀ p : ℕ, Nat.Prime p → c p = (E.LFunction p : ℂ)) ∧
        (∀ p : ℕ, Nat.Prime p → (E.LFunction (p ^ 2) : ℂ) ≠ (E.LFunction p : ℂ) ^ 2 →
          ∀ k : ℕ, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
        (∀ p : ℕ, Nat.Prime p → (E.LFunction (p ^ 2) : ℂ) = (E.LFunction p : ℂ) ^ 2 →
          ∀ k : ℕ, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let c : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        c 1 = 1 ∧
        (∀ m n : ℕ, Nat.Coprime m n → c (m * n) = c m * c n) ∧
        (∀ p : ℕ, Nat.Prime p → c p = (E.LFunction p : ℂ)) ∧
        (∀ p : ℕ, Nat.Prime p → (E.LFunction (p ^ 2) : ℂ) ≠ (E.LFunction p : ℂ) ^ 2 →
          ∀ k : ℕ, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
        (∀ p : ℕ, Nat.Prime p → (E.LFunction (p ^ 2) : ℂ) = (E.LFunction p : ℂ) ^ 2 →
          ∀ k : ℕ, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)))

theorem main (h1 : H1) (h2 : H2) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1.H1 := by
  intro E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  · by_cases hj1728 : E.j = 1728
    · exact h1 E (Or.inr hj1728)
    · exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R1_H1_R1
