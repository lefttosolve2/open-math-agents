import OMAReductions.R_mse_1838931_R1
import Mathlib
namespace OMA.R_mse_1838931_R1_H1_R1
def H1 : Prop := ∀ N : ℕ, ∃ p q : ℕ, N < q ∧ q < p ∧ p.Prime ∧ q.Prime ∧ p ∣ q.factorial + 1
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 2 < q → p ∣ q.factorial + 1 →
    q < p ∧ 2 < p - q ∧ q ≡ (p - q).factorial [MOD p]
theorem main : H1 → H2 → OMA.R_mse_1838931_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_mse_1838931_R1_H1_R1
