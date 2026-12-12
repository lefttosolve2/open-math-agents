import OMAReductions.R_mo_499750_R1
import Mathlib
namespace OMA.R_mo_499750_R1_H1_R1
def H1 : Prop := ∀ k : ℕ, 78 < k → Odd (k + 1) →
    (¬ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p) → Squarefree (k+1)
def H2 : Prop := ∀ k : ℕ, 78 < k → Odd (k + 1) →
    (¬ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p) →
      (∑ p ∈ (k+1).primeFactors, (k+1)/p) ≡ 1 [MOD k+1]
theorem main : H1 → H2 → OMA.R_mo_499750_R1.H1 := by
  intro h1 h2 k hk hodd hnp
  exact ⟨h1 k hk hodd hnp, h2 k hk hodd hnp⟩
end OMA.R_mo_499750_R1_H1_R1
