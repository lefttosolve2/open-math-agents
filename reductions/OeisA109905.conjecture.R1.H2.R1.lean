import OMAReductions.R_OeisA109905_conjecture_R1
import Mathlib
namespace OMA.R_OeisA109905_conjecture_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 54 < n →
    (∀ k ∈ Finset.Icc 1 (n / 2), ¬ Nat.Prime (k * (n - k) + 1)) → 0 < n
def H2 : Prop := ∀ n : ℕ, 54 < n →
    (∀ k ∈ Finset.Icc 1 (n / 2), ¬ Nat.Prime (k * (n - k) + 1)) →
    OeisA109905.a n = 0 ∧ n ∉ ({1, 6, 30, 54} : Finset ℕ)
theorem main : H1 → H2 → OMA.R_OeisA109905_conjecture_R1.H2 := by
  intro h1 h2 n h54 hk
  exact ⟨h1 n h54 hk, h2 n h54 hk⟩
end OMA.R_OeisA109905_conjecture_R1_H2_R1
