import Mathlib
/-! # Banach series game with positive rationals
https://mathoverflow.net/questions/509826 -/
namespace OMA.S_mo_509826

def WinsI (A : Set ℝ) : Prop := ∃ σ : List ℚ → ℚ, (∀ h, (∀ q ∈ h, 0 < q) → 0 < σ h ∧ ∀ q ∈ h.getLast?, σ h < q) ∧ ∀ p : ℕ → ℚ, (∀ n, 0 < p n ∧ p (n+1) < p n) → (∀ n, p (2*n) = σ ((List.range (2*n)).map p)) → ∃ s ∈ A, HasSum (fun n => (p n : ℝ)) s

theorem main : ∀ (A : Set ℝ) (a : ℚ), 0 < a → Set.Ioc (a : ℝ) (2*a) ⊆ A → WinsI A := by sorry
end OMA.S_mo_509826
