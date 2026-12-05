import Mathlib

/-! # Equinumerous bipartitions imply countable choice for finite sets
https://mathoverflow.net/questions/507763
-/
namespace OMA.S_mo_507763
universe u

def Halves (X : Type u) : Prop := ∃ B : Set X, Nonempty (B ≃ ↥(Bᶜ))

theorem main : (∀ X : Type u, Infinite X → Halves X) →
    ∀ A : ℕ → Type u, (∀ n, Finite (A n)) → (∀ n, Nonempty (A n)) →
      Nonempty ((n : ℕ) → A n) := by sorry
end OMA.S_mo_507763
