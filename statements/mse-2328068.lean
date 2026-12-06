import Mathlib

/-!
# If 1 ≤ d ≤ n, then Sₙ has an element of order d

The question: prove that if `d ≤ n`, then `Sₙ` contains elements of order `d`. Added hypothesis: `d ≥ 1`, since every element of a finite group has positive order. `Sₙ` is `Equiv.Perm (Fin n)`. For `d ≥ 2` the `d`-cycle `(0 1 ⋯ d−1)` (`Fin.cycleRange (d − 1)`) has order `d`; for `d = 1` take the identity.

Source: https://math.stackexchange.com/questions/2328068
-/

namespace OMA.S_mse_2328068

theorem main : ∀ n d : ℕ, 1 ≤ d → d ≤ n → ∃ σ : Equiv.Perm (Fin n), orderOf σ = d := by
  sorry

end OMA.S_mse_2328068
