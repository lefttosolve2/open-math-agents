import Mathlib

/-!
# g^m = e with m coprime to |G| forces g = e

The question asks: for a finite group `G` of order `n`, `m` coprime to `n`, and `g^m = e`, show `g = e`.
Formalized here: for a finite group, `Nat.Coprime m (Fintype.card G)` and `g ^ m = 1` give `g = 1`.

Source: https://math.stackexchange.com/questions/564344
-/

namespace OMA.S_mse_564344

theorem main : ∀ (G : Type) [Group G] [Fintype G] (m : ℕ) (g : G), Nat.Coprime m (Fintype.card G) → g ^ m = 1 → g = 1 := by
  sorry

end OMA.S_mse_564344
