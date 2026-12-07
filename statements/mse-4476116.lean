import Mathlib

/-!
# If every gⁿ = 1 and gcd(n, m) = 1, then g ↦ gᵐ is injective

The question: fix `n`; `G` is a group with `|g|` dividing `n` for all `g`, and `gcd(n, m) = 1`; prove without Lagrange that `g ↦ gᵐ` is injective. `|g| ∣ n` is written as `gⁿ = 1`. With `un + vm = 1` (Bézout), `g = (gⁿ)ᵘ(gᵐ)ᵛ = (gᵐ)ᵛ`.

Source: https://math.stackexchange.com/questions/4476116
-/

namespace OMA.S_mse_4476116

theorem main : ∀ (G : Type) [Group G] (n m : ℕ), (∀ g : G, g ^ n = 1) → Nat.Coprime n m → Function.Injective (fun g : G => g ^ m) := by
  sorry

end OMA.S_mse_4476116
