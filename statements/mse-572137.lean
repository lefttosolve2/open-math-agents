import Mathlib

/-!
# The fibres of a surjective homomorphism all have the same size

The question asks for a proof that, for a surjective homomorphism `ψ : G → H`, the number of elements of `G`
mapping to `h₁` equals the number mapping to `h₂`.
Formalized here: the fibres over any two elements of `H` have the same `Nat.card`.

Source: https://math.stackexchange.com/questions/572137
-/

namespace OMA.S_mse_572137

theorem main : ∀ (G H : Type) [Group G] [Group H] (ψ : G →* H), Function.Surjective ψ → ∀ h₁ h₂ : H,
    Nat.card {g : G // ψ g = h₁} = Nat.card {g : G // ψ g = h₂} := by
  sorry

end OMA.S_mse_572137
