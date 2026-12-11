import Mathlib

/-!
# A finite group in which every non-identity element generates has prime order

The question asks for the order of a finite group `G` in which every non-identity element generates `G`.
Formalized here as the answer: `|G|` is `1` (the trivial group satisfies the condition vacuously) or a prime.

Source: https://math.stackexchange.com/questions/664349
-/

namespace OMA.S_mse_664349

theorem main : ∀ (G : Type) [Group G] [Finite G], (∀ g : G, g ≠ 1 → Subgroup.zpowers g = ⊤) → Nat.card G = 1 ∨ (Nat.card G).Prime := by
  sorry

end OMA.S_mse_664349
