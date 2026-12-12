import Mathlib

/-!
# In a non-cyclic group of order 72, every g has g²⁴ = 1 or g³⁶ = 1

The question: let `G` be a group of order `72`; show that if `G` is not cyclic, then for every `g ∈ G` either `g²⁴ = 1` or `g³⁶ = 1`. The order of `g` divides `72` and is not `72`; every other divisor of `72` divides `24` or `36`.

Source: https://math.stackexchange.com/questions/4402278
-/

namespace OMA.S_mse_4402278

theorem main : ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = 72 → ¬ IsCyclic G → ∀ g : G, g ^ 24 = 1 ∨ g ^ 36 = 1 := by
  sorry

end OMA.S_mse_4402278
