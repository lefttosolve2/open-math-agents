import Mathlib

/-!
# Every nonidentity element of G/N has order 2 when x^2 ∈ N for all x

The question asks to prove that if `N` is a normal subgroup of `G` with `x^2 ∈ N` for all `x ∈ G`, then every nonidentity element of `G/N` has order `2`.
Formalized here: for `N` normal in `G` with `x ^ 2 ∈ N` for all `x`, every `g ≠ 1` in `G ⧸ N` has `orderOf g = 2`.

Source: https://math.stackexchange.com/questions/4075278
-/

namespace OMA.S_mse_4075278

theorem main : ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], (∀ x : G, x ^ 2 ∈ N) → ∀ g : G ⧸ N, g ≠ 1 → orderOf g = 2 := by
  sorry

end OMA.S_mse_4075278
