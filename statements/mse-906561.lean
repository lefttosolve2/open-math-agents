import Mathlib

/-!
# The diagonal of G x G is isomorphic to G

The question asks for a proof that `T = {(g, g)}` is isomorphic to `G` inside `A = G × G`.
Formalized here: the diagonal embedding `G → G × G` is an injective homomorphism whose range is exactly the
pairs `(a, b)` with `a = b`.

Source: https://math.stackexchange.com/questions/906561
-/

namespace OMA.S_mse_906561

theorem main : ∀ (G : Type) [Group G], ∃ f : G →* G × G, Function.Injective f ∧ ∀ p : G × G, p ∈ f.range ↔ p.1 = p.2 := by
  sorry

end OMA.S_mse_906561
