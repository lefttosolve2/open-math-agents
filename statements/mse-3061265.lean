import Mathlib

/-!
# For a homomorphism f : G → ℂ*, Σ f(g) is 0 or |G|

The question: `G` is an (abelian) group of order `n` and `f : G → ℂ*` a homomorphism; show `Σ_{g∈G} f(g)` is `n` or `0`. The statement allows any finite group. If `f` is trivial the sum is `n`. Otherwise pick `h` with `f(h) ≠ 1`; reindexing `g ↦ hg` gives `S = f(h) S`, so `S = 0`.

Source: https://math.stackexchange.com/questions/3061265
-/

namespace OMA.S_mse_3061265

theorem main : ∀ (G : Type) [Group G] [Fintype G] (f : G →* ℂˣ), ∑ g, (f g : ℂ) = 0 ∨ ∑ g, (f g : ℂ) = Fintype.card G := by
  sorry

end OMA.S_mse_3061265
