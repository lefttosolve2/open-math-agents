import Mathlib

/-!
# Iterated orthogonal projections onto two subspaces with trivial intersection

Source: https://mathoverflow.net/questions/147410
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

Question: let `E` be a Hilbert space and `F`, `G` two subspaces with `F ∩ G = {0}`. Let
`x₀ ∈ F`, `x₁` the orthogonal projection of `x₀` on `G`, `x₂` the orthogonal projection of `x₁`
on `F`, and so on. "Does `(x_n)` always have `0` as limit?" (true in finite dimension, what about
infinite dimension?). The answer (via the alternating projection theorem) is yes.

`main` formalises exactly this, for a Hilbert space over `ℝ` or `ℂ` (any `RCLike` field), any two
subspaces admitting an orthogonal projection (that is, closed subspaces, as needed for orthogonal
projections to exist), `F ⊓ G = ⊥`, and any starting point `x₀ ∈ F` (the normalisation
`‖x₀‖ = 1` is dropped, which only makes the statement more general). The sequence is
`x (2n+1) = P_G (x (2n))` and `x (2n+2) = P_F (x (2n+1))`; the conclusion is `x n → 0`.
-/

namespace OMA.S_mo_147410

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (F G : Submodule 𝕜 E) [F.HasOrthogonalProjection]
    [G.HasOrthogonalProjection], F ⊓ G = ⊥ → ∀ x : ℕ → E, x 0 ∈ F →
    (∀ n, x (2 * n + 1) = G.starProjection (x (2 * n))) →
    (∀ n, x (2 * n + 2) = F.starProjection (x (2 * n + 1))) →
    Filter.Tendsto x Filter.atTop (nhds 0) := by sorry

end OMA.S_mo_147410
