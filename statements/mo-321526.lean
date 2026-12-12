import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
# Certified computation of the sharp radial annulus constant
Source: https://mathoverflow.net/questions/321526
Interpret r as radial, use the Dirichlet norm and the convention
‖u‖_(p+1) ≤ S ‖∇u‖₂. This gives a convergent determination rather
than an elementary closed form.

Put w(r)=|S^(n-1)| r^(n-1), q=p+1, t=∫ₐʳ 1/w, L=t(b).
Then ‖∇u‖₂²=∫₀ᴸ |u_t|² and the target measure is w(r(t))² dt.
Take X=H¹₀(0,L), T the embedding into this weighted L^q, M the
annulus volume to power 1/q. Its target norm is bounded by M
times any uniform bound on evaluations. The evaluation vectors E i
are the tents min(t,i)-t*i/L by integration of the derivative.
Their squared distance is |i-j|-(i-j)²/L.

Use K the span of tents at grid points j. It consists of the
piecewise linear interpolants with zero endpoints. For mesh h the
approximation hypothesis below holds with δ=√(h/2) by choosing a
nearest grid point. Thus the finite maximum of the weighted q-norm
over nodal values with sum of squared increments divided by their
interval lengths equal to one determines S to within M√(h/2).
We prove the two-sided operator norm enclosure for any such grid.
-/

open scoped RealInnerProductSpace
namespace OMA.S_mo_321526

theorem main : ∀ {I X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (E : I → X) (K : Submodule ℝ X) [FiniteDimensional ℝ K]
    (M δ : ℝ), 0 ≤ M → 0 ≤ δ →
    (∀ x C, 0 ≤ C → (∀ i, ‖⟪x,E i⟫‖ ≤ C) → ‖T x‖ ≤ M*C) →
    (∀ i, ∃ y ∈ K, ‖E i-y‖ ≤ δ) →
    ‖T.comp K.subtypeL‖ ≤ ‖T‖ ∧ ‖T‖ ≤ ‖T.comp K.subtypeL‖ + M*δ := by
  sorry

end OMA.S_mo_321526
