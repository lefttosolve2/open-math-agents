import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A Dirichlet obstruction supported strictly inside the half-cylinder

Source https://mathoverflow.net/questions/63743 by Max.
Construction and formalization by @siddsg7.

No general existence assertion follows from ellipticity, even with a
smooth compactly supported right hand side. Write D = Ω × (0,∞) and
H = H¹₀(D; ℝ) with energy product ∫ (uv + ∇u·∇v). Take any nonzero
real smooth bump p inside D and normalize to energy one. Put A = 1−Δ,
q = Ap and
  Lₜ u = Au − t q ∫ q u.
The correction has kernel −t q(x)q(y) smooth of compact support in
D × D. Thus it is properly supported and smoothing. In particular
every Lₜ has the same elliptic principal symbol |ξ|², and even agrees
with A near the boundary. Take t = 1 and f = q. There is no solution
even in distributions, irrespective of the conditions at infinity.

The first conjunct proves the test-function obstruction. Take T to be
the real test functions, a = A on tests, b(v) = ∫ q v, b(p) = 1 by
integration by parts. A distributional solution would evaluate the
transposed equation on every test v as shown. Even an algebraic
functional cannot do it.

The rest gives an existence theorem with sharp compatibility for
the entire family and all energy dual data. For f in H⁻¹ let w be
its Riesz representative. All weak Dirichlet solutions are
  u = w + c p,    (1−t)c = t f(p).
Thus for t ≠ 1 there is exactly one solution. For t = 1 solvability
requires and suffices that f(p) = 0, with a free multiple of p.
These use the definition of the weak equation since ∫qu = ⟪u,p⟫.
The energy space enforces the zero data both at the base and sides.
The analytic identifications above explain the application. The
proof works on arbitrary real Hilbert spaces and test spaces.
-/

namespace OMA.S_mo_63743
noncomputable section
open scoped RealInnerProductSpace
open InnerProductSpace

def Weak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : H) (t : ℝ) (f : H →L[ℝ] ℝ) (u : H) : Prop :=
  ∀ v : H, ⟪u, v⟫ - t * ⟪u, p⟫ * ⟪p, v⟫ = f v

def Claim : Prop :=
  (∀ {T : Type} [AddCommGroup T] [Module ℝ T]
    (a : T →ₗ[ℝ] T) (b : T →ₗ[ℝ] ℝ) (p : T), b p = 1 →
    ¬ ∃ u : T →ₗ[ℝ] ℝ, ∀ v : T, u (a v - b v • a p) = b v) ∧
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (p : H) (t : ℝ) (f : H →L[ℝ] ℝ), ⟪p, p⟫ = 1 →
    (∀ u, Weak p t f u ↔ ∃ c : ℝ, (1 - t) * c = t * f p ∧
      u = (toDual ℝ H).symm f + c • p) ∧
    ((∃ u, Weak p t f u) ↔ t ≠ 1 ∨ f p = 0) ∧
    (t ≠ 1 → ∃! u, Weak p t f u)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_63743
