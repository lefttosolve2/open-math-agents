import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# A scaling obstruction in all codimensions
Source: https://mathoverflow.net/questions/320087
Geometric input: R. Gulliver, On the variety of manifolds without
conjugate points (1975). See also J. Dibble, The convexity radius of a
Riemannian manifold, Asian J. Math. 21 (2017), Theorem 3.1 and the
construction immediately following it.
https://intlpress.com/site/pub/files/_fulltext/journals/ajm/2017/0021/0001/AJM-2017-0021-0001-a004.pdf#page=4

We refute the specific proposed max(K,1/i) estimate as written. Take
the universal Riemannian cover of a closed Gulliver surface with no
conjugate points and a positive curvature patch. It is complete with
bounded absolute Gaussian curvature by compactness downstairs. The
exponential maps are diffeomorphisms (the covering theorem without
conjugate points and simple connectivity). Thus every positive i is
an injectivity lower bound, also after scaling lengths by R.

The statement uses this curvature data directly. For every candidate
constant choose the length scale and a finite i. The new curvature
function is k/R². At the positive point p let a,b,d be the 11,12,22
entries of any second fundamental form in an orthonormal frame. Every
isometric immersion satisfies the Gauss equation displayed below.
We force the trace norm to violate the estimate, regardless of the
normal dimension. No extrinsic rigidity theorem is needed.

This obstruction concerns K itself, leaving a scale-invariant proposal
using √K, and the separate warped-product motivation, open here.
-/

open scoped RealInnerProductSpace

namespace OMA.S_mo_320087

theorem main : ∀ {X : Type} (k : X → ℝ) (p : X) (B : ℝ),
    0 < k p → (∀ x, |k x| ≤ B) →
    ∀ c : ℝ, 0 < c → ∃ R i : ℝ, 0 < R ∧ 0 < i ∧
      (∀ x, |k x / R^2| ≤ B / R^2) ∧
      ∀ {N : Type} [NormedAddCommGroup N] [InnerProductSpace ℝ N] (a b d : N),
        ⟪a,d⟫ - ‖b‖^2 = k p / R^2 →
        c * max (B / R^2) (1 / i) < ‖a + d‖ := by
  sorry

end OMA.S_mo_320087
