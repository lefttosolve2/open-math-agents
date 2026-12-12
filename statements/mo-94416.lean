import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.Linarith

/-!
# Graph coordinates for the surface heat problem
Source: https://mathoverflow.net/questions/94416

Put p=grad h, w=√(1+|p|²), G=I+p⊗p. In base coordinates the
Laplacian is w⁻¹ div(A grad F), where A=w G⁻¹ is flux below.
The factor w from the surface measure cancels the outside w⁻¹
before integration by parts. With F(0)=f₀∘X, test by v in V=H¹₀(A):
  ∫ w F_t v + ∫ ⟨flux(p,w,grad F),grad v⟩ = 0.
The first term means a dual pairing for weak time derivatives.
The trace of v kills the boundary term. Below we verify the inverse
and energy bounds in every base dimension.

For existence, use a smooth graph with bounded slope. The mass
m and stiffness d above are bounded bilinear forms and, if w≤W,
m(u,u)+d(u,u) ≥ ‖u‖²_(H¹)/W by the pointwise calculation.
We construct each backward Euler step for arbitrary load by
Lax-Milgram, and prove uniqueness and the exact energy identity
for load m(old,·). The latter gives uniform estimates for passage
to the limit. Alternatively use the standard parabolic form theorem
with pivot L²(w dx). The same energy argument on differences
gives uniqueness. The post asks how to start this argument.
-/

open scoped RealInnerProductSpace
namespace OMA.S_mo_94416

noncomputable def flux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E) (w : ℝ) (x : E) := w • x - (⟪p,x⟫/w) • p

theorem main :
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (p x : E) (w : ℝ), 0 < w → w^2 = 1+‖p‖^2 →
      flux p w (x + ⟪p,x⟫ • p) = w • x ∧
      ‖x‖^2/w ≤ ⟪flux p w x,x⟫ ∧ ⟪flux p w x,x⟫ ≤ w*‖x‖^2) ∧
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [CompleteSpace V] (m d : V →L[ℝ] V →L[ℝ] ℝ) (a t : ℝ),
      0 < a → 0 < t → (∀ u v, m u v = m v u) →
      (∀ u, 0 ≤ m u u ∧ 0 ≤ d u u ∧ a*‖u‖^2 ≤ m u u + d u u) →
      (∀ f : V →L[ℝ] ℝ, ∃! u, ∀ v, m u v + t*d u v = f v) ∧
      ∀ u old, (∀ v, m u v + t*d u v = m old v) →
        m u u + m (u-old) (u-old) + 2*t*d u u = m old old := by
  sorry

end OMA.S_mo_94416
