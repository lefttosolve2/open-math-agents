import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.Periodic

/-!
# Exact versus closed b-metrics

Source: https://mathoverflow.net/questions/142334
Credit: question by Matthias Ludewig, proof by @siddsg7.
See R. Melrose, The Atiyah-Patodi-Singer Index Theorem, pp. 31–32,
https://webhomes.maths.ed.ac.uk/~v1ranick/papers/melrose.pdf#page=41.

Use Melrose's boundary section description, equations (2.10)–(2.15).
Fix a defining function x. Write A for smooth real functions on the boundary,
and represent tangent fields by real derivations of A. In the splitting
(a,U) = a x∂x + U, the boundary bracket is bBracket below. The unit
normal condition makes pairing against (1,0) equal to a + α(U), for a
one-form α. Thus the orthogonal complement is a graph and projection
identifies it with the tangent bundle of the boundary, just as the question
observes. The flat connection is on the ordinary conormal line I/I².
Indeed (a,U) acts on x f modulo x² by x(Uf + af). Restrict this action
to the graph to obtain nabla. The curvature equals its bracket defect.

Under x′ = u x the mixed coefficient becomes α − du/u. Units suffice,
as the sign of u is locally constant and one may use |u|. By Exercise 2.9
vanishing of the new boundary mixed coefficient gives exactness: the
remaining linear normal coefficient γx is removed by adding γx²/2 to
the defining function. Equation (2.11) asks for a smooth remainder.
A positive ordinary remainder is unnecessary for the obstruction below.
The conormal connection is a product precisely when a parallel frame
exists. For the ball with zero cross term this line connection is already
trivial. No flat connection on the tangent bundle of the sphere follows.

Example on [0,1] × (ℝ/ℤ): put η = dr/(r(1−r)) and
g = (η + dθ)² + dθ². Here η and dθ form a global smooth b-coframe.
In coordinates (a,u) relative to (σ r(1−r)∂r, ∂θ), the metric is
cylinder σ, where σ = 1 at the left end and σ = −1 at the right.
Both first basis vectors thus represent the canonical inward b-normal.
The horizontal bracket test holds for all differentiable angular
coefficients and hence for the smooth periodic fields. On each circle
a defining function change would require a nowhere-zero periodic factor
with logarithmic derivative σ, which is impossible.
-/

namespace OMA.S_mo_142334
noncomputable section
abbrev Tangent (A : Type) [CommRing A] [Algebra ℝ A] := Derivation ℝ A A
variable {A : Type} [CommRing A] [Algebra ℝ A]

def orth (α : Tangent A →ₗ[A] A) : Submodule A (A × Tangent A) :=
  LinearMap.ker (LinearMap.fst A A (Tangent A) + α.comp (LinearMap.snd A A (Tangent A)))

def anchor (α : Tangent A →ₗ[A] A) : orth α →ₗ[A] Tangent A :=
  (LinearMap.snd A A (Tangent A)).comp (orth α).subtype

def bBracket (P Q : A × Tangent A) : A × Tangent A :=
  (P.2 Q.1 - Q.2 P.1, ⁅P.2,Q.2⁆)

def Closed (α : Tangent A →ₗ[A] A) : Prop :=
  ∀ P ∈ orth α, ∀ Q ∈ orth α, bBracket P Q ∈ orth α

/-- Action on first-order coefficients of x f modulo x². -/
def act (P : A × Tangent A) (f : A) := P.2 f + P.1 * f

def nabla (α : Tangent A →ₗ[A] A) (U : Tangent A) (f : A) : A :=
  U f - α U * f

def curvature (α : Tangent A →ₗ[A] A) (U V : Tangent A) (f : A) :=
  nabla α U (nabla α V f) - nabla α V (nabla α U f) - nabla α ⁅U,V⁆ f

def crossTerm (α : Tangent A →ₗ[A] A) (u : Aˣ) (U : Tangent A) :=
  α U - (↑u⁻¹ : A) * U (u : A)

def cylinder (σ : ℝ) (p q : ℝ × ℝ) :=
  (σ * p.1 + p.2) * (σ * q.1 + q.2) + p.2 * q.2

def Claim : Prop :=
  (∀ (F : Type) [CommRing F] [Algebra ℝ F] (α : Tangent F →ₗ[F] F),
    Function.Bijective (anchor α) ∧
    (∀ (P Q : F × Tangent F) (f : F),
      act P (act Q f) - act Q (act P f) = act (bBracket P Q) f) ∧
    (∀ (U : Tangent F) (f : F), act (-α U,U) f = nabla α U f) ∧
    (∀ (U V : Tangent F) (f g : F), nabla α (U+V) f = nabla α U f + nabla α V f ∧
      nabla α U (f+g) = nabla α U f + nabla α U g) ∧
    (∀ (U : Tangent F) (a f : F), nabla α (a • U) f = a * nabla α U f ∧
      nabla α U (a*f) = U a * f + a * nabla α U f) ∧
    (∀ (U V : Tangent F) (f : F), curvature α U V f =
      (α ⁅U,V⁆ - U (α V) + V (α U)) * f) ∧
    (Closed α ↔ ∀ (U V : Tangent F) (f : F), curvature α U V f = 0) ∧
    (∀ (u : Fˣ) (U : Tangent F) (f : F),
      nabla α U ((u:F)*f) = (u:F)*(U f - crossTerm α u U * f)) ∧
    ((∃ u : Fˣ, ∀ U, crossTerm α u U = 0) ↔
      ∃ u : Fˣ, ∀ U, nabla α U (u:F) = 0)) ∧
  ∀ σ : ℝ, σ^2 = 1 →
    (∀ p : ℝ × ℝ, p ≠ 0 → 0 < cylinder σ p p) ∧
    cylinder σ (1,0) (1,0) = 1 ∧
    (∀ a b u v : ℝ → ℝ, Differentiable ℝ u → Differentiable ℝ v →
      (∀ t, cylinder σ (1,0) (a t,u t) = 0) →
      (∀ t, cylinder σ (1,0) (b t,v t) = 0) →
      ∀ t, cylinder σ (1,0) (u t * deriv b t - v t * deriv a t,
        u t * deriv v t - v t * deriv u t) = 0) ∧
    ¬ ∃ u : ℝ → ℝ, Function.Periodic u 1 ∧ Differentiable ℝ u ∧
      (∀ t, u t ≠ 0) ∧ ∀ t, deriv u t / u t = cylinder σ (1,0) (0,1)

end
theorem main : Claim := by
  sorry
end OMA.S_mo_142334
