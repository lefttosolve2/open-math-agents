import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Even

/-!
# Even conjugate multiplicities do not characterize bi-invariance
Source: https://mathoverflow.net/questions/66924

Take K = SU(2) with the round bi-invariant metric and G = K × K.
More generally any nonabelian compact connected semisimple K works.
Pull back the product metric along F(x,y) = (xy⁻¹,y), a diffeomorphism
with smooth inverse (u,v) ↦ (uv,v). We use squared distances, so product
distance squared is a sum. Preserving all distances is equivalent here
to preserving the Riemannian metric. We prove left invariance and
exhibit a failing right translation using any noncommuting pair.

The other property in the question is intrinsic. F fixes the identity
and is an isometry to the bi-invariant product by construction. Thus
geodesics correspond, and pushing Jacobi fields forward by dF
identifies the spaces vanishing at two given parameters. Accordingly
the multiplicity in pullback coordinates is mult (F ∘ γ) t. The
root-plane formula for the product from the question is the geometric
input, with roots counting the contributing real root planes (exclude
zero frequency). For round SU(2) each nonconstant component contributes
one such plane exactly at its positive conjugate times. No hypothesis
of right invariance is made on the pullback.
-/

namespace OMA.S_mo_66924

variable {K : Type} [Group K]

def twist : K × K ≃ K × K where
  toFun p := (p.1 * p.2⁻¹, p.2)
  invFun p := (p.1 * p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

def sq (D : K → K → ℝ) (p q : K × K) : ℝ :=
  D (twist p).1 (twist q).1 + D (twist p).2 (twist q).2

theorem main : ∀ (D : K → K → ℝ),
    (∀ x y, D x y = 0 ↔ x = y) →
    (∀ a x y, D (a * x) (a * y) = D x y) →
    (∀ a x y, D (x * a) (y * a) = D x y) →
    (∃ u v : K, u * v ≠ v * u) →
    (∀ a x y : K × K, sq D (a * x) (a * y) = sq D x y) ∧
    (∃ a x y : K × K, sq D (x * a) (y * a) ≠ sq D x y) ∧
    ∀ (geod : (ℝ → K × K) → Prop) (mult roots : (ℝ → K × K) → ℝ → ℕ),
      (∀ γ, geod γ → γ 0 = 1 → ∀ t > 0, mult γ t = 2 * roots γ t) →
      ∀ γ : ℝ → K × K, geod (twist ∘ γ) → γ 0 = 1 →
        ∀ t > 0, Even (mult (twist ∘ γ) t) := by
  sorry

end OMA.S_mo_66924
