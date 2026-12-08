import Mathlib

/-!
# Gagliardo-Niremberg inequality on annuli (proof)

Source: https://mathoverflow.net/questions/292482
Credit: @bufoproover

Let d ≥ 1 be an integer, and let p, q, τ and a be real numbers with p ≥ 1,
q ≥ 1, τ > 0 and 0 ≤ a ≤ 1. Assume that
1/τ = a(1/p − 1/d) + (1 − a)/q and that the whole-space estimate (E) holds:
‖u‖_{L^τ(ℝ^d)} ≤ C ‖∇u‖_{L^p(ℝ^d)}^a ‖u‖_{L^q(ℝ^d)}^{1−a}.

For real radii 0 < r < R, let D = {x ∈ ℝ^d : r < ‖x‖ < R}, and let ū
be the Lebesgue average |D|⁻¹ ∫_D u. The proposed annular estimate is
‖u − ū‖_{L^τ(D)} ≤ C ‖∇u‖_{L^p(D)}^a ‖u − ū‖_{L^q(D)}^{1−a}.
The first question asks how to obtain this estimate when 1/p − 1/d ≤ 0,
possibly by extending u − ū and applying (E). The proposed estimate is
stated over the full parameter range, including d = 1. The second
question asks why one cannot replace u − ū by u in both places. For
a > 0 the uncentered estimate is asserted not to hold uniformly; at a = 0
the scaling relation gives τ = q and the gradient factor is 1.

The coordinates of ℝ^d are indexed by Fin d. Functions are real-valued
and belong to W^{1,p} ∩ L^q on the domain of the estimate. The gradient
means the weak gradient, tested in every direction against smooth
functions compactly supported in the domain. All seminorms and the
Bochner average use Lebesgue measure restricted to the domain. The
L^τ expression is the usual quasi-norm when τ < 1, and a zeroth power,
including 0^0, is 1. An estimate means that a single positive finite
constant works for all admissible functions, with the domain and
parameters fixed.
-/

namespace OMA.S_mo_292482

open MeasureTheory

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsWeakGradient {d : ℕ} (s : Set (E d)) (u : E d → ℝ) (g : E d → E d) :
    Prop :=
  ∀ (v : E d) (φ : E d → ℝ),
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) φ →
    HasCompactSupport φ → tsupport φ ⊆ s →
    (∫ x in s, u x * (fderiv ℝ φ x) v) =
      -(∫ x in s, inner ℝ (g x) v * φ x)

def GNOn {d : ℕ} (s : Set (E d)) (p q τ a : ℝ)
    (T : (E d → ℝ) → (E d → ℝ)) : Prop :=
  let μ := (volume : Measure (E d)).restrict s
  ∃ C : ℝ, 0 < C ∧
    ∀ (u : E d → ℝ) (g : E d → E d),
      MemLp u (ENNReal.ofReal p) μ →
      MemLp u (ENNReal.ofReal q) μ →
      MemLp g (ENNReal.ofReal p) μ →
      IsWeakGradient s u g →
      eLpNorm (T u) (ENNReal.ofReal τ) μ ≤
        ENNReal.ofReal C * ENNReal.rpow (eLpNorm g (ENNReal.ofReal p) μ) a *
          ENNReal.rpow (eLpNorm (T u) (ENNReal.ofReal q) μ) (1 - a)

theorem main :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (p q τ a r R : ℝ),
    1 ≤ p → 1 ≤ q → 0 < τ → a ∈ Set.Icc (0 : ℝ) 1 →
    0 < r → r < R →
    1 / τ = a * (1 / p - 1 / (d : ℝ)) + (1 - a) / q →
    GNOn (Set.univ : Set (E d)) p q τ a id →
    let D : Set (E d) := {x | r < ‖x‖ ∧ ‖x‖ < R}
    GNOn D p q τ a (fun u x => u x - average (volume.restrict D) u) ∧
      (0 < a → ¬ GNOn D p q τ a id) := by
  sorry

end OMA.S_mo_292482
