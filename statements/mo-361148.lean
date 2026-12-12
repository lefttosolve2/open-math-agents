import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit Carbery–Wright constant for Gaussian polynomials

Source: user134977, https://mathoverflow.net/questions/361148
Credit: @siddsg7

The question asks for a numerical upper bound on the constant B in
Meka, Nguyen and Vu, Anti-concentration for polynomials of independent
random variables, Theorem 1.4, p. 2.
https://www.theoryofcomputing.org/articles/v012a011/v012a011.pdf#page=2

B = 16 works. We take arbitrary i.i.d. nondegenerate real Gaussian
coordinates and any nonzero real polynomial of total degree at most d,
d positive. This includes the nonzero tensor examples after writing out
the scalar coordinates. A zero polynomial is necessarily excluded with
the non-strict event in Theorem 1.4, since it gives probability one
even for arbitrarily small ε. No optimality is asserted.

The sole external mathematical input is given explicitly as Fradelizi.
It is the real Gaussian specialization of Corollary 4, p. 10 of
M. Fradelizi, Concentration inequalities for s-concave measures of
dilations of Borel sets and applications.
https://arxiv.org/pdf/0807.0080#page=10

Take s = 0, E = ℝ and K = [-1,1]. This product Gaussian has log density
equal to a constant minus a positive multiple of ∑ᵢ (xᵢ - m)², hence
is log-concave. For every polynomial of positive degree k and c > 0,
t > 1, the corollary gives
  Pr(|P| ≥ c Tₖ(t)) ≤ Pr(|P| ≥ c)^((t+1)/2),
where cheb uses the closed form of the first-kind Chebyshev polynomial
on t > 1. When the left side vanishes the inequality holds immediately.
The Lean theorem derives the numerical estimate from this cited result,
without formalizing Fradelizi's proof. The input has no variance term
or small-ball constant.
-/

namespace OMA.S_mo_361148
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section

def gaussian (n : ℕ) (m : ℝ) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal m v

def cheb (d : ℕ) (t : ℝ) : ℝ :=
  ((t + Real.sqrt (t^2 - 1))^d + (t - Real.sqrt (t^2 - 1))^d) / 2

def Dilation {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (d : ℕ) : Prop :=
  ∀ c t : ℝ, 0 < c → 1 < t →
    μ.real {x | c * cheb d t ≤ |f x|} ≤
      (μ.real {x | c ≤ |f x|}) ^ ((t + 1) / 2 : ℝ)

def Fradelizi : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m : ℝ) (v : ℝ≥0), v ≠ 0 →
    ∀ P : MvPolynomial (Fin n) ℝ, 0 < P.totalDegree →
    Dilation (gaussian n m v) (fun x => MvPolynomial.eval x P) P.totalDegree

def Claim : Prop :=
  Fradelizi → ∀ (n : ℕ), 0 < n → ∀ (m : ℝ) (v : ℝ≥0), v ≠ 0 →
    ∀ P : MvPolynomial (Fin n) ℝ, P ≠ 0 →
    ∀ d : ℕ, 0 < d → P.totalDegree ≤ d →
    let f := fun x => MvPolynomial.eval x P
    let σ := Real.sqrt (variance f (gaussian n m v))
    ∀ ε : ℝ, 0 ≤ ε →
      (gaussian n m v).real {x | |f x| ≤ ε * σ} ≤
        16 * d * ε ^ ((d : ℝ)⁻¹)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_361148
