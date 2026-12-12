import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sharp high-accuracy value-query count for one Taylor coefficient

Source: https://mathoverflow.net/questions/338244
Credit: @siddsg7. Background on Cauchy quadrature: F. Bornemann,
Accuracy and stability of computing high-order derivatives of analytic
functions by Cauchy integrals, https://arxiv.org/abs/0910.1841 .

The author allows approximation with an error bound. Count complex
function evaluations, with arbitrary precision available. Normalize by
a certified coefficient bound |a_j| ≤ M/R^j by using f(Rz)/M. Such a
bound follows from a maximum modulus bound on an analytic circle.
This gives a uniform method including elementary functions regular at 0.

Use n+1 equally spaced points at radius r. Multiply the j-th sample
by ζ^j and average, then divide by r^n. The error is at most
δ/r^n + r/(1-r) with sample errors at most δ. Hence n+1 evaluations
suffice for arbitrary accuracy, with O(n) further arithmetic. Small r
can demand high working precision. For example for 0 < ε ≤ 1 choose
r=ε/4 and δ=ε r^n/2.

Conversely on ANY n query points in the unit disk, even repeated, a
polynomial vanishing there has coefficients bounded by one and n-th
coefficient 2^(-n). Use it and its negative against the transcript of
all zero answers. Even adaptive deterministic methods cannot guarantee
error below 2^(-n) in n queries. The adversaries are elementary.

This is a worst-case evaluation model. Symbolic access can exploit
special formulas. Newton doubling uses logarithmically many rounds
on growing coefficient arrays. That alone gives no polylogarithmic
work bound. Even 1/(1-2x) requires n+1 bits for explicit binary output.
-/
namespace OMA.S_mo_338244
open Polynomial
noncomputable section

def extract (n : ℕ) (r : ℝ) (ζ : ℂ) (y : ℕ → ℂ) :=
  (∑ j ∈ Finset.range (n+1), ζ^j * y j) / (((n+1 : ℕ) : ℂ) * (r:ℂ)^n)

def Claim : Prop :=
  ∀ n : ℕ,
   (∀ (a : ℕ → ℂ) (f : ℂ → ℂ), (∀ j, ‖a j‖ ≤ 1) →
    (∀ z, ‖z‖ < 1 → HasSum (fun j : ℕ => a j * z^j) (f z)) →
    ∀ (r δ : ℝ), 0 < r → r < 1 → 0 ≤ δ →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (n+1) → ∀ y : ℕ → ℂ,
    (∀ j < n+1, ‖y j - f (r * ζ^j)‖ ≤ δ) →
      ‖extract n r ζ y - a n‖ ≤ δ / r^n + r / (1-r)) ∧
   (∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
    ∃ P : ℂ[X], (∀ j, ‖P.coeff j‖ ≤ 1) ∧
      P.coeff n = 1 / 2^n ∧ ∀ i, P.eval (z i) = 0)
end
theorem main : Claim := by
  sorry
end OMA.S_mo_338244
