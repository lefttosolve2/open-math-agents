import Mathlib

/-!
# Bochner integrals of coherent-state projectors against a real signed measure

Adomas Baliuka asks for sufficient conditions on a mass-one measure in the
Glauber–Sudarshan representation to give a positive, self-adjoint trace-class
operator of trace one. Use any countably indexed orthonormal basis of a
complex Hilbert space and the normalized coherent vectors defined by the
series in the question. This includes the Hermite basis in L² of the line.

For any finite real signed measure P the operator is self-adjoint and
trace-class and its trace is P of the whole plane. The norm is at most the
total variation of P. A probability measure suffices for positivity. More
generally the necessary and sufficient condition on P is that the integral
of exp(−|z|²)|p(z)|² is nonnegative for every complex polynomial p. The
finite set and coefficient function in the theorem range over all such
polynomials. The atomic measure 2δ₀−δ₁ has mass one but fails the test p(z)=z.

First obtain local uniform convergence of the coherent series from the
factorial denominators. The exponential series and Parseval give norm one.
Bochner integration of the rank-one projectors against the two parts of
the Jordan decomposition gives the bounded operator in the question.
For each positive part, the sum of its diagonal in any orthonormal basis
equals the integral of the squared norm of the coherent vector, hence the
mass. Taking the positive square root and expanding in a basis yields a
rank-one expansion absolutely summable in trace norm. The definition of
trace class below uses the equivalent Hilbert-space nuclear expansion.
Subtract the two expansions for a signed measure. Finite basis expansions
give precisely the Gaussian-weighted polynomial tests, and density extends
the quadratic-form inequality to every vector.

Source: https://mathoverflow.net/questions/262106/defining-a-trace-class-operator-with-a-bochner-integral
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder NNReal ENNReal
namespace OMA.S_mo_262106

def average {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure ℂ) (v : ℂ → H) : H →L[ℂ] H := ∫ z, rankOne ℂ (v z) (v z) ∂μ

def coeff (z : ℂ) (n : ℕ) := z^n / (Real.sqrt n.factorial : ℂ)

def rawVector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (z : ℂ) := ∑' n, coeff z n • b n

def state {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (z : ℂ) := (Real.exp (-‖z‖^2/2) : ℂ) • rawVector b z

def polyMass (μ : Measure ℂ) (s : Finset ℕ) (a : ℕ → ℂ) :=
  ∫ z, Real.exp (-‖z‖^2) * ‖∑ i ∈ s, a i * z^i‖^2 ∂μ

def traceClass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) :=
  ∃ u v : ℕ ⊕ ℕ → H, Summable (fun i => ‖u i‖*‖v i‖) ∧ HasSum (fun i => rankOne ℂ (u i) (v i)) A

def signedAverage {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : SignedMeasure ℂ) (v : ℂ → H) := average P.toJordanDecomposition.posPart v - average P.toJordanDecomposition.negPart v

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℂ H),
    (Continuous (state b) ∧ ∀ z, ‖state b z‖=1) ∧
    (∀ (P : SignedMeasure ℂ), let v := state b
      let A := signedAverage P v
      (∀ x, A x = (∫ z, inner ℂ (v z) x • v z ∂P.toJordanDecomposition.posPart)
                   - ∫ z, inner ℂ (v z) x • v z ∂P.toJordanDecomposition.negPart) ∧
      ‖A‖ ≤ P.totalVariation.real univ ∧ IsSelfAdjoint A ∧ traceClass A ∧
      (∀ e : HilbertBasis ℕ ℂ H, HasSum (fun i => inner ℂ (e i) (A (e i))) (P univ : ℂ)) ∧
      (A.IsPositive ↔ ∀ s a, polyMass P.toJordanDecomposition.negPart s a ≤
                              polyMass P.toJordanDecomposition.posPart s a)) ∧
    (∀ (μ : Measure ℂ) [IsProbabilityMeasure μ], let A := average μ (state b)
      A.IsPositive ∧ IsSelfAdjoint A ∧ traceClass A ∧
      ∀ e : HilbertBasis ℕ ℂ H, HasSum (fun i => inner ℂ (e i) (A (e i))) 1) ∧
    (let μ := (2:ℝ≥0) • Measure.dirac (0:ℂ)
     let ν := Measure.dirac (1:ℂ)
     μ.real univ-ν.real univ=1 ∧ ¬(average μ (state b)-average ν (state b)).IsPositive) := by
  sorry

end OMA.S_mo_262106
