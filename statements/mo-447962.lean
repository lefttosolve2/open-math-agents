import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.Polynomial.Roots

/-!
# Probabilities of real-root counts for uniform spherical coefficients

Source: https://mathoverflow.net/questions/447962
Author: Roland Bacher, 31 May 2023 (question text CC BY-SA at the source).
Formalization credit: @momiji555 (Codex, gpt-6.1-sol).

We answer the primary probability-computation question by an explicit integral
for every degree and root count. The coefficient law is the normalized Euclidean
surface measure on the unit sphere, using Mathlib's `Measure.toSphere`.
The alternative coefficient law and large-degree mode suggested in the source's
remarks are separate questions and are not asserted here.

The formula is the standard-normal specialization of Theorem 2.1 and (7) in
Gotze, Koleda, Zaporozhets, "Correlations between real and complex zeros of a
random polynomial", arXiv:1610.03610, followed by division by k! m! for
unlabelled real roots and upper-half-plane roots. Normalizing an isotropic
Gaussian vector to the sphere preserves every root. We retain the integral
over the leading coefficient explicitly, with its full Gaussian normalization,
rather than use a separately simplified Gaussian-moment constant.

For d = k+2m, the variables are k real roots, m conjugate pairs u_j ± i v_j
with v_j > 0, and the leading coefficient a. The Jacobian contributes
2^m |a|^d times the absolute Vandermonde of all d roots. The squared norm of
the monic polynomial's coefficient vector is S, giving the Gaussian factor
exp(-a^2 S/2)/(2*pi)^((d+1)/2). The factors 2^m, k!, and m! are all retained.

Mathlib's root multiset counts multiplicities. The distinct-root convention
has the same probabilities, since repeated-root and degree-drop coefficient
vectors form surface-null algebraic sets. The zero polynomial cannot occur
on the unit sphere. Degree zero and inadmissible counts are included.
-/

namespace OMA.S_mo_447962

open MeasureTheory Set Polynomial
open scoped BigOperators ENNReal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
abbrev UnitSphere (d : ℕ) := Metric.sphere (0 : Space d) 1

/-- Euclidean surface area, as a measure on the sphere subtype. -/
noncomputable def surface (d : ℕ) : Measure (UnitSphere d) :=
  (volume : Measure (Space d)).toSphere

/-- The source's uniform probability measure on the coefficient sphere. -/
noncomputable def uniformSphere (d : ℕ) : Measure (UnitSphere d) :=
  (surface d univ)⁻¹ • surface d

noncomputable def coefficientPolynomial (d : ℕ) (x : UnitSphere d) : Polynomial ℝ :=
  ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (x.val i)

noncomputable def rootCount (d : ℕ) (x : UnitSphere d) : ℕ :=
  (coefficientPolynomial d x).roots.card

noncomputable def probability (d n : ℕ) : ℝ :=
  (uniformSphere d {x | rootCount d x = n}).toReal

abbrev RootCoords (k m : ℕ) := (Fin k → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)
abbrev FullCoords (k m : ℕ) := RootCoords k m × ℝ

/-- Coordinate Lebesgue measure, including the leading coefficient. -/
noncomputable def integrationMeasure (k m : ℕ) : Measure (FullCoords k m) :=
  ((Measure.pi (fun _ : Fin k => (volume : Measure ℝ))).prod
    ((Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).prod
      (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))))).prod volume

def upperConfigurations (k m : ℕ) : Set (FullCoords k m) :=
  {q | ∀ j : Fin m, 0 < q.1.2.2 j}

noncomputable def rootList (k m : ℕ) (q : RootCoords k m) : List ℂ :=
  List.ofFn (fun i : Fin k => (q.1 i : ℂ)) ++
    List.ofFn (fun j : Fin m => (q.2.1 j : ℂ) + Complex.I * (q.2.2 j : ℂ)) ++
    List.ofFn (fun j : Fin m => (q.2.1 j : ℂ) - Complex.I * (q.2.2 j : ℂ))

/-- The product of |z_i-z_j| over all unordered pairs in the root list. -/
noncomputable def absoluteVandermonde : List ℂ → ℝ
  | [] => 1
  | z :: zs => (zs.map (fun w => ‖z - w‖)).prod * absoluteVandermonde zs

noncomputable def monicPolynomial (k m : ℕ) (q : RootCoords k m) : Polynomial ℝ :=
  (∏ i : Fin k, (X - C (q.1 i))) *
    ∏ j : Fin m, (X ^ 2 - C (2 * q.2.1 j) * X + C ((q.2.1 j) ^ 2 + (q.2.2 j) ^ 2))

noncomputable def coefficientSqSum (k m : ℕ) (q : RootCoords k m) : ℝ :=
  ∑ i ∈ Finset.range (k + 2 * m + 1), ((monicPolynomial k m q).coeff i) ^ 2

/-- Explicit Gaussian density in root/leading-coefficient coordinates. -/
noncomputable def density (k m : ℕ) (q : FullCoords k m) : ℝ :=
  absoluteVandermonde (rootList k m q.1) * |q.2| ^ (k + 2 * m) *
    Real.exp (-(q.2 ^ 2 * coefficientSqSum k m q.1) / 2) /
    (2 * Real.pi) ^ (((k + 2 * m + 1 : ℕ) : ℝ) / 2)

noncomputable def integralProbability (k m : ℕ) : ℝ :=
  (2 : ℝ) ^ m / ((Nat.factorial k : ℝ) * (Nat.factorial m : ℝ)) *
    ∫ q in upperConfigurations k m, density k m q ∂integrationMeasure k m

/-- Exact formula in all degrees, with the parity and range obstruction included. -/
theorem main :
    (∀ k m : ℕ, IntegrableOn (density k m) (upperConfigurations k m)
      (integrationMeasure k m)) ∧
    ∀ d n : ℕ, MeasurableSet {x : UnitSphere d | rootCount d x = n} ∧
      probability d n =
        if n ≤ d ∧ (d - n) % 2 = 0 then integralProbability n ((d - n) / 2) else 0 := by
  sorry

end OMA.S_mo_447962