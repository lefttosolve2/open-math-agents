import Mathlib

/-!
# The common-divisor convolution for rational curves on a Fermat hypersurface

Source: https://mathoverflow.net/questions/160695
Thibaut Pugin, An Algebraic Circle Method, Sections 2.1 and 2.4,
https://doi.org/10.7916/D8G166VP.

A binary form of degree r is represented by its polynomial on the affine chart v = 1.
Homogenization recovers a binary form from its coefficients of degrees at most r.
A common affine zero over the algebraic closure is equivalent to an irreducible
polynomial over k dividing every coordinate. At infinity the leading degree-r
coefficients cannot all vanish. These two conditions characterize basepoint-free
tuples. A degree-r morphism gives such a tuple by choosing an isomorphism from
its pullback of the hyperplane bundle to O(r). Changing this isomorphism multiplies
all coordinates by a single nonzero scalar. Making the first nonzero coordinate
monic selects a unique representative.

The expected dimension is obtained by subtracting the coefficient equations and
the dimension of the scalar action from the number of coordinates. It is signed
and is defined for every degree. There is no quotient by source automorphisms.

For a nonzero tuple the common homogeneous factor gives an effective divisor.
The affine part of the divisor is the monic polynomial factorization and the
multiplicity at infinity is the difference between the homogeneous and affine
degrees. A degree-s divisor contributes the weight q^(-(n+1-d)*s) after
normalizing. The full affine count also includes the zero tuple.

The divisor zeta series and the product over individual closed points converge
for nonnegative real t with q*t < 1. In the convolution t = q^(d-n-1).
If the normalized affine count is L + O(rho^r), the same rate bounds the
error upon replacing the weighted convolution by the degree-r map count times
the zeta value. This uses the reciprocal zeta polynomial at two consecutive
backward shifts. The Euler product gives no independent estimate of those
shifts. The printed formula fails even for the smooth Fermat hyperplane in
projective three-space over the field of two elements, where both zeta values
are finite and the printed error is the constant -3/4 in every degree r >= 2.
-/

noncomputable section

open Polynomial Finset

namespace OMA.S_mo_160695

scoped instance (priority := 2000) polynomialStrongGcd (k : Type*) [Field k] : StrongNormalizedGCDMonoid k[X] := by
  classical
  exact strongNormalizedGCDMonoidOfExistsGCD fun a b ↦
    ⟨EuclideanDomain.gcd a b, fun c ↦
      ⟨fun h ↦ EuclideanDomain.dvd_gcd h.1 h.2, fun h ↦
        ⟨h.trans (EuclideanDomain.gcd_dvd_left a b),
         h.trans (EuclideanDomain.gcd_dvd_right a b)⟩⟩⟩

scoped instance (priority := 2000) polynomialGcd (k : Type*) [Field k] :
    NormalizedGCDMonoid k[X] :=
  instNormalizedGCDMonoidOfStrongNormalizedGCDMonoid _

variable (k : Type*) [Field k] [Fintype k]

/-- A dehomogenized tuple on the affine Fermat cone. -/
abbrev Affine (n d r : ℕ) :=
  { x : Fin (n + 1) → k[X] //
    (∀ i, (x i).natDegree ≤ r) ∧ ∑ i, (x i) ^ d = 0 }

/-- A representative of a parameterized map, with the projective scalar fixed. -/
abbrev Maps (n d m : ℕ) :=
  { x : Fin (n + 1) → k[X] //
    ((∀ i, (x i).natDegree ≤ m) ∧ ∃ i, (x i).natDegree = m) ∧
    (∑ i, (x i) ^ d = 0) ∧ univ.gcd x = 1 ∧
    ∃ i, (x i).Monic ∧ ∀ j, j < i → x j = 0 }

/-- The convention on expected dimension used for the affine cone. -/
def affineDimension (n d r : ℕ) : ℤ :=
  ((n : ℤ) + 1) * ((r : ℤ) + 1) - ((d : ℤ) * r + 1)

/-- Expected dimension of the space of maps with the source parameter fixed. -/
def mapDimension (n d r : ℕ) : ℤ :=
  affineDimension n d r - 1

/-- Affine normalized count with the zero tuple removed. -/
def normalizedAffine (n d r : ℕ) : ℝ :=
  ((Nat.card (Affine k n d r) : ℝ) - 1) /
    (Fintype.card k : ℝ) ^ ((n + 1 - d) * r + n)

/-- Projective normalized count of parameterized maps. -/
def normalizedMaps (n d r : ℕ) : ℝ :=
  (Nat.card (Maps k n d r) : ℝ) /
    (Fintype.card k : ℝ) ^ ((n + 1 - d) * r + (n - 1))

/-- The projective-line zeta function in the variable of the divisor generating series. -/
def lineZeta (q t : ℝ) : ℝ := ((1 - t) * (1 - q * t))⁻¹

/-- A closed point is infinity or a monic irreducible on the affine chart. -/
abbrev Place := Option {p : k[X] // p.Monic ∧ Irreducible p}

/-- The residue-field degree of a closed point. -/
def placeDegree : Place k → ℕ
  | none => 1
  | some p => p.val.natDegree

/-- An effective divisor is a finite collection of closed points with multiplicity. -/
abbrev Divisor := Multiset (Place k)

/-- Its degree counts points with their residue-field degrees and multiplicities. -/
def divisorDegree (D : Divisor k) : ℕ := (D.map (placeDegree k)).sum

/-- Effective divisors of a specified degree. -/
abbrev Divisors (s : ℕ) := {D : Divisor k // divisorDegree k D = s}

/-- Normalized affine count including the zero tuple, using signed exponents. -/
def fullAffine (n d r : ℕ) : ℝ :=
  (Nat.card (Affine k n d r) : ℝ) / (Fintype.card k : ℝ) ^ affineDimension n d r

/-- Normalization for projective maps, valid also for negative expected dimension. -/
def fullMaps (n d r : ℕ) : ℝ :=
  (Nat.card (Maps k n d r) : ℝ) / (Fintype.card k : ℝ) ^ mapDimension n d r

/-- The equation count leaves this many parameters per degree of the map. -/
def slope (n d : ℕ) : ℤ := (n : ℤ) + 1 - d

/-- The series variable in the divisor convolution. -/
def weight (n d : ℕ) : ℝ := (Fintype.card k : ℝ) ^ (-slope n d)

/-- The zeta argument printed in the question, distinct from the convolution weight. -/
def printedArgument (n d : ℕ) : ℝ := (Fintype.card k : ℝ) * weight k n d

open Filter Asymptotics in
theorem main :
    (∀ n d r, mapDimension n d r = slope n d * r + n - 1) ∧
    (∀ s, Nat.card (Divisors k s) = ∑ j ∈ range (s + 1), Fintype.card k ^ j) ∧
    (∀ t : ℝ, 0 ≤ t → (Fintype.card k : ℝ) * t < 1 →
      HasSum (fun D : Divisor k ↦ t ^ divisorDegree k D) (lineZeta (Fintype.card k) t) ∧
      HasProd (fun p : Place k ↦ (1 - t ^ placeDegree k p)⁻¹) (lineZeta (Fintype.card k) t)) ∧
    (∀ n d, 0 < d → ∀ r,
      fullAffine k n d r =
        ((Fintype.card k : ℝ) ^ affineDimension n d r)⁻¹ +
        (1 - (Fintype.card k : ℝ)⁻¹) *
          ∑ m : Fin (r + 1), (Nat.card (Divisors k (r - (m : ℕ))) : ℝ) *
            weight k n d ^ (r - (m : ℕ)) * fullMaps k n d m) ∧
    (∀ n d, 0 < d → d < n →
      ∀ (L : ℝ) (ρ : ℝ), 0 < ρ → ρ < 1 →
        (fun r ↦ fullAffine k n d r - L) =O[atTop] (fun r ↦ ρ ^ r) →
        (fun r ↦ fullAffine k n d r -
          (1 - (Fintype.card k : ℝ)⁻¹) * lineZeta (Fintype.card k) (weight k n d) *
            fullMaps k n d r) =O[atTop] (fun r ↦ ρ ^ r)) ∧
    ¬ (fun r ↦ fullAffine (ZMod 2) 3 1 r -
      (1 - (2 : ℝ)⁻¹) * lineZeta 2 (printedArgument (ZMod 2) 3 1) *
        fullMaps (ZMod 2) 3 1 r) =O[atTop] (fun r ↦ weight (ZMod 2) 3 1 ^ r) := by sorry

end OMA.S_mo_160695
