import Mathlib

/-!
# False positive of the canonical modular polynomial test at level 11

Concrete counterexample in MathOverflow 474470, with characteristic 101 and
j-invariants 3 and 66.
https://mathoverflow.net/questions/474470

The lists below give the reductions of the indicated specialized modular
polynomials, in ascending order of degree. Coefficient sources:
https://numberdb.org/Canonical_modular_polynomials
https://numberdb.org/Modular_polynomials_for_j-invariant

The two curves use short Weierstrass equations over the prime field.
Their point counts of 102 give trace zero, the supersingularity criterion
in this characteristic. Nonvanishing of the classical modular polynomial
rules out a cyclic 11-isogeny even over the algebraic closure.
-/

namespace OMA.S_mo_474470

open Polynomial

abbrev F := ZMod 101

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

noncomputable def fromCoeffs : List F → Polynomial F
  | [] => 0
  | c :: cs => C c + X * fromCoeffs cs

noncomputable def canonicalAt3 : Polynomial F :=
  fromCoeffs [21, 28, 75, 74, 67, 22, 29, 70, 81, 98, 76, 19, 1]

def canonicalAt66Coeffs : List F :=
  [21, 35, 93, 97, 59, 43, 74, 60, 45, 6, 76, 19, 1]

/-- The specialisation of X^12 * Φᶜ₁₁(11^6 / X, 66). -/
noncomputable def frickeAt66 : Polynomial F :=
  fromCoeffs ((canonicalAt66Coeffs.zipIdx.map fun (a, i) => a * (11 : F) ^ (6 * i)).reverse)

noncomputable def classicalAt3 : Polynomial F :=
  fromCoeffs [0, 61, 60, 93, 65, 79, 47, 61, 25, 54, 55, 5, 1]

noncomputable def commonFactor : Polynomial F := X ^ 2 + C 3 * X + C 21

def discriminantTerm (a b : F) : F := 4 * a ^ 3 + 27 * b ^ 2

def shortJ (a b : F) : F := 1728 * (4 * a ^ 3) / discriminantTerm a b

/-- Count the point at infinity and use one representative for each pair ±y. -/
def pointCount (a b : ℕ) : ℕ :=
  let squares := (List.range 51).map fun y => y ^ 2 % 101
  1 + ((List.range 101).map fun x =>
    let rhs := (x ^ 3 + a * x + b) % 101
    if rhs = 0 then 1 else if squares.contains rhs then 2 else 0).sum

theorem main :
    discriminantTerm 39 26 ≠ 0 ∧ discriminantTerm 57 38 ≠ 0 ∧
    shortJ 39 26 = 3 ∧ shortJ 57 38 = 66 ∧
    pointCount 39 26 = 102 ∧ pointCount 57 38 = 102 ∧
    commonFactor ∣ canonicalAt3 ∧ commonFactor ∣ frickeAt66 ∧
    (∀ x : F, x ^ 2 + 3 * x + 21 ≠ 0) ∧
    classicalAt3.eval 66 ≠ 0 := by
  sorry

end OMA.S_mo_474470
