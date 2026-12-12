import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Data.List.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.BigOperators

/-!
# Division in the universal enveloping algebra

Source: https://mathoverflow.net/questions/344212
Credit: @Qianfanshuihe

Rik Voorhaar asks how to recover the integral PBW coordinates t of an
existing right quotient P' in P * P' = Q without building a weight-space
matrix. We work in the integral form on the given Chevalley generators.
The input includes the ordered PBW coordinate map B. Its defining
condition below specifies the image of every commutative monomial by an
ordered word. We derive the product rule for highest layers from Lie
commutators, without assuming a formula for the product of PBW monomials.

The algorithm works for any finite free integral Lie algebra equipped
with such coordinates and for all exact inputs, including the stated
weight spaces. Recovering the actual t preserves its prescribed weight.
The divisor is nonzero as in the promised division problem. The algorithm
does not take t as input. It uses ordinary commutative integer division
on an entire highest homogeneous layer at a time. The second component
counts calls to PBW multiplication, not scalar operations or running time.
The algorithm uses the standard PBW filtration and polynomial division.
Mathlib marks its polynomial operations noncomputable.
-/

namespace OMA.S_mo_344212
open MvPolynomial
variable {r : ℕ}
abbrev Poly (r : ℕ) := MvPolynomial (Fin r) ℤ

/-- PBW coordinates on the integral enveloping algebra. The linear identification
sends the ordinary commutative monomials to the ordered words on a given basis. -/
def orderedPBW {L : Type} [LieRing L] [LieAlgebra ℤ L] (b : Module.Basis (Fin r) ℤ L)
    (B : Poly r ≃ₗ[ℤ] UniversalEnvelopingAlgebra ℤ L) : Prop :=
  ∀ w : List (Fin r), w.Pairwise (· ≤ ·) →
    B ((w.map fun i => X i).prod) =
      (w.map fun i => UniversalEnvelopingAlgebra.ι ℤ (b i)).prod

open MonomialOrder

/-- Candidate leading monomial of the quotient. On exact input, the subtraction
of exponents and the division of signed coefficients are both exact. -/
noncomputable def commHead (P Q : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) ℤ :=
  monomial (degLex.degree Q - degLex.degree P) (degLex.leadingCoeff Q / degLex.leadingCoeff P)

/-- Long division for input promised to be an exact multiple of a nonzero divisor.
Stop when the residual vanishes or when the prescribed fuel runs out. -/
noncomputable def commDiv (P : MvPolynomial (Fin r) ℤ) :
    MvPolynomial (Fin r) ℤ → ℕ → MvPolynomial (Fin r) ℤ
  | _, 0 => 0
  | Q, n + 1 =>
    if Q = 0 then 0 else
      let t := commHead P Q
      t + commDiv P (Q - P * t) n

/-- The number of distinct total degrees in the support. -/
noncomputable def layerCount {r : ℕ} (p : MvPolynomial (Fin r) ℤ) : ℕ :=
  (p.support.image Finsupp.degree).card

/-- PBW coordinates of one product in the integral enveloping algebra. -/
noncomputable def pbwMul {L : Type} [LieRing L] [LieAlgebra ℤ L]
    (B : Poly r ≃ₗ[ℤ] UniversalEnvelopingAlgebra ℤ L) (p t : Poly r) : Poly r :=
  B.symm (B p * B t)

/-- Whole highest layer of an exact right quotient, computed using just
commutative integral polynomial arithmetic. -/
noncomputable def layer (p q : Poly r) : Poly r :=
  commDiv (homogeneousComponent p.totalDegree p) (homogeneousComponent q.totalDegree q)
    ((q.totalDegree - p.totalDegree + 1) ^ r)

/-- Return the quotient and count calls to PBW multiplication, one per residual
update. No weight-space basis enumeration is used. -/
noncomputable def recover {L : Type} [LieRing L] [LieAlgebra ℤ L]
    (B : Poly r ≃ₗ[ℤ] UniversalEnvelopingAlgebra ℤ L) (p : Poly r) :
    Poly r → ℕ → Poly r × ℕ
  | _, 0 => (0, 0)
  | q, n + 1 =>
    if q = 0 then (0, 0) else
      let t := layer p q
      let z := recover B p (q - pbwMul B p t) n
      (t + z.1, z.2 + 1)

theorem main : ∀ (r : ℕ) (L : Type) [LieRing L] [LieAlgebra ℤ L]
    (b : Module.Basis (Fin r) ℤ L)
    (B : Poly r ≃ₗ[ℤ] UniversalEnvelopingAlgebra ℤ L), orderedPBW b B →
    ∀ p q t : Poly r, p ≠ 0 → B p * B t = B q →
      recover B p q (q.totalDegree - p.totalDegree + 1) = (t, layerCount t) ∧
      layerCount t ≤ q.totalDegree - p.totalDegree + 1 := by
  sorry

end OMA.S_mo_344212
