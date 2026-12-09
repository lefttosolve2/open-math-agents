import Mathlib.Algebra.Polynomial.Degree.Defs

namespace OMA.S_mo_229807

/-- An additive derivation on a field `F`: an additive map `d : F → F` satisfying the
Leibniz rule `d (a * b) = a * d b + d a * b` for all `a, b : F`. Includes `d = 0`. -/
structure FieldDerivation (F : Type*) [Field F] where
  /-- The underlying map `F → F`. -/
  toFun : F → F
  /-- Additivity: `d (a + b) = d a + d b`. -/
  map_add : ∀ a b : F, toFun (a + b) = toFun a + toFun b
  /-- Leibniz rule: `d (a * b) = a * d b + d a * b`. -/
  map_mul : ∀ a b : F, toFun (a * b) = a * toFun b + toFun a * b

/-- Coefficientwise application of a derivation `d` to a polynomial `q : Polynomial F`. -/
noncomputable def mapDeriv {F : Type*} [Field F] (d : FieldDerivation F)
    (q : Polynomial F) : Polynomial F :=
  q.sum fun j b => Polynomial.monomial j (d.toFun b)

/-- Left multiplication by `T` in the `d`-polynomial (Ore) ring `F_d{T}`, implementing
the commutation rule `T * a = a * T + d a`. -/
noncomputable def mulT {F : Type*} [Field F] (d : FieldDerivation F)
    (q : Polynomial F) : Polynomial F :=
  Polynomial.X * q + mapDeriv d q

/-- Multiplication in the ring of `d`-polynomials `F_d{T}`, equal to `Polynomial F` as an
additive group with multiplication deformed by `T * a = a * T + d a` for all `a : F`. -/
noncomputable def oreMul {F : Type*} [Field F] (d : FieldDerivation F)
    (p q : Polynomial F) : Polynomial F :=
  p.sum fun i a => Polynomial.C a * (mulT d)^[i] q

/-- Ordered product of a list of `d`-polynomials in `F_d{T}`. -/
noncomputable def oreProd {F : Type*} [Field F] (d : FieldDerivation F) :
    List (Polynomial F) → Polynomial F
  | [] => 1
  | f :: fs => oreMul d f (oreProd d fs)

/-- A linear polynomial in `F_d{T}`: of the form `a * T + b` with `a ≠ 0`. -/
def IsLinearFactor {F : Type*} [Field F] (f : Polynomial F) : Prop :=
  ∃ a b : F, a ≠ 0 ∧ f = Polynomial.C a * Polynomial.X + Polynomial.C b

/-- A field `F` is `d`-closed if every non-constant `d`-polynomial in `F_d{T}` factors
into linear factors over `F`. -/
def IsDClosed {F : Type*} [Field F] (d : FieldDerivation F) : Prop :=
  ∀ p : Polynomial F, 1 ≤ p.natDegree →
    ∃ fs : List (Polynomial F), (∀ f ∈ fs, IsLinearFactor f) ∧ p = oreProd d fs

/-- A field `F` is naively differentially closed if it is `d`-closed for every derivation
`d` on `F`. -/
def IsNaivelyDiffClosed (F : Type*) [Field F] : Prop :=
  ∀ d : FieldDerivation F, IsDClosed d

universe u v

/-- Does every field `F` of characteristic zero admit a field extension `K` that is
naively differentially closed (i.e., `d`-closed for every derivation `d` on `K`)? -/
theorem main :
    ∀ (F : Type u) [Field F] [CharZero F],
      ∃ (K : Type max u v) (_ : Field K), Nonempty (F →+* K) ∧ IsNaivelyDiffClosed K := by
  sorry

end OMA.S_mo_229807
