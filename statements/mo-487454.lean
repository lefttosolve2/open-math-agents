import Mathlib
/-! # On rational varieties over the algebraic closure of the rationals
https://mathoverflow.net/questions/487454

Use a nonempty affine chart with finitely many equations. Describe a birational
map by inverse polynomial maps on nonempty principal opens, adjoining an inverse
variable on each side. Coefficients of the maps, points, and ideal-membership
certificates are parameterized by polynomials in finitely many scalar parameters
(every finite list of coefficients is obtained by specializing variables).
-/
namespace OMA.S_mo_487454
open MvPolynomial
abbrev P (K : Type*) [CommRing K] (m : ℕ) := MvPolynomial (Fin m) K
noncomputable def chart {K : Type*} [CommRing K] {m r : ℕ} (p : Fin r → P K m) (f : P K m) : Fin (r+1) → P K (m+1) :=
  Fin.lastCases (X (Fin.last m) * rename Fin.castSucc f - 1) (fun j => rename Fin.castSucc (p j))

def zeroAt {R L : Type*} [CommRing R] [Field L] (s : R →+* L) {m : ℕ} (p : P R m) := ∀ d, s (coeff d p) = 0

def combo {R L : Type*} [CommRing R] [Field L] (s : R →+* L) {m r : ℕ} (p : Fin r → P R m) (a : P R m) :=
  ∃ c : Fin r → P R m, zeroAt s (a - ∑ i, c i * p i)

def RationalOver {K L : Type*} [Field K] [Field L] (e : K →+* L) {m r : ℕ} (p : Fin r → P K m) (n : ℕ) : Prop :=
  ∃ (N : ℕ) (z : Fin N → L),
    let R := P K N
    let s := eval₂Hom e z
    ∃ (f : P R m) (g : P R n) (x : Fin (m+1) → R) (t : Fin (n+1) → R)
      (u : Fin (m+1) → P R (n+1)) (v : Fin (n+1) → P R (m+1)),
      let a := chart (fun i => map C (p i)) f
      let b := chart (Fin.elim0 : Fin 0 → P R n) g
      (∀ i, s (eval x (a i)) = 0) ∧ (∀ i, s (eval t (b i)) = 0) ∧
      (∀ i, combo s b (bind₁ u (a i))) ∧ (∀ i, combo s a (bind₁ v (b i))) ∧
      (∀ i, combo s a (bind₁ v (u i) - X i)) ∧ (∀ i, combo s b (bind₁ u (v i) - X i))

theorem main : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (e : K →+* ℂ) (m r n : ℕ) (p : Fin r → P K m),
    (Ideal.span (Set.range p)).IsPrime → RationalOver e p n → RationalOver (RingHom.id K) p n := by sorry
end OMA.S_mo_487454
