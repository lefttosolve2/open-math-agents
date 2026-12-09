import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Finite-dimensional representations of the rank-1 DAHA at `t = -q^(-n/2)`

Source: https://mathoverflow.net/questions/234091

In the polynomial representation of the rank-1 double affine Hecke algebra (DAHA)
defined by
`(T - t^(1/2))(T + t^(-1/2)) = 0`, `T X T = X^(-1)`, `T Y^(-1) T = Y`, and
`Y^(-1) X^(-1) Y X T^2 q^(1/2) = 1`
acting on `K[X, X^(-1)]` (with `q = (q^(1/2))^2`, `t = (t^(1/2))^2`, reflection
`s(X) = X^(-1)`, affine involution `pi(X) = q^(1/2) X^(-1)`, Demazure-Lusztig operator
`T`, and Cherednik operator `Y = pi o T`), this file formalizes the full resolution of
both questions on MathOverflow 234091:

1. Over `ℂ`, for any `q ≠ 0, 1` and `n ≥ 1`, taking `k = -n/2 + (π * I) / log q`
   (i.e. `k = -n/2 + log_q(-1)`) yields `exp(k * log q) = -q^(-n/2)`.
2. Over any field `K` with `2 ≠ 0` and `q^(1/2), t^(1/2) ∈ Kˣ` such that `q = (q^(1/2))^2`
   is not a root of unity, at the specialization `t = -(q^(1/2))^(-n)` (`n ≥ 1`):
   - Unique monic non-symmetric Macdonald polynomials `e_m` exist for every `m : ℤ`
     (all `Y`-eigenvalues are distinct, with no poles even when `n` is even).
   - The intertwiners `B_n` and `B_{-n}` specialize to `t^(1/2)(T - t^(1/2))` and
     `t^(1/2)(T + t^(-1/2))`, satisfying `B_n(e_n) = e_{-n}` and `B_{-n}(e_{-n}) = 0`.
   - The quoted identity `T(e_{-n}) = t^(1/2) e_{-n}` and `s(e_{-n}) = e_{-n}` is false:
     instead `T(e_{-n}) = -t^(-1/2) e_{-n}`, `pi(e_{-n}) = e_{-n}`,
     `T_0(e_{-n}) = -t^(-1/2) e_{-n}`, and `e_{-n}` equals the explicit product
     `X^(-n) * ∏ j < n, (1 + (q^(1/2))^(n - 2 - 2*j) X^2)`.
   - The principal ideal `(e_{-n})` is DAHA-invariant and `K[X, X^(-1)] / (e_{-n})` has
     dimension `2 * n`.
   - By contrast, at `t = +(q^(1/2))^(-n)` (Sec. 2.8.1): for odd `n`, the unique monic
     `e_{-n}^+` still satisfies `T(e_{-n}^+) = -t^(-1/2) e_{-n}^+` (and neither
     `T(e_{-n}^+) = t^(1/2) e_{-n}^+` nor `s(e_{-n}^+) = e_{-n}^+`), but satisfies
     `pi(e_{-n}^+) = -e_{-n}^+` (opposite sign); for even `n = 2*r` (`r ≥ 1`), the
     eigenvalue collision `λ_r = λ_{-r}` and denominator vanishing `t * q^r - 1 = 0`
     occur.
-/

namespace OMA.S_mo_234091

/-- Laurent polynomials `K[X, X⁻¹]`. -/
abbrev LPoly (K : Type*) [Field K] : Type _ := LaurentPolynomial K

/-- Monomial `X^m` in `K[X, X⁻¹]`. -/
noncomputable def mon {K : Type*} [Field K] (m : ℤ) : LPoly K :=
  LaurentPolynomial.T m

/-- Construct a `K`-linear endomorphism of `K[X, X⁻¹]` from its values on monomials `X^m`. -/
noncomputable def lpolyLin {K : Type*} [Field K] (g : ℤ → LPoly K) : LPoly K →ₗ[K] LPoly K :=
  let φ : (ℤ →₀ K) →ₗ[K] LPoly K :=
    Finsupp.lsum K (fun m : ℤ => (LinearMap.id : K →ₗ[K] K).smulRight (g m))
  { toFun := fun f => φ f.coeff
    map_add' := fun f₁ f₂ => Eq.trans (congrArg φ (AddMonoidAlgebra.coeff_add f₁ f₂))
      (φ.map_add f₁.coeff f₂.coeff)
    map_smul' := fun c f => Eq.trans (congrArg φ (AddMonoidAlgebra.coeff_smul c f))
      (φ.map_smul c f.coeff) }

/-- Cherednik's ordering rank on `ℤ`: `0 ≺ 1 ≺ -1 ≺ 2 ≺ -2 ≺ ...`. -/
def cherednikRank : ℤ → ℕ
  | Int.ofNat 0 => 0
  | Int.ofNat (k + 1) => 2 * k + 1
  | Int.negSucc k => 2 * k + 2

/-- Action of the Demazure-Lusztig operator `T` on the basis monomial `X^m`. -/
noncomputable def demazureTBasis {K : Type*} [Field K] (th : K) : ℤ → LPoly K
  | Int.ofNat 0 => th • (1 : LPoly K)
  | Int.ofNat (k + 1) =>
      th • mon (-(k + 1 : ℤ)) -
        (th - th⁻¹) • ∑ j ∈ Finset.range (k + 1), mon (2 * (j : ℤ) - (k + 1 : ℤ))
  | Int.negSucc k =>
      th • mon (k + 1 : ℤ) +
        (th - th⁻¹) • ∑ j ∈ Finset.range (k + 1), mon (2 * (j : ℤ) - (k + 1 : ℤ))

/-- The Demazure-Lusztig operator `T` on `K[X, X⁻¹]`. -/
noncomputable def demazureT {K : Type*} [Field K] (th : K) : LPoly K →ₗ[K] LPoly K :=
  lpolyLin (demazureTBasis th)

/-- The inverse Demazure-Lusztig operator `T⁻¹ = T - (t^(1/2) - t^(-1/2))`. -/
noncomputable def demazureTInv {K : Type*} [Field K] (th : K) : LPoly K →ₗ[K] LPoly K :=
  demazureT th - (th - th⁻¹) • LinearMap.id

/-- The reflection `s : f(X) ↦ f(X⁻¹)` on `K[X, X⁻¹]`. -/
noncomputable def reflS {K : Type*} [Field K] : LPoly K →ₗ[K] LPoly K :=
  lpolyLin (fun m : ℤ => mon (-m))

/-- The affine involution `π : f(X) ↦ f(q^(1/2) X⁻¹)` on `K[X, X⁻¹]`. -/
noncomputable def piOp {K : Type*} [Field K] (qh : K) : LPoly K →ₗ[K] LPoly K :=
  lpolyLin (fun m : ℤ => qh ^ m • mon (-m))

/-- The Cherednik operator `Y = π ∘ T` on `K[X, X⁻¹]`. -/
noncomputable def cherednikY {K : Type*} [Field K] (qh th : K) : LPoly K →ₗ[K] LPoly K :=
  (piOp qh).comp (demazureT th)

/-- The inverse Cherednik operator `Y⁻¹ = T⁻¹ ∘ π` on `K[X, X⁻¹]`. -/
noncomputable def cherednikYInv {K : Type*} [Field K] (qh th : K) : LPoly K →ₗ[K] LPoly K :=
  (demazureTInv th).comp (piOp qh)

/-- The affine Hecke generator `T₀ = π ∘ T ∘ π` on `K[X, X⁻¹]`. -/
noncomputable def demazureT0 {K : Type*} [Field K] (qh th : K) : LPoly K →ₗ[K] LPoly K :=
  (piOp qh).comp ((demazureT th).comp (piOp qh))

/-- The `Y`-eigenvalue `q^(-m_♯)` of the non-symmetric Macdonald polynomial `e_m`. -/
noncomputable def yEig {K : Type*} [Field K] (qh th : K) (m : ℤ) : K :=
  if 0 < m then th⁻¹ * qh ^ (-m) else th * qh ^ (-m)

/-- Specification of the monic non-symmetric Macdonald polynomial `e_m(X)`. -/
def IsNSMacdonald {K : Type*} [Field K] (qh th : K) (m : ℤ) (f : LPoly K) : Prop :=
  f.coeff m = 1 ∧
    (∀ j : ℤ, f.coeff j ≠ 0 → cherednikRank j ≤ cherednikRank m) ∧
    cherednikY qh th f = yEig qh th m • f

/-- Intertwiner `B_n = t^(1/2) (T + (t^(1/2) - t^(-1/2)) / (t q^n - 1))` for `n > 0`. -/
noncomputable def intertwinerBPos {K : Type*} [Field K] (qh th : K) (n : ℕ) :
    LPoly K →ₗ[K] LPoly K :=
  th • (demazureT th + ((th - th⁻¹) / (th ^ 2 * (qh ^ 2) ^ n - 1)) • LinearMap.id)

/-- Intertwiner `B_{-n} = t^(1/2) (T + (t^(1/2) - t^(-1/2)) / (t⁻¹ q^(-n) - 1))` for `n > 0`. -/
noncomputable def intertwinerBNeg {K : Type*} [Field K] (qh th : K) (n : ℕ) :
    LPoly K →ₗ[K] LPoly K :=
  th • (demazureT th + ((th - th⁻¹) / ((th ^ 2)⁻¹ * ((qh ^ 2) ^ n)⁻¹ - 1)) • LinearMap.id)

/-- Closed-form polynomial `X^(-n) * ∏ j < n, (1 + sgn * (q^(1/2))^(n - 2 - 2*j) X^2)`. -/
noncomputable def closedNegMac {K : Type*} [Field K] (qh : K) (n : ℕ) (sgn : K) : LPoly K :=
  mon (-(n : ℤ)) *
    ∏ j ∈ Finset.range n,
      (1 + (sgn * qh ^ ((n : ℤ) - 2 - 2 * (j : ℤ))) • mon (2 : ℤ))

/-- The four defining relations of the rank-1 DAHA on `K[X, X⁻¹]`, together with the
Demazure-Lusztig formula for `T`. -/
def SatisfiesRank1DAHA {K : Type*} [Field K] (qh th : K) : Prop :=
  (∀ f : LPoly K,
    (mon 2 - 1) * demazureT th f =
      th • ((mon 2 - 1) * reflS f) + (th - th⁻¹) • (reflS f - f)) ∧
  (∀ f : LPoly K,
    demazureT th (demazureT th f + th⁻¹ • f) - th • (demazureT th f + th⁻¹ • f) = 0) ∧
  (∀ f : LPoly K, demazureT th (mon 1 * demazureT th f) = mon (-1) * f) ∧
  (∀ f : LPoly K, demazureT th (cherednikYInv qh th (demazureT th f)) = cherednikY qh th f) ∧
  (∀ f : LPoly K,
    cherednikYInv qh th (mon (-1) * cherednikY qh th (mon 1 * demazureT th (demazureT th (qh • f))))
      = f)

/-- Complete resolution of both questions on MathOverflow 234091. -/
theorem main :
    (∀ (q : ℂ) (n : ℕ), q ≠ 0 → q ≠ 1 → 0 < n →
      let k : ℂ := -(n : ℂ) / 2 + (Real.pi * Complex.I) / Complex.log q
      Complex.exp (Complex.log q * ((Real.pi * Complex.I) / Complex.log q)) = -1 ∧
      Complex.exp (k * Complex.log q) =
        -(Complex.exp ((1 / 2 : ℂ) * Complex.log q)) ^ (-(n : ℤ))) ∧
    (∀ (K : Type) [Field K] (qh th : K), qh ≠ 0 → th ≠ 0 →
      SatisfiesRank1DAHA qh th) ∧
    (∀ (K : Type) [Field K] (qh th : K) (n : ℕ),
      (2 : K) ≠ 0 → qh ≠ 0 → th ≠ 0 → 0 < n →
      (∀ m : ℕ, 0 < m → (qh ^ 2) ^ m ≠ 1) →
      th ^ 2 = -(qh ^ n)⁻¹ →
      (∀ m : ℤ, ∃! f : LPoly K, IsNSMacdonald qh th m f) ∧
      intertwinerBPos qh th n = th • (demazureT th - th • LinearMap.id) ∧
      intertwinerBNeg qh th n = th • (demazureT th + th⁻¹ • LinearMap.id) ∧
      (∀ en en_neg : LPoly K,
        IsNSMacdonald qh th (n : ℤ) en →
        IsNSMacdonald qh th (-(n : ℤ)) en_neg →
        intertwinerBPos qh th n en = en_neg ∧
        intertwinerBNeg qh th n en_neg = 0 ∧
        en_neg = closedNegMac qh n 1 ∧
        demazureT th en_neg = (-th⁻¹) • en_neg ∧
        demazureT th en_neg ≠ th • en_neg ∧
        reflS en_neg ≠ en_neg ∧
        piOp qh en_neg = en_neg ∧
        demazureT0 qh th en_neg = (-th⁻¹) • en_neg) ∧
      (∀ f ∈ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K)),
        demazureT th f ∈ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K)) ∧
        piOp qh f ∈ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K))) ∧
      Module.finrank K (LPoly K ⧸ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K))) =
        2 * n) ∧
    (∀ (K : Type) [Field K] (qh th : K) (n : ℕ),
      (2 : K) ≠ 0 → qh ≠ 0 → th ≠ 0 → 0 < n →
      (∀ m : ℕ, 0 < m → (qh ^ 2) ^ m ≠ 1) →
      th ^ 2 = (qh ^ n)⁻¹ →
      (Odd n →
        (∃! f : LPoly K, IsNSMacdonald qh th (-(n : ℤ)) f) ∧
        IsNSMacdonald qh th (-(n : ℤ)) (closedNegMac qh n (-1)) ∧
        demazureT th (closedNegMac qh n (-1)) = (-th⁻¹) • closedNegMac qh n (-1) ∧
        demazureT th (closedNegMac qh n (-1)) ≠ th • closedNegMac qh n (-1) ∧
        reflS (closedNegMac qh n (-1)) ≠ closedNegMac qh n (-1) ∧
        piOp qh (closedNegMac qh n (-1)) = -closedNegMac qh n (-1) ∧
        piOp qh (closedNegMac qh n (-1)) ≠ closedNegMac qh n (-1)) ∧
      (∀ r : ℕ, 0 < r → n = 2 * r →
        yEig qh th (r : ℤ) = yEig qh th (-(r : ℤ)) ∧
        th ^ 2 * (qh ^ 2) ^ r - 1 = 0)) := by
  sorry

end OMA.S_mo_234091
