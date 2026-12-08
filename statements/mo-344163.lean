import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Endomorphisms of elliptic curves, resp formal groups

Source: https://mathoverflow.net/questions/344163

Let `E` be an elliptic curve over a number field `K`, let `ℰ^w` be a fixed Weierstrass model for
`E` over `R := ℤ[a₁, ..., a₆]`, let `ℰ` be the Néron model of `E` over the ring of integers `𝒪`
of `K`, and let `e` denote the unit section in `E(K)`, `ℰ^w(R)`, and `ℰ(𝒪)` respectively. Let
`F = Spf(𝒪_{ℰ^w, e}^∧)` be the formal group of `ℰ^w` along `e` and let `F_𝒪 = Spf(𝒪_{ℰ, e}^∧)`
be the formal group of `ℰ` along `e`.

- Question 1: Is the natural map `End_K(E) → End_{formal gps / R}(F)` a bijection (equivalently,
  a ring isomorphism)?
- Question 2: Is the natural map `End_K(E) → End_{formal gps / 𝒪}(F_𝒪)` a bijection (equivalently,
  a ring isomorphism)?

Note: `F` is formalized as the canonical one-dimensional formal group law in the parameter
`z = -x / y` along `e` over `R = ℤ[a₁, a₂, a₃, a₄, a₆]` (with formal group endomorphisms given
by power series `f ∈ R[[z]]` satisfying `f(0) = 0` and `f(F(z₁, z₂)) = F(f(z₁), f(z₂))`), and
`End_{formal gps / 𝒪}(F_𝒪)` is formalized via the Zariski-local identification of `ℰ^0` over each
localization `𝒪_𝔭` at a maximal ideal `𝔭` of `𝒪` with the smooth locus of a `𝔭`-minimal
Weierstrass model of `E`. Since the natural map from `End_K(E)` preserves the ring operations, it
is a ring isomorphism if and only if it is bijective.
-/

namespace OMA.S_mo_344163

open scoped Classical

/-- The coefficient subring `R := ℤ[a₁, a₂, a₃, a₄, a₆] ⊆ K` of a Weierstrass model `W` over `K`. -/
def coeffSubring {K : Type} [Field K] (W : WeierstrassCurve K) : Subring K :=
  Subring.closure ({W.a₁, W.a₂, W.a₃, W.a₄, W.a₆} : Set K)

/-- The fixed Weierstrass model `ℰ^w` over `R = ℤ[a₁, a₂, a₃, a₄, a₆]`. -/
def coeffModel {K : Type} [Field K] (W : WeierstrassCurve K) :
    WeierstrassCurve (coeffSubring W) where
  a₁ := ⟨W.a₁, Subring.subset_closure (Or.inl rfl)⟩
  a₂ := ⟨W.a₂, Subring.subset_closure (Or.inr (Or.inl rfl))⟩
  a₃ := ⟨W.a₃, Subring.subset_closure (Or.inr (Or.inr (Or.inl rfl)))⟩
  a₄ := ⟨W.a₄, Subring.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  a₆ := ⟨W.a₆, Subring.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

/-- Fixed-point iterates for the local expansion `w(z) = -1 / y ∈ S[[z]]` in `z = -x / y`, solving
`w = z^3 + a₁ z w + a₂ z^2 w + a₃ w^2 + a₄ z w^2 + a₆ w^3`. -/
noncomputable def weierstrassWIter {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    ℕ → PowerSeries S
  | 0 => 0
  | k + 1 =>
    let w := weierstrassWIter W k
    let z : PowerSeries S := PowerSeries.X
    z ^ 3 + PowerSeries.C W.a₁ * z * w + PowerSeries.C W.a₂ * z ^ 2 * w +
      PowerSeries.C W.a₃ * w ^ 2 + PowerSeries.C W.a₄ * z * w ^ 2 +
      PowerSeries.C W.a₆ * w ^ 3

/-- The canonical formal power series `w(z) ∈ S[[z]]` of a Weierstrass model `W` along `e`. -/
noncomputable def weierstrassW {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    PowerSeries S :=
  PowerSeries.mk fun n => PowerSeries.coeff n (weierstrassWIter W n)

/-- Geometric-series inverse `(1 - u)⁻¹ = ∑_{k ≥ 0} u^k` in `S[[z]]` for `u` with `u(0) = 0`. -/
noncomputable def geomInvOneSub {S : Type*} [CommRing S] (u : PowerSeries S) :
    PowerSeries S :=
  PowerSeries.mk fun n =>
    Finset.sum (Finset.range (n + 1)) fun k => PowerSeries.coeff n (u ^ k)

/-- Geometric-series inverse `(1 + u)⁻¹ = ∑_{k ≥ 0} (-u)^k` in `S[[z₁, z₂]]` for `u(0, 0) = 0`. -/
noncomputable def mvGeomInvOneAdd {S : Type*} [CommRing S]
    (u : MvPowerSeries (Fin 2) S) : MvPowerSeries (Fin 2) S :=
  fun d =>
    Finset.sum (Finset.range (d 0 + d 1 + 1)) fun k => MvPowerSeries.coeff d ((-u) ^ k)

/-- The formal inversion power series `i(z) = -z / (1 - a₁ z - a₃ w(z)) ∈ S[[z]]` of `W`. -/
noncomputable def formalInv {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    PowerSeries S :=
  let z : PowerSeries S := PowerSeries.X
  let w := weierstrassW W
  (-z) * geomInvOneSub (PowerSeries.C W.a₁ * z + PowerSeries.C W.a₃ * w)

/-- The divided-difference power series `λ(z₁, z₂) = (w(z₂) - w(z₁)) / (z₂ - z₁) ∈ S[[z₁, z₂]]`. -/
noncomputable def formalLambda {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    MvPowerSeries (Fin 2) S :=
  fun d => PowerSeries.coeff (d 0 + d 1 + 1) (weierstrassW W)

/-- The formal group law `F(z₁, z₂) ∈ S[[z₁, z₂]]` of the formal neighborhood
`Spf(𝒪_{W, e}^∧)` of the unit section `e` of a Weierstrass model `W` over `S`. -/
noncomputable def formalGroupLaw {S : Type*} [CommRing S] (W : WeierstrassCurve S) :
    MvPowerSeries (Fin 2) S :=
  let z₁ : MvPowerSeries (Fin 2) S := MvPowerSeries.X 0
  let z₂ : MvPowerSeries (Fin 2) S := MvPowerSeries.X 1
  let lam := formalLambda W
  let w₁ : MvPowerSeries (Fin 2) S := PowerSeries.subst z₁ (weierstrassW W)
  let nu := w₁ - lam * z₁
  let num := MvPowerSeries.C W.a₁ * lam + MvPowerSeries.C W.a₃ * lam ^ 2 +
    MvPowerSeries.C W.a₂ * nu + MvPowerSeries.C (2 * W.a₄) * lam * nu +
    MvPowerSeries.C (3 * W.a₆) * lam ^ 2 * nu
  let den := MvPowerSeries.C W.a₂ * lam + MvPowerSeries.C W.a₄ * lam ^ 2 +
    MvPowerSeries.C W.a₆ * lam ^ 3
  let z₃ := -z₁ - z₂ - num * mvGeomInvOneAdd den
  PowerSeries.subst z₃ (formalInv W)

/-- Predicate that `f ∈ S[[z]]` is an endomorphism of the one-dimensional formal group over `S`
with group law `F`, i.e. `f(0) = 0` and `f(F(z₁, z₂)) = F(f(z₁), f(z₂))`. -/
def IsFormalGroupEnd {S : Type*} [CommRing S] (F : MvPowerSeries (Fin 2) S)
    (f : PowerSeries S) : Prop :=
  PowerSeries.constantCoeff f = 0 ∧
    PowerSeries.subst F f =
      MvPowerSeries.subst
        (![PowerSeries.subst (MvPowerSeries.X (R := S) (0 : Fin 2)) f,
           PowerSeries.subst (MvPowerSeries.X (R := S) (1 : Fin 2)) f]) F

/-- The set `End_{formal gps / S}(F)` of `S`-endomorphisms of the formal group with law `F`. -/
def FormalGroupEnd {S : Type*} [CommRing S] (F : MvPowerSeries (Fin 2) S) : Type _ :=
  { f : PowerSeries S // IsFormalGroupEnd F f }

/-- A `K`-endomorphism of the elliptic curve defined by a Weierstrass curve `W` over `K`: a
functorial family of group endomorphisms on `L`-points over field extensions `L / K` that is
either zero or represented on a nonempty Zariski-open subset of affine points by rational
functions over `K`. -/
def IsEllipticEnd {K : Type} [Field K] (W : WeierstrassCurve K)
    (φ : ∀ (L : Type) [Field L] [Algebra K L],
      (W.toAffine.baseChange L).Point →+ (W.toAffine.baseChange L).Point) : Prop :=
  (∀ (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂]
    (σ : L₁ →ₐ[K] L₂) (P : (W.toAffine.baseChange L₁).Point),
    φ L₂ (WeierstrassCurve.Affine.Point.map (R := K) (S := K) σ P) =
      WeierstrassCurve.Affine.Point.map (R := K) (S := K) σ (φ L₁ P)) ∧
  ((∀ (L : Type) [Field L] [Algebra K L] (P : (W.toAffine.baseChange L).Point),
      φ L P = 0) ∨
    ∃ p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) K,
      (∃ (L : Type) (_ : Field L) (_ : Algebra K L) (x y : L),
        (W.toAffine.baseChange L).Nonsingular x y ∧
        MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap K L) q₁) ≠ 0 ∧
        MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap K L) q₂) ≠ 0) ∧
      ∀ (L : Type) [Field L] [Algebra K L] (x y : L)
        (h : (W.toAffine.baseChange L).Nonsingular x y),
        MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap K L) q₁) ≠ 0 →
        MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap K L) q₂) ≠ 0 →
        ∃ h' : (W.toAffine.baseChange L).Nonsingular
            (MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap K L) p₁) /
              MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap K L) q₁))
            (MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap K L) p₂) /
              MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap K L) q₂)),
          φ L (WeierstrassCurve.Affine.Point.some x y h) =
            WeierstrassCurve.Affine.Point.some _ _ h')

/-- The endomorphism set `End_K(E)` of an elliptic curve given by `W : WeierstrassCurve K`. -/
def EllipticEnd {K : Type} [Field K] (W : WeierstrassCurve K) : Type 1 :=
  { φ : ∀ (L : Type) [Field L] [Algebra K L],
      (W.toAffine.baseChange L).Point →+ (W.toAffine.baseChange L).Point //
    IsEllipticEnd W φ }

/-- Predicate that `f ∈ K[[z]]` is the formal group endomorphism induced by `φ ∈ End_K(E)` on the
formal parameter `z = -x / y` at the unit section `e`. -/
def IsInducedFormalSeries {K : Type} [Field K] (W : WeierstrassCurve K)
    (φ : EllipticEnd W) (f : PowerSeries K) : Prop :=
  IsFormalGroupEnd (formalGroupLaw W) f ∧
    (((∀ (L : Type) [Field L] [Algebra K L] (P : (W.toAffine.baseChange L).Point),
        φ.1 L P = 0) ∧ f = 0) ∨
      let ι := algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
      let z := ι PowerSeries.X
      let w := ι (weierstrassW W)
      ∃ (h : (W.toAffine.baseChange (FractionRing (PowerSeries K))).Nonsingular
            (z / w) (-1 / w))
        (x' y' : FractionRing (PowerSeries K))
        (h' : (W.toAffine.baseChange (FractionRing (PowerSeries K))).Nonsingular x' y'),
        φ.1 (FractionRing (PowerSeries K)) (WeierstrassCurve.Affine.Point.some _ _ h) =
          WeierstrassCurve.Affine.Point.some x' y' h' ∧
        y' ≠ 0 ∧ ι f = -x' / y')

/-- Condition that every `φ ∈ End_K(E)` induces an `R`-endomorphism of `F` over
`R = ℤ[a₁, a₂, a₃, a₄, a₆]`, so that the natural map `End_K(E) → End_{formal gps / R}(F)` is
defined on all of `End_K(E)`. -/
def HasCoeffFormalEndMap {K : Type} [Field K] (W : WeierstrassCurve K) : Prop :=
  ∀ φ : EllipticEnd W,
    ∃ g : FormalGroupEnd (formalGroupLaw (coeffModel W)),
      IsInducedFormalSeries W φ (PowerSeries.map (coeffSubring W).subtype g.1)

/-- Question 1: for every elliptic curve `E` over a number field `K` and fixed Weierstrass model
`ℰ^w` over `R := ℤ[a₁, ..., a₆]` (for which `End_K(E)` restricts to `F`), the natural map
`End_K(E) → End_{formal gps / R}(F)` is a bijection. -/
def Question1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    W.IsElliptic →
    ∀ h : HasCoeffFormalEndMap W,
      Function.Bijective (fun φ : EllipticEnd W => Classical.choose (h φ))

/-- The localization `𝒪_𝔭 ⊆ K` of the ring of integers `𝒪` of `K` at a prime ideal `𝔭`. -/
noncomputable def primeLocSubring {K : Type} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime] : Subring K :=
  (Localization.subalgebra.ofField K P.primeCompl
    (le_nonZeroDivisors_of_noZeroDivisors fun h0 => h0 P.zero_mem)).toSubring

/-- A `𝔭`-integral Weierstrass model `W'` of `W` obtained via an admissible variable change `C`. -/
def IsLocalIntegralModel {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    (C : WeierstrassCurve.VariableChange K)
    (W' : WeierstrassCurve (primeLocSubring P)) : Prop :=
  W'.map (primeLocSubring P).subtype = C • W

/-- A `𝔭`-minimal Weierstrass model of `W` over the discrete valuation ring `𝒪_𝔭`, whose smooth
locus represents the identity component `ℰ^0 ×_{Spec 𝒪} Spec 𝒪_𝔭` of the Néron model `ℰ`. -/
def IsLocalMinimalModel {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    (C : WeierstrassCurve.VariableChange K)
    (W' : WeierstrassCurve (primeLocSubring P)) : Prop :=
  IsLocalIntegralModel W P C W' ∧
    ∀ (C₂ : WeierstrassCurve.VariableChange K)
      (W₂ : WeierstrassCurve (primeLocSubring P)),
      IsLocalIntegralModel W P C₂ W₂ → W'.Δ ∣ W₂.Δ

/-- The formal coordinate change `z' = u (z - r w(z)) / (1 + s z + (t - s r) w(z)) ∈ K[[z]]`
induced by an admissible Weierstrass variable change `C = (u, r, s, t)` on `W`. -/
noncomputable def varChangeSeries {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : WeierstrassCurve.VariableChange K) : PowerSeries K :=
  let z : PowerSeries K := PowerSeries.X
  let w := weierstrassW W
  PowerSeries.C (C.u : K) * (z - PowerSeries.C C.r * w) *
    geomInvOneSub (-(PowerSeries.C C.s * z + PowerSeries.C (C.t - C.s * C.r) * w))

/-- Predicate identifying the `𝒪`-endomorphisms of the formal group `F_𝒪 = Spf(𝒪_{ℰ, e}^∧)` of
the Néron model `ℰ` of `W` over `𝒪`: formal group endomorphisms over `K` that are integral in the
canonical formal parameter of every `𝔭`-minimal Weierstrass model over `𝒪_𝔭`. -/
def IsNeronFormalGroupEnd {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (f : PowerSeries K) : Prop :=
  IsFormalGroupEnd (formalGroupLaw W) f ∧
    ∀ (P : Ideal (NumberField.RingOfIntegers K)) [P.IsMaximal]
      (C : WeierstrassCurve.VariableChange K)
      (W' : WeierstrassCurve (primeLocSubring P)),
      IsLocalMinimalModel W P C W' →
      ∃ g : FormalGroupEnd (formalGroupLaw W'),
        (PowerSeries.subst f (varChangeSeries W C) : PowerSeries K) =
          PowerSeries.subst (varChangeSeries W C)
            (PowerSeries.map (primeLocSubring P).subtype g.1)

/-- The set `End_{formal gps / 𝒪}(F_𝒪)` of `𝒪`-endomorphisms of the formal group of the Néron
model `ℰ` of `W` over the ring of integers `𝒪` of `K`. -/
def NeronFormalGroupEnd {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) : Type :=
  { f : PowerSeries K // IsNeronFormalGroupEnd W f }

/-- Realization of the natural map `End_K(E) → End_{formal gps / 𝒪}(F_𝒪)` via the Néron mapping
property. -/
def HasNeronFormalEndMap {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) : Prop :=
  ∀ φ : EllipticEnd W,
    ∃ g : NeronFormalGroupEnd W, IsInducedFormalSeries W φ g.1

/-- Question 2: for every elliptic curve `E` over a number field `K` with Néron model `ℰ` over the
ring of integers `𝒪` of `K`, the natural map `End_K(E) → End_{formal gps / 𝒪}(F_𝒪)` is a
bijection. -/
def Question2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    W.IsElliptic →
    ∀ h : HasNeronFormalEndMap W,
      Function.Bijective (fun φ : EllipticEnd W => Classical.choose (h φ))

theorem main : Question1 ∧ Question2 := by
  sorry

end OMA.S_mo_344163
