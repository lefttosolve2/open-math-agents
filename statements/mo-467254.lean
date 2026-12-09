import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# About pushforward of a sheaf of divisor

Source: https://mathoverflow.net/questions/467254

Note: Following Kollar, *Singularities of the Minimal Model Program* (Lemma 7.30) and the
source's parenthetical characterization that `f_* O_{X'}(-L)` is a reflexive sheaf on `X`,
`L` is a Cartier divisor on `X'`, `E` is an effective `f`-exceptional `ℚ`-divisor on `X'`
with `L ~_{ℚ, f} E`, and the condition is `f_* O_{X'}(-L) = O_X(-f_* L)` as subsheaves of
the function field.
-/

namespace OMA.S_mo_467254

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

/-- A normal algebraic variety over a field `k`: an integral, separated, finite-type scheme
over `Spec k` whose local rings at all points are integrally closed. -/
def IsNormalVarietyOver {k : Type u} [Field k] {X : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsIntegral X ∧ IsSeparated πX ∧ LocallyOfFiniteType πX ∧ QuasiCompact πX ∧
    ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- A morphism `f : X' ⟶ X` is birational if it restricts to an isomorphism between dense open
subschemes of `X'` and `X`. -/
def IsBirationalMorphism {X' X : Scheme.{u}} (f : X' ⟶ X) : Prop :=
  ∃ (U' : X'.Opens) (U : X.Opens),
    Dense (U' : Set X') ∧ Dense (U : Set X) ∧
      ∃ g : U'.toScheme ⟶ U.toScheme, IsIso g ∧ g ≫ U.ι = U'.ι ≫ f

/-- The exceptional locus `Exc(f)` of a morphism `f : X' ⟶ X`: the complement of the largest
open subset of `X'` on which `f` is an open immersion. -/
def excLocus {X' X : Scheme.{u}} (f : X' ⟶ X) : Set X' :=
  {x : X' | ¬ ∃ V : X'.Opens, x ∈ V ∧ IsOpenImmersion (V.ι ≫ f)}

/-- A subset `S ⊆ X'` of a smooth `k`-scheme `X'` is a simple (strict) normal crossings divisor
(Stacks 0BI9) if `S` is the union of finitely many pairwise distinct irreducible closed
effective Cartier divisors `D₀, …, D_{n-1}` such that every nonempty scheme-theoretic
intersection `⋂_{i ∈ J} D_i` is smooth over `Spec k` and locally cut out by a regular sequence
of length `|J|`. -/
def IsSNCDivisor {k : Type u} [Field k] {X' : Scheme.{u}}
    (πX' : X' ⟶ Spec (CommRingCat.of k)) (S : Set X') : Prop :=
  ∃ (n : ℕ) (D : Fin n → X'.IdealSheafData),
    Function.Injective (fun i => (D i).support) ∧
    (⋃ i : Fin n, ((D i).support : Set X')) = S ∧
    (∀ i : Fin n, IsIntegral (D i).subscheme) ∧
    (∀ (x : X') (i : Fin n), ∃ U : X'.affineOpens, x ∈ U.1 ∧
      ∃ t : Γ(X', U.1), t ∈ nonZeroDivisors Γ(X', U.1) ∧
        (D i).ideal U = Ideal.span {t}) ∧
    (∀ J : Finset (Fin n), J.Nonempty →
      Smooth ((J.sup D).subschemeι ≫ πX') ∧
      ∀ l : List (Fin n), l.Nodup → (∀ i, i ∈ l ↔ i ∈ J) →
        ∀ x : X', (∀ i ∈ J, x ∈ (D i).support) →
          ∃ U : X'.affineOpens, x ∈ U.1 ∧
            ∃ t : Fin n → Γ(X', U.1),
              (∀ i ∈ J, (D i).ideal U = Ideal.span {t i}) ∧
              RingTheory.Sequence.IsRegular Γ(X', U.1) (l.map t))

/-- A log resolution `f : X' ⟶ X` of a `k`-variety `X`: a proper birational `k`-morphism from a
smooth `k`-variety `X'` whose exceptional locus is a simple normal crossings divisor. -/
def IsLogResolution {k : Type u} [Field k] {X' X : Scheme.{u}}
    (πX' : X' ⟶ Spec (CommRingCat.of k)) (πX : X ⟶ Spec (CommRingCat.of k))
    (f : X' ⟶ X) : Prop :=
  IsIntegral X' ∧ IsSeparated πX' ∧ LocallyOfFiniteType πX' ∧ QuasiCompact πX' ∧
    f ≫ πX = πX' ∧ IsProper f ∧ IsBirationalMorphism f ∧ Smooth πX' ∧
    IsSNCDivisor πX' (excLocus f)

/-- A prime Weil divisor on `X`, identified with its codimension-`1` generic point. -/
abbrev PrimeDivisor (X : Scheme.{u}) : Type u :=
  {z : X // Order.coheight z = 1}

/-- A Weil divisor on `X`: a finite `ℤ`-linear combination of prime Weil divisors. -/
abbrev WeilDivisor (X : Scheme.{u}) : Type u :=
  PrimeDivisor X →₀ ℤ

/-- A `ℚ`-Weil divisor on `X`: a finite `ℚ`-linear combination of prime Weil divisors. -/
abbrev QWeilDivisor (X : Scheme.{u}) : Type u :=
  PrimeDivisor X →₀ ℚ

/-- A `ℚ`-Weil divisor `E` is effective if all its coefficients are nonnegative. -/
def IsEffectiveQDiv {X : Scheme.{u}} (E : QWeilDivisor X) : Prop :=
  ∀ d : PrimeDivisor X, 0 ≤ E d

/-- A `ℚ`-Weil divisor `E` on `X'` is `f`-exceptional if every prime divisor in its support
maps to a point of codimension at least `2` in `X`. -/
def IsExceptionalQDiv {X' X : Scheme.{u}} (f : X' ⟶ X) (E : QWeilDivisor X') : Prop :=
  ∀ d ∈ E.support, 2 ≤ Order.coheight (f.base d.1)

/-- The round-down (floor) `⌊E⌋` of a `ℚ`-Weil divisor `E`. -/
noncomputable def floorQDiv {X : Scheme.{u}} (E : QWeilDivisor X) : WeilDivisor X :=
  E.mapRange Int.floor Int.floor_zero

/-- A Cartier divisor on an integral scheme `X`, given by an open cover `(U_i)` and invertible
rational functions `g_i ∈ K(X)ˣ` such that `g_i / g_j ∈ Γ(X, U_i ⊓ U_j)ˣ` on every nonempty
overlap (Hartshorne II.6). -/
structure CartierDivisor (X : Scheme.{u}) [IsIntegral X] where
  I : Type u
  U : I → X.Opens
  covers : ∀ x : X, ∃ i : I, x ∈ U i
  g : I → (X.functionField)ˣ
  compat : ∀ (i j : I) (h : Nonempty ↥(U i ⊓ U j)),
    ∃ u : (Γ(X, U i ⊓ U j))ˣ,
      (g i).val = @Scheme.germToFunctionField X _ (U i ⊓ U j) h u.val * (g j).val

/-- The multiplicity `ord_x(L)` of a Cartier divisor `L` at a point `x : X` (codimension `1`,
with junk value `0` outside codimension `1`). -/
noncomputable def cartierOrd {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (L : CartierDivisor X) (x : X) : ℤ :=
  Scheme.ord (L.g (Classical.choose (L.covers x))).val x

/-- The function-field pullback `f^* : K(X) →+* K(X')` along a morphism `f : X' ⟶ X` of
integral schemes sending the generic point of `X'` to the generic point of `X`. -/
noncomputable def functionFieldPullback {X' X : Scheme.{u}} [IsIntegral X'] [IsIntegral X]
    (f : X' ⟶ X) (hgen : f.base (genericPoint X') = genericPoint X) :
    X.functionField →+* X'.functionField :=
  ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫
    f.stalkMap (genericPoint X')).hom

/-- Relative `ℚ`-linear equivalence `L ~_{ℚ, f} E`: there exist a positive integer `m`, a
Cartier divisor `M` on `X`, and a nonzero rational function `φ ∈ K(X')ˣ` such that
`m L - m E = f^* M + div(φ)` as `ℚ`-Weil divisors on `X'`. -/
def RelQLinearEquiv {X' X : Scheme.{u}} [IsIntegral X'] [IsIntegral X]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian X]
    (f : X' ⟶ X) (hgen : f.base (genericPoint X') = genericPoint X)
    (L : CartierDivisor X') (E : QWeilDivisor X') : Prop :=
  ∃ (m : ℕ), 0 < m ∧
    ∃ (M : CartierDivisor X) (φ : (X'.functionField)ˣ),
      ∀ d : PrimeDivisor X',
        (m : ℚ) * (cartierOrd L d.1 : ℚ) - (m : ℚ) * E d =
          (Scheme.ord (functionFieldPullback f hgen
            (M.g (Classical.choose (M.covers (f.base d.1)))).val) d.1 : ℚ) +
          (Scheme.ord φ.val d.1 : ℚ)

/-- The cycle pushforward coefficient `(f_* L)(p)` of a Cartier divisor `L` on `X'` at a prime
Weil divisor `p` of `X` along a birational morphism `f : X' ⟶ X`. -/
noncomputable def pushforwardOrd {X' X : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X']
    (f : X' ⟶ X) (L : CartierDivisor X') (p : PrimeDivisor X) : ℤ :=
  ∑ᶠ d : {d : PrimeDivisor X' // f.base d.1 = p.1},
    (f.residueDegree d.1.1 : ℤ) * cartierOrd L d.1.1

/-- Sections of `𝒪_{X'}(-L)` over `V ⊆ X'` inside the function field `K(X')`: on each
trivializing open `U_i` of `L`, the local multiples `g_i · Γ(X', V ⊓ U_i)`. -/
def cartierNegSections {X' : Scheme.{u}} [IsIntegral X']
    (L : CartierDivisor X') (V : X'.Opens) : Set X'.functionField :=
  {ψ : X'.functionField |
    ψ = 0 ∨ (Nonempty ↥V ∧ ∀ (i : L.I) (h : Nonempty ↥(V ⊓ L.U i)),
      ∃ s : Γ(X', V ⊓ L.U i),
        ψ = (L.g i).val * @Scheme.germToFunctionField X' _ (V ⊓ L.U i) h s)}

/-- Sections of the reflexive divisorial sheaf `𝒪_X(-f_* L)` over `U ⊆ X` inside `K(X)`: zero
together with all nonzero `φ ∈ K(X)` satisfying `ord_p(φ) - (f_* L)(p) ≥ 0` for every prime
Weil divisor `p` of `X` meeting `U`. -/
def negPushforwardSections {X' X : Scheme.{u}} [IsIntegral X'] [IsIntegral X]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian X]
    (f : X' ⟶ X) (L : CartierDivisor X') (U : X.Opens) : Set X.functionField :=
  {φ : X.functionField |
    φ = 0 ∨ (Nonempty ↥U ∧ φ ≠ 0 ∧
      ∀ p : PrimeDivisor X, p.1 ∈ U → 0 ≤ Scheme.ord φ p.1 - pushforwardOrd f L p)}

/-- For every normal variety `X` over an algebraically closed field `k`, every log resolution
`f : X' ⟶ X`, every Cartier divisor `L` on `X'`, and every effective `f`-exceptional `ℚ`-divisor
`E` on `X'` with `L ~_{ℚ, f} E`, does `f_* 𝒪_{X'}(-L) = 𝒪_X(-f_* L)` imply `⌊E⌋ = 0`? -/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (X X' : Scheme.{u}) [IsIntegral X] [IsIntegral X']
      [IsLocallyNoetherian X] [IsLocallyNoetherian X']
      (πX : X ⟶ Spec (CommRingCat.of k))
      (πX' : X' ⟶ Spec (CommRingCat.of k))
      (f : X' ⟶ X),
      IsNormalVarietyOver πX →
      IsLogResolution πX' πX f →
      ∀ (hgen : f.base (genericPoint X') = genericPoint X)
        (L : CartierDivisor X') (E : QWeilDivisor X'),
        IsEffectiveQDiv E →
        IsExceptionalQDiv f E →
        RelQLinearEquiv f hgen L E →
        (∀ U : X.Opens,
          cartierNegSections L (f ⁻¹ᵁ U) =
            functionFieldPullback f hgen '' negPushforwardSections f L U) →
        floorQDiv E = 0 := by
  sorry

end OMA.S_mo_467254
