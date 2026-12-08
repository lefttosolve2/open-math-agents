import Mathlib

/-!
# Regular subscheme of a projective limit of schemes

Source: https://mathoverflow.net/questions/124209
Credit: @SirMacke

Question (MathOverflow 124209, 2013). "Let `S ≅ lim S_i`, where `S` and all `S_i` are separated
regular excellent of finite Krull dimension. Let `Z` be a closed regular subscheme of `S`. As
Theorem 8.8.2 of EGA4 shows, `Z` comes from a closed subscheme `Z_i` of one of `S_i`. My question
is: can we also assume that `Z_i` is regular? Are there any extra restrictions needed so that the
fact will be true? I am actually only interested in equicharacteristic schemes, and the connecting
morphisms are affine and dominant."

`main` states the affirmative answer in the setting the author says they are interested in
(equicharacteristic schemes, affine and dominant connecting morphisms): there is an index `i` and
a regular closed subscheme `Z_i ⊆ S_i` with `Z = Z_i ×_{S_i} S`. The open-ended follow-up
("are there any extra restrictions needed") is not formalized.

Conventions (Stacks Project definitions, since Mathlib lacks excellence and catenarity):
* The projective system is a functor `D : Iᵒᵖ ⥤ Scheme` over a nonempty directed preorder `I`,
  `S_i = D (op i)`, the connecting morphisms `S_j ⟶ S_i` (`i ≤ j`) are affine and dominant, and
  `S` is the vertex of a limit cone `c` of `D`.
* The author invokes EGA IV 8.8.2 to get *some* closed `Z_i` inducing `Z`; that theorem assumes
  the `S_i` quasi-compact and quasi-separated. Separated schemes are quasi-separated, and the
  quasi-compactness implicit in that appeal is made explicit as the hypothesis
  `CompactSpace (S_i)` for every `i`.
* Catenary ring (Stacks 00NI): for primes `p ⊆ q`, all maximal (saturated) chains of primes from
  `p` to `q` have the same length; here: any two `LTSeries` of primes with the same endpoints
  whose consecutive terms are covering relations have the same length.
* Universally catenary (Stacks 00NL): Noetherian, and every finite type algebra is catenary.
* G-ring (Stacks 07GH): Noetherian, and for every prime `p` the map `R_p → (R_p)^` to the
  `m_p`-adic completion has geometrically regular fibres; the fibre over a prime `q` of `R_p` is
  geometrically regular over `κ(q)` iff its base change to every finite extension `L/κ(q)` is a
  regular ring (Stacks 038U). The base change of the fibre `(R_p)^ ⊗ κ(q)` to `L` is written as
  `L ⊗_{R_p} (R_p)^`, with `L` an `R_p`-algebra through `κ(q)`. (Flatness of `R_p → (R_p)^` is automatic for Noetherian rings.)
* J-2 (Stacks 07P7): every finite type algebra has open regular locus in its spectrum.
* Excellent ring (Stacks 07QT): Noetherian, universally catenary, G-ring, J-2.
  Excellent scheme (Stacks 07QU): locally Noetherian and every affine open has excellent ring of
  sections.
* Regular scheme (Stacks 02IS): locally Noetherian with all local rings regular
  (`IsRegularLocalRing` from Mathlib).
* Finite Krull dimension: `topologicalKrullDim` of the underlying space is not `⊤`.
* Equicharacteristic scheme: a scheme over some field (equivalently over a prime field).
* Closed subscheme: a closed immersion `Z ⟶ S`. "`Z` comes from `Z_i`": `Z` is the pullback of the
  closed immersion `Z_i ⟶ S_i` along the projection `S ⟶ S_i`.
-/

namespace OMA.S_mo_124209

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

/-- Catenary ring: any two saturated chains of primes with the same endpoints have equal
length. -/
def IsCatenaryRing (R : Type u) [CommRing R] : Prop :=
  ∀ s t : LTSeries (PrimeSpectrum R), s.head = t.head → s.last = t.last →
    (∀ i : Fin s.length, s (Fin.castSucc i) ⋖ s (Fin.succ i)) →
    (∀ i : Fin t.length, t (Fin.castSucc i) ⋖ t (Fin.succ i)) →
    s.length = t.length

/-- Universally catenary ring: Noetherian and every finite type algebra is catenary. -/
def IsUniversallyCatenary (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.FiniteType R B], IsCatenaryRing B

/-- G-ring: Noetherian, and for every prime `p`, the fibres of `R_p → (R_p)^` are geometrically
regular. -/
def IsGRing (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (p : Ideal R) [p.IsPrime], ∀ (q : Ideal (Localization.AtPrime p)) [q.IsPrime],
      ∀ (L : Type u) [Field L] [Algebra q.ResidueField L] [Algebra (Localization.AtPrime p) L]
        [IsScalarTower (Localization.AtPrime p) q.ResidueField L]
        [FiniteDimensional q.ResidueField L],
        IsRegularRing (L ⊗[Localization.AtPrime p]
          AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p))
            (Localization.AtPrime p))

/-- J-2 ring: every finite type algebra has open regular locus. -/
def IsJ2Ring (R : Type u) [CommRing R] : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.FiniteType R B],
    IsOpen {P : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime P.asIdeal)}

/-- Excellent ring. -/
def IsExcellentRing (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ IsUniversallyCatenary R ∧ IsGRing R ∧ IsJ2Ring R

/-- Excellent scheme. -/
def IsExcellentScheme (X : Scheme.{u}) : Prop :=
  IsLocallyNoetherian X ∧ ∀ U : X.affineOpens, IsExcellentRing Γ(X, U)

/-- Regular scheme. -/
def IsRegularScheme (X : Scheme.{u}) : Prop :=
  IsLocallyNoetherian X ∧ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- Equicharacteristic scheme: a scheme over some field. -/
def IsEquicharacteristic (X : Scheme.{u}) : Prop :=
  ∃ (k : Type u) (_ : Field k), Nonempty (X ⟶ Spec (CommRingCat.of k))

/-- The hypotheses imposed on `S` and on every `S_i`. -/
def IsGood (X : Scheme.{u}) : Prop :=
  X.IsSeparated ∧ IsRegularScheme X ∧ IsExcellentScheme X ∧
    topologicalKrullDim X ≠ ⊤ ∧ IsEquicharacteristic X

theorem main :
    ∀ (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone D) (_ : IsLimit c),
      (∀ (i j : I) (h : i ≤ j), IsAffineHom (D.map (homOfLE h).op) ∧
        IsDominant (D.map (homOfLE h).op)) →
      (∀ i : I, IsGood (D.obj (op i))) → (∀ i : I, CompactSpace (D.obj (op i))) → IsGood c.pt →
      ∀ (Z : Scheme.{u}) (z : Z ⟶ c.pt), IsClosedImmersion z → IsRegularScheme Z →
        ∃ (i : I) (Zi : Scheme.{u}) (ι : Zi ⟶ D.obj (op i)) (p : Z ⟶ Zi),
          IsClosedImmersion ι ∧ IsRegularScheme Zi ∧ IsPullback p z ι (c.π.app (op i)) := by
  sorry

end OMA.S_mo_124209
