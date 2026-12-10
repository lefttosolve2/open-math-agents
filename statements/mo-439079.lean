import Mathlib

/-!
# Conditions for a p-divisible group to be represented by a formal Lie group

Source: https://mathoverflow.net/questions/439079

Let `S` be a scheme on which a prime `p` is locally nilpotent and let `G` be a `p`-divisible
group over `S`. The problem asks whether connectedness of `G` (in the sense of Tate,
*p-Divisible groups*, Section 2.2 and Proposition 1, where each finite truncation `G_ν` is a
connected scheme) is equivalent to the structure morphism `G[p] := ker(p : G → G) → S` being
radicial (universally injective, as in Messing, *The Crystals Associated to Barsotti-Tate Groups*,
Proposition II.4.4).

Conventions:
* `S` is assumed connected (`[ConnectedSpace S]`) so that universal injectivity of `G[p] → S`
  does not differ from connectedness of `G_ν` merely through disconnectedness of the base `S`.
* A `p`-divisible group of height `h` over `S` is formalized following Tate (Section 2.1): an
  inductive system `(G_ν, i_ν)_{ν : ℕ}` of finite locally free commutative `S`-group schemes with
  `G_ν` of rank `p ^ (ν * h)` and closed immersions `i_ν : G_ν → G_{ν + 1}` of `S`-group schemes
  inducing exact sequences `0 → G_ν(T) → G_{ν + 1}(T) → G_{ν + 1}(T)` (where the second map is
  multiplication by `p ^ ν`) functorially in every `S`-scheme `T`. In particular `G_1` represents
  the `p`-torsion kernel `G[p] = ker(p : G → G)`.
* Radiciality is formalized using Mathlib's `AlgebraicGeometry.UniversallyInjective`.
-/

namespace OMA.S_mo_439079

open CategoryTheory AlgebraicGeometry

universe u

/-- A prime number `p` is locally nilpotent on a scheme `S` if `p` is prime and every point of
`S` admits an open neighborhood `U` on which `p ^ n = 0` in `Γ(S, U)` for some `n : ℕ`. -/
def IsPrimeLocallyNilpotent (p : ℕ) (S : Scheme.{u}) : Prop :=
  p.Prime ∧ ∀ s : S, ∃ (U : S.Opens) (n : ℕ), s ∈ U ∧ ((p : ℕ) : ↑Γ(S, U)) ^ n = 0

/-- A morphism of schemes `f : X ⟶ S` is finite locally free of constant rank `r` if `S` is
covered by affine opens `U` whose preimages `f ⁻¹ᵁ U` are affine and whose section rings
`Γ(X, f ⁻¹ᵁ U)` are free `Γ(S, U)`-modules of rank `r`. -/
def IsFiniteLocallyFreeOfRank (r : ℕ) {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen (f ⁻¹ᵁ U) ∧
    letI : Algebra ↑Γ(S, U) ↑Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    Nonempty (Module.Basis (Fin r) ↑Γ(S, U) ↑Γ(X, f ⁻¹ᵁ U))

/-- The `T`-valued points over `S` of a scheme `str : X ⟶ S` along `g : T ⟶ S`. -/
def SchemePoints {X S T : Scheme.{u}} (str : X ⟶ S) (g : T ⟶ S) : Type u :=
  { f : T ⟶ X // f ≫ str = g }

/-- Functorial pullback of `S`-points along a morphism `h : T' ⟶ T`. -/
def SchemePoints.precomp {X S T' T : Scheme.{u}} {str : X ⟶ S} {g : T ⟶ S}
    (h : T' ⟶ T) (x : SchemePoints str g) : SchemePoints str (h ≫ g) :=
  ⟨h ≫ x.1, (Category.assoc h x.1 str).trans (congrArg (h ≫ ·) x.2)⟩

/-- Functorial pushforward of `S`-points along an `S`-morphism `hom : X ⟶ Y`. -/
def SchemePoints.postcomp {X Y S T : Scheme.{u}} {strX : X ⟶ S} {strY : Y ⟶ S}
    (hom : X ⟶ Y) (w : hom ≫ strY = strX) {g : T ⟶ S}
    (x : SchemePoints strX g) : SchemePoints strY g :=
  ⟨x.1 ≫ hom, (Category.assoc x.1 hom strY).trans ((congrArg (x.1 ≫ ·) w).trans x.2)⟩

/-- A commutative group scheme over `S`, specified via its functor of points: a scheme over `S`
equipped with an `AddCommGroup` structure on `Hom_S(T, G)` functorial in `T`. -/
structure CommGroupScheme (S : Scheme.{u}) where
  carrier : Scheme.{u}
  str : carrier ⟶ S
  grp : ∀ {T : Scheme.{u}} (g : T ⟶ S), AddCommGroup (SchemePoints str g)
  precomp_add : ∀ {T' T : Scheme.{u}} (h : T' ⟶ T) (g : T ⟶ S)
    (x y : SchemePoints str g),
    letI := grp g
    letI := grp (h ≫ g)
    SchemePoints.precomp h (x + y) = SchemePoints.precomp h x + SchemePoints.precomp h y

/-- A homomorphism of commutative `S`-group schemes. -/
structure CommGroupScheme.Hom {S : Scheme.{u}} (G H : CommGroupScheme.{u} S) where
  hom : G.carrier ⟶ H.carrier
  w : hom ≫ H.str = G.str
  postcomp_add : ∀ {T : Scheme.{u}} (g : T ⟶ S) (x y : SchemePoints G.str g),
    letI := G.grp g
    letI := H.grp g
    SchemePoints.postcomp hom w (x + y) =
      SchemePoints.postcomp hom w x + SchemePoints.postcomp hom w y

/-- A `p`-divisible (Barsotti-Tate) group of height `h` over `S` (Tate, Section 2.1): a system of
finite locally free commutative `S`-group schemes `G_ν` of order `p ^ (ν * h)` and closed
immersion homomorphisms `i_ν : G_ν → G_{ν + 1}` identifying `G_ν` with `ker(p ^ ν)` on
`G_{ν + 1}`. -/
structure PDivisibleGroup (p h : ℕ) (S : Scheme.{u}) where
  level : ℕ → CommGroupScheme.{u} S
  finiteLocallyFree : ∀ ν : ℕ, IsFiniteLocallyFreeOfRank (p ^ (ν * h)) (level ν).str
  incl : ∀ ν : ℕ, CommGroupScheme.Hom (level ν) (level (ν + 1))
  isClosedImmersion_incl : ∀ ν : ℕ, IsClosedImmersion (incl ν).hom
  exact_kernel : ∀ (ν : ℕ) {T : Scheme.{u}} (g : T ⟶ S)
    (y : SchemePoints (level (ν + 1)).str g),
    letI := (level (ν + 1)).grp g
    (p ^ ν) • y = 0 ↔
      ∃ x : SchemePoints (level ν).str g,
        SchemePoints.postcomp (incl ν).hom (incl ν).w x = y

/-- The `p`-torsion finite commutative `S`-group scheme `G[p] = ker(p : G → G)`. -/
def PDivisibleGroup.pTorsion {p h : ℕ} {S : Scheme.{u}}
    (G : PDivisibleGroup.{u} p h S) : CommGroupScheme.{u} S :=
  G.level 1

/-- A `p`-divisible group `G = (G_ν)` over `S` is connected if every truncation `G_ν` is a
connected scheme (Tate, Section 2.2). -/
def PDivisibleGroup.IsConnected {p h : ℕ} {S : Scheme.{u}}
    (G : PDivisibleGroup.{u} p h S) : Prop :=
  ∀ ν : ℕ, ConnectedSpace (G.level ν).carrier

/-- For every connected scheme `S` on which a prime `p` is locally nilpotent and every
`p`-divisible group `G` over `S`, is connectedness of `G` equivalent to universal injectivity
(radiciality) of `G[p] → S`? -/
theorem main :
    ∀ (p h : ℕ) (S : Scheme.{u}) [ConnectedSpace S],
      IsPrimeLocallyNilpotent p S →
      ∀ (G : PDivisibleGroup.{u} p h S),
        G.IsConnected ↔ UniversallyInjective G.pTorsion.str := by
  sorry

end OMA.S_mo_439079
