import Mathlib

/-!
# Section of abelian variety over local field

Source: https://mathoverflow.net/questions/495466

Let `K` be a non-archimedean local field (for example `ℚ_[p]`), `A / K` an abelian variety of
dimension `g`, `L` a line bundle (invertible `𝒪_A`-module) on `A`, and `F ∈ Γ(A, L)` a global
section of `L`. Does `F` admit a convergent power series expansion near the identity point in the
non-archimedean (`p`-adic) topology?

We formalize non-archimedean local fields via `[NontriviallyNormedField K] [IsUltrametricDist K]
[LocallyCompactSpace K]`, abelian varieties of dimension `g` as proper geometrically integral
group schemes `A : Over (Spec (CommRingCat.of K))` with `topologicalKrullDim A.left = g`, line
bundles as locally free rank-`1` `𝒪_A`-modules (`L|_U ≅ 𝒪_U`), and the non-archimedean topology
on `A(K)` via preimages of opens in `K` under evaluation of local regular functions. Near the
identity point `e ∈ A(K)`, under any Zariski-open trivialization of `L` around `e`, we ask for a
non-archimedean open neighborhood `Ω` of `e`, algebraic local coordinates mapping `Ω`
homeomorphically onto an open polydisc of positive radius `r` in `K^g` sending `e ↦ 0`, and a
multivariate power series `Φ : MvPowerSeries (Fin g) K` converging to the trivialized section `F`
at every point of `Ω`.
-/

namespace OMA.S_mo_495466

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

universe u

/-- A `K`-rational point of a `K`-scheme `f : A ⟶ Spec K` is a section of `f`. -/
abbrev KPoint {K : Type u} [Field K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K)) : Type u :=
  {x : Spec (CommRingCat.of K) ⟶ A // x ≫ f = 𝟙 (Spec (CommRingCat.of K))}

/-- The underlying scheme-theoretic point of `A` attached to a `K`-rational point `x ∈ A(K)`. -/
noncomputable def KPoint.toPoint {K : Type u} [Field K] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of K)} (x : KPoint f) : A :=
  x.1.base (⊥ : PrimeSpectrum K)

/-- The identity `K`-rational point of a group scheme `A` over `Spec K`. -/
noncomputable def identityPoint {K : Type u} [Field K]
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] : KPoint A.hom :=
  ⟨(MonObj.one (X := A)).left, Over.w (MonObj.one (X := A))⟩

/-- Evaluation (pullback) of regular functions `s ∈ Γ(A, U)` at a `K`-rational point `x ∈ U(K)`. -/
noncomputable def evalSection {K : Type u} [Field K] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of K)} (U : A.Opens) (x : KPoint f)
    (hx : x.toPoint ∈ U) : Γ(A, U) →+* K :=
  (x.1.appLE U ⊤ (fun p _ => Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hx) ≫
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom

/-- The canonical non-archimedean (`p`-adic) topology on the `K`-rational points `A(K)`, generated
by preimages of open sets in `K` under evaluation of local regular functions on Zariski opens. -/
abbrev analyticTopology {K : Type u} [NontriviallyNormedField K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K)) : TopologicalSpace (KPoint f) :=
  TopologicalSpace.generateFrom
    {W : Set (KPoint f) | ∃ (U : A.Opens) (s : Γ(A, U)) (O : Set K),
      IsOpen O ∧ W = {x : KPoint f | ∃ hx : x.toPoint ∈ U, evalSection U x hx s ∈ O}}

/-- A sheaf of `O_A`-modules `L` is a line bundle (invertible sheaf) if every point of `A` admits a
Zariski-open neighborhood `U` on which `L|_U` is isomorphic to `O_A|_U`. -/
def IsLineBundle {A : Scheme.{u}} (L : A.Modules) : Prop :=
  ∀ x : A, ∃ U : A.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ SheafOfModules.unit (U : Scheme).ringCatSheaf)

/-- Under a local trivialization `triv : L|_U ≅ O_U`, a global section `F ∈ Γ(L, ⊤)` gives a
regular function `trivializeSection L U triv F ∈ Γ(A, U)`. -/
noncomputable def trivializeSection {A : Scheme.{u}} (L : A.Modules) (U : A.Opens)
    (triv : L.restrict U.ι ≅ SheafOfModules.unit (U : Scheme).ringCatSheaf)
    (F : Γ(L, ⊤)) : Γ(A, U) :=
  U.topIso.hom
    ((triv.hom.app ⊤)
      ((L.restrictAppIso U.ι ⊤).inv
        (L.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op F)))

/-- The open polydisc `{z ∈ K^g : ∀ i, ‖z i‖ < r}` of radius `r` centered at `0`. -/
def openPolydisc (K : Type u) [NormedField K] (g : ℕ) (r : ℝ) : Set (Fin g → K) :=
  {z : Fin g → K | ∀ i : Fin g, ‖z i‖ < r}

/-- Evaluation of the monomial `z ^ α = ∏ i, z i ^ α i` at `z ∈ K^g`. -/
def evalMonomial {K : Type u} [CommSemiring K] {g : ℕ} (z : Fin g → K) (α : Fin g →₀ ℕ) : K :=
  ∏ i : Fin g, z i ^ α i

/-- A global section `F ∈ Γ(A, L)` admits a convergent power series expansion near the identity
point `e ∈ A(K)` in the non-archimedean topology if `L` admits a Zariski-open trivialization around
`e` and, for every Zariski-open trivialization `(U, triv)` of `L` around `e`, there exist a
Zariski-open `V ≤ U`, a non-archimedean open neighborhood `Ω ⊆ V(K)` of `e`, a radius `r > 0`,
regular local coordinates `coords : Fin g → Γ(A, V)` mapping `Ω` homeomorphically onto
`openPolydisc K g r` with `e ↦ 0`, and a formal power series `Φ : MvPowerSeries (Fin g) K`
converging unconditionally at every `x ∈ Ω` to the value of `F` at `x` under `triv`. -/
def AdmitsConvergentPowerSeriesNearIdentity
    {K : Type u} [NontriviallyNormedField K]
    (g : ℕ) (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
    (L : A.left.Modules) (F : Γ(L, ⊤)) : Prop :=
  letI : TopologicalSpace (KPoint A.hom) := analyticTopology A.hom
  let e : KPoint A.hom := identityPoint A
  (∃ U : A.left.Opens, e.toPoint ∈ U ∧
    Nonempty (L.restrict U.ι ≅ SheafOfModules.unit (U : Scheme).ringCatSheaf)) ∧
  ∀ (U : A.left.Opens) (_ : e.toPoint ∈ U)
    (triv : L.restrict U.ι ≅ SheafOfModules.unit (U : Scheme).ringCatSheaf),
    ∃ (V : A.left.Opens) (hVU : V ≤ U) (Ω : Set (KPoint A.hom)),
      IsOpen Ω ∧
      ∃ (heΩ : e ∈ Ω) (hΩV : ∀ x ∈ Ω, x.toPoint ∈ V)
        (r : ℝ) (_ : 0 < r)
        (coords : Fin g → Γ(A.left, V))
        (hchart : ∀ x : Ω, (fun i => evalSection V x.1 (hΩV x.1 x.2) (coords i)) ∈
          openPolydisc K g r)
        (Φ : MvPowerSeries (Fin g) K),
        IsHomeomorph (fun x : Ω =>
          (⟨fun i => evalSection V x.1 (hΩV x.1 x.2) (coords i), hchart x⟩ :
            openPolydisc K g r)) ∧
        (fun i => evalSection V e (hΩV e heΩ) (coords i)) = 0 ∧
        ∀ (x : KPoint A.hom) (hx : x ∈ Ω),
          HasSum
            (fun α : Fin g →₀ ℕ =>
              MvPowerSeries.coeff α Φ *
                evalMonomial (fun i => evalSection V x (hΩV x hx) (coords i)) α)
            (evalSection U x (hVU (hΩV x hx)) (trivializeSection L U triv F))

/-- Over any non-archimedean local field `K`, for any abelian variety `A / K` of dimension `g`,
any line bundle `L` on `A`, and any global section `F ∈ Γ(A, L)`, `F` admits a convergent power
series expansion near the identity point of `A` in the non-archimedean (`p`-adic) topology. -/
theorem main :
    ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [LocallyCompactSpace K]
      (g : ℕ)
      (A : Over (Spec (CommRingCat.of K)))
      [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A],
      topologicalKrullDim A.left = g →
      ∀ (L : A.left.Modules), IsLineBundle L →
      ∀ (F : Γ(L, ⊤)),
        AdmitsConvergentPowerSeriesNearIdentity g A L F := by
  sorry

end OMA.S_mo_495466
