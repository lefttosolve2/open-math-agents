import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace OMA.S_mo_159418

/-- Complex projective `N`-space, realized as the projectivization of `ℂ^{N+1}`. -/
abbrev ProjSpace (N : ℕ) : Type :=
  Projectivization ℂ (Fin (N + 1) → ℂ)

/-- Representative vector in `ℂ^{N+1}` of an affine point `z ∈ ℂ^N` in the `i`-th
standard affine chart (inserting `1` at coordinate `i`). -/
def chartVec {N : ℕ} (i : Fin (N + 1)) (z : Fin N → ℂ) : Fin (N + 1) → ℂ :=
  i.insertNth (1 : ℂ) z

/-- Inclusion `ℂ^N → ℙ^N(ℂ)` of the `i`-th standard affine chart `{v_i ≠ 0}`. -/
noncomputable def chartToProj {N : ℕ} (i : Fin (N + 1)) (z : Fin N → ℂ) : ProjSpace N :=
  Projectivization.mk ℂ (chartVec i z)
    (fun h => one_ne_zero
      ((Fin.insertNth_apply_same (α := fun _ => ℂ) i (1 : ℂ) z).symm.trans (congr_fun h i)))

/-- Projective zero locus in `ℙ^N(ℂ)` of a set of polynomials in `N + 1` variables. -/
def homogZeroLocus {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Set (ProjSpace N) :=
  {x : ProjSpace N | ∀ f ∈ S, ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = x → MvPolynomial.eval v f = 0}

/-- A subset of `ℙ^N(ℂ)` is Zariski-closed if it is cut out by homogeneous polynomials. -/
def IsProjZariskiClosed {N : ℕ} (Z : Set (ProjSpace N)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin (N + 1)) ℂ),
    (∀ f ∈ S, ∃ k : ℕ, f.IsHomogeneous k) ∧ Z = homogZeroLocus S

/-- A subset `U ⊆ X` is Zariski-open in `X` if `U = X \ Z` for a Zariski-closed `Z`. -/
def IsZariskiOpenIn {N : ℕ} (X U : Set (ProjSpace N)) : Prop :=
  U ⊆ X ∧ ∃ Z : Set (ProjSpace N), IsProjZariskiClosed Z ∧ U = X \ Z

/-- Irreducibility of a subset of `ℙ^N(ℂ)` in the Zariski topology. -/
def IsProjIrreducible {N : ℕ} (X : Set (ProjSpace N)) : Prop :=
  X.Nonempty ∧ ∀ Z₁ Z₂ : Set (ProjSpace N),
    IsProjZariskiClosed Z₁ → IsProjZariskiClosed Z₂ → X ⊆ Z₁ ∪ Z₂ → X ⊆ Z₁ ∨ X ⊆ Z₂

/-- A nonempty irreducible Zariski-closed subset (projective subvariety) of `ℙ^N(ℂ)`. -/
def IsProjSubvariety {N : ℕ} (Z : Set (ProjSpace N)) : Prop :=
  IsProjZariskiClosed Z ∧ IsProjIrreducible Z

/-- Existence of a strict chain `Z_0 ⊂ Z_1 ⊂ ⋯ ⊂ Z_d ⊆ Z` of projective subvarieties. -/
def HasStrictSubvarietyChain {N : ℕ} (d : ℕ) (Z : Set (ProjSpace N)) : Prop :=
  ∃ C : Fin (d + 1) → Set (ProjSpace N),
    (∀ k : Fin (d + 1), IsProjSubvariety (C k) ∧ C k ⊆ Z) ∧
    ∀ k : Fin d, C k.castSucc ⊂ C k.succ

/-- An irreducible complex projective curve (projective subvariety of Krull dimension `1`). -/
def IsProjCurve {N : ℕ} (C : Set (ProjSpace N)) : Prop :=
  IsProjSubvariety C ∧ HasStrictSubvarietyChain 1 C ∧ ¬ HasStrictSubvarietyChain 2 C

/-- A finite union of irreducible complex projective curves in `ℙ^N(ℂ)`. -/
def IsUnionOfCurves {N : ℕ} (S : Set (ProjSpace N)) : Prop :=
  ∃ (k : ℕ) (C : Fin k → Set (ProjSpace N)),
    S = ⋃ a : Fin k, C a ∧ ∀ a : Fin k, IsProjCurve (C a)

/-- Complex Jacobian linear map `ℂ^N →ₗ[ℂ] (ι → ℂ)` of a finite tuple of polynomials at `z`. -/
noncomputable def polyJacobian {N : ℕ} {ι : Type*} (f : ι → MvPolynomial (Fin N) ℂ)
    (z : Fin N → ℂ) : (Fin N → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  Matrix.toLin' (fun a j => MvPolynomial.eval z (MvPolynomial.pderiv j (f a)))

/-- `X ⊆ ℙ^N(ℂ)` is a smooth irreducible complex projective variety of dimension `m`. -/
def IsSmoothProjVariety {N : ℕ} (m : ℕ) (X : Set (ProjSpace N)) : Prop :=
  m ≤ N ∧ IsProjSubvariety X ∧
    ∀ x ∈ X, ∃ (i : Fin (N + 1)) (z₀ : Fin N → ℂ) (g : MvPolynomial (Fin N) ℂ)
      (f : Fin (N - m) → MvPolynomial (Fin N) ℂ),
      chartToProj i z₀ = x ∧ MvPolynomial.eval z₀ g ≠ 0 ∧
      (∀ z : Fin N → ℂ, MvPolynomial.eval z g ≠ 0 →
        (chartToProj i z ∈ X ↔ ∀ a : Fin (N - m), MvPolynomial.eval z (f a) = 0)) ∧
      Function.Surjective (polyJacobian f z₀)

/-- Regularity of a morphism `f : U → V` between subsets of complex projective spaces. -/
def IsRegularMorphism {N₁ N₂ : ℕ} (U : Set (ProjSpace N₁)) (V : Set (ProjSpace N₂))
    (f : ProjSpace N₁ → ProjSpace N₂) : Prop :=
  (∀ x ∈ U, f x ∈ V) ∧
  ∀ x₀ ∈ U, ∃ (i : Fin (N₁ + 1)) (j : Fin (N₂ + 1)) (z₀ : Fin N₁ → ℂ)
    (P : Fin N₂ → MvPolynomial (Fin N₁) ℂ) (Q : MvPolynomial (Fin N₁) ℂ),
    chartToProj i z₀ = x₀ ∧ MvPolynomial.eval z₀ Q ≠ 0 ∧
    ∀ z : Fin N₁ → ℂ, chartToProj i z ∈ U → MvPolynomial.eval z Q ≠ 0 →
      f (chartToProj i z) =
        chartToProj j (fun k => MvPolynomial.eval z (P k) / MvPolynomial.eval z Q)

/-- Regular algebraic isomorphism `(f, g)` between `U ⊆ ℙ^{N₁}(ℂ)` and `V ⊆ ℙ^{N₂}(ℂ)`. -/
def IsRegularIsomorphism {N₁ N₂ : ℕ} (U : Set (ProjSpace N₁)) (V : Set (ProjSpace N₂))
    (f : ProjSpace N₁ → ProjSpace N₂) (g : ProjSpace N₂ → ProjSpace N₁) : Prop :=
  IsRegularMorphism U V f ∧ IsRegularMorphism V U g ∧
    (∀ x ∈ U, g (f x) = x) ∧ (∀ y ∈ V, f (g y) = y)

/-- A regular birational morphism `p : Z → X` between projective varieties. -/
def IsBirationalMorphism {N₁ N₂ : ℕ} (Z : Set (ProjSpace N₁)) (X : Set (ProjSpace N₂))
    (p : ProjSpace N₁ → ProjSpace N₂) : Prop :=
  IsRegularMorphism Z X p ∧
  ∃ (U : Set (ProjSpace N₁)) (V : Set (ProjSpace N₂))
    (pInv : ProjSpace N₂ → ProjSpace N₁),
    IsZariskiOpenIn Z U ∧ U.Nonempty ∧ IsZariskiOpenIn X V ∧ V.Nonempty ∧
    IsRegularIsomorphism U V p pInv

/-- A pseudo-isomorphism `f : X ⇢ Y` between projective threefolds: a birational map that
restricts to a regular isomorphism `U ≃ V` between nonempty Zariski-open subsets whose
complements `X \ U` and `Y \ V` are unions of curves. -/
def IsPseudoIsomorphism {N₁ N₂ : ℕ} (X : Set (ProjSpace N₁)) (Y : Set (ProjSpace N₂))
    (U : Set (ProjSpace N₁)) (V : Set (ProjSpace N₂))
    (f : ProjSpace N₁ → ProjSpace N₂) (g : ProjSpace N₂ → ProjSpace N₁) : Prop :=
  IsZariskiOpenIn X U ∧ U.Nonempty ∧ IsZariskiOpenIn Y V ∧ V.Nonempty ∧
    IsUnionOfCurves (X \ U) ∧ IsUnionOfCurves (Y \ V) ∧
    IsRegularIsomorphism U V f g

/-- A prime Cartier divisor `E` on a smooth projective variety `Z`: an irreducible proper
Zariski-closed subset of `Z` locally cut out in `Z` by a single polynomial equation. -/
def IsPrimeDivisor {N : ℕ} (Z E : Set (ProjSpace N)) : Prop :=
  E ⊆ Z ∧ E ≠ Z ∧ IsProjSubvariety E ∧
    ∀ x ∈ E, ∃ (i : Fin (N + 1)) (z₀ : Fin N → ℂ) (g h : MvPolynomial (Fin N) ℂ),
      chartToProj i z₀ = x ∧ MvPolynomial.eval z₀ g ≠ 0 ∧
      ∀ z : Fin N → ℂ, MvPolynomial.eval z g ≠ 0 →
        (chartToProj i z ∈ E ↔ chartToProj i z ∈ Z ∧ MvPolynomial.eval z h = 0)

/-- Evaluation of an `m`-tuple of polynomials `u` at an affine point `z ∈ ℂ^N`. -/
noncomputable def evalTuple {N m : ℕ} (u : Fin m → MvPolynomial (Fin N) ℂ)
    (z : Fin N → ℂ) : Fin m → ℂ :=
  fun k => MvPolynomial.eval z (u k)

/-- `u = (u_0, …, u_{m-1})` is a regular system of algebraic local coordinates on the smooth
`m`-dimensional projective variety `X` at `x = chartToProj i z₀ ∈ X`. -/
def IsLocalCoordSystem {N : ℕ} (m : ℕ) (X : Set (ProjSpace N)) (x : ProjSpace N)
    (i : Fin (N + 1)) (z₀ : Fin N → ℂ) (g : MvPolynomial (Fin N) ℂ)
    (u : Fin m → MvPolynomial (Fin N) ℂ) : Prop :=
  ∃ f : Fin (N - m) → MvPolynomial (Fin N) ℂ,
    chartToProj i z₀ = x ∧ MvPolynomial.eval z₀ g ≠ 0 ∧
    (∀ z : Fin N → ℂ, MvPolynomial.eval z g ≠ 0 →
      (chartToProj i z ∈ X ↔ ∀ a : Fin (N - m), MvPolynomial.eval z (f a) = 0)) ∧
    Function.Bijective (polyJacobian (Sum.elim u f) z₀)

/-- Discrepancy `a = ord_E(K_{Z/X}) ∈ ℕ` of a prime divisor `E ⊆ Z` with respect to a
birational morphism `p : Z → X` of smooth `m`-dimensional projective varieties: at a smooth
point `x ∈ E` with local coordinates `u = (u_0, …, u_{m-1})` on `Z` cutting out `E = {u_0 = 0}`
and local coordinates `v = (v_0, …, v_{m-1})` on `X` at `p x`, the local coordinate expression
`Φ` of `p` (`v ∘ p = Φ ∘ u` on `Z` near `x`) has complex Jacobian determinant
`det(DΦ(y)) = y_0^a · h(y)` with `h` continuous and nonvanishing at `u(z₀)`. -/
def HasDiscrepancy {N₁ N₂ : ℕ} (m : ℕ) [NeZero m] (Z : Set (ProjSpace N₁))
    (X : Set (ProjSpace N₂)) (p : ProjSpace N₁ → ProjSpace N₂)
    (E : Set (ProjSpace N₁)) (a : ℕ) : Prop :=
  ∃ (x : ProjSpace N₁) (i₁ : Fin (N₁ + 1)) (z₀ : Fin N₁ → ℂ)
    (g₁ : MvPolynomial (Fin N₁) ℂ) (u : Fin m → MvPolynomial (Fin N₁) ℂ)
    (i₂ : Fin (N₂ + 1)) (w₀ : Fin N₂ → ℂ)
    (g₂ : MvPolynomial (Fin N₂) ℂ) (v : Fin m → MvPolynomial (Fin N₂) ℂ)
    (Φ : (Fin m → ℂ) → (Fin m → ℂ)) (h : (Fin m → ℂ) → ℂ),
    x ∈ E ∧
    IsLocalCoordSystem m Z x i₁ z₀ g₁ u ∧
    (∀ z : Fin N₁ → ℂ, MvPolynomial.eval z g₁ ≠ 0 →
      (chartToProj i₁ z ∈ E ↔
        chartToProj i₁ z ∈ Z ∧ MvPolynomial.eval z (u 0) = 0)) ∧
    IsLocalCoordSystem m X (p x) i₂ w₀ g₂ v ∧
    (∀ᶠ y in nhds (evalTuple u z₀), DifferentiableAt ℂ Φ y) ∧
    ContinuousAt h (evalTuple u z₀) ∧
    h (evalTuple u z₀) ≠ 0 ∧
    (∀ W ∈ nhds w₀, ∀ᶠ z in nhds z₀, chartToProj i₁ z ∈ Z →
      ∃ w ∈ W, MvPolynomial.eval w g₂ ≠ 0 ∧
        p (chartToProj i₁ z) = chartToProj i₂ w ∧
        evalTuple v w = Φ (evalTuple u z)) ∧
    (∀ᶠ y in nhds (evalTuple u z₀),
      LinearMap.det (fderiv ℂ Φ y).toLinearMap = (y 0) ^ a * h y)

/-- Do there exist smooth irreducible complex projective varieties `X` and `Y` of dimension
`3`, a pseudo-isomorphism `f : X ⇢ Y` (restricting to an isomorphism `U ≃ V` outside unions
of curves), a smooth irreducible projective variety `Z` with birational morphisms `p : Z → X`
and `q : Z → Y` resolving `f ∘ p` (so `q = f ∘ p` on `p⁻¹(U)`), and a prime divisor `E` on
`Z` whose discrepancy with respect to `p` differs from its discrepancy with respect to `q`? -/
theorem main :
    ∃ (N₁ N₂ N₃ : ℕ)
      (X : Set (ProjSpace N₁)) (Y : Set (ProjSpace N₂)) (Z : Set (ProjSpace N₃))
      (U : Set (ProjSpace N₁)) (V : Set (ProjSpace N₂))
      (f : ProjSpace N₁ → ProjSpace N₂) (g : ProjSpace N₂ → ProjSpace N₁)
      (p : ProjSpace N₃ → ProjSpace N₁) (q : ProjSpace N₃ → ProjSpace N₂)
      (E : Set (ProjSpace N₃)) (a₁ a₂ : ℕ),
      IsSmoothProjVariety 3 X ∧
      IsSmoothProjVariety 3 Y ∧
      IsSmoothProjVariety 3 Z ∧
      IsPseudoIsomorphism X Y U V f g ∧
      IsBirationalMorphism Z X p ∧
      IsBirationalMorphism Z Y q ∧
      (∀ z ∈ Z, p z ∈ U → q z = f (p z)) ∧
      IsPrimeDivisor Z E ∧
      HasDiscrepancy 3 Z X p E a₁ ∧
      HasDiscrepancy 3 Z Y q E a₂ ∧
      a₁ ≠ a₂ := by
  sorry

end OMA.S_mo_159418
