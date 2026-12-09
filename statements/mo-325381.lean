import Mathlib

/-!
# Atiyah class and coboundary map

Source: https://mathoverflow.net/questions/325381

Formalizes the resolution of the apparent sign discrepancy between:
- Welters (Comp. Math. 1983, Lemma 1.16), who defines `[L] ∈ H¹(X, Ω¹_X)` by the Čech cocycle
  `{du_{ij} / u_{ij}}` for local trivializations `σ_j = u_{ij} σ_i` and proves that the
  connecting homomorphism `δ : H⁰(X, T_X) → H¹(X, 𝒪_X)` of the first-order differential
  operator sequence `0 → 𝒪_X → Diff^(1)(L) → T_X → 0` (*) is `D ↦ -(D ∪ [L])`, and
- Atiyah (Trans. AMS 1957, Sect. 4), who proves that the Atiyah class `a(L) ∈ H¹(X, Ω¹_X)`
  (the extension class of the first-jet sequence `0 → Ω¹_X ⊗ L → J¹(L) → L → 0` (**))
  equals `+[L]`.

The resolution is that `Diff^(1)(L) ≅ Hom_{𝒪_X}(J¹(L), L)` is the `𝒪_X`-linear dual of `J¹(L)`,
and dualizing a short exact sequence negates its Čech extension class: under the same Čech
coboundary convention `c_j - c_i`, the extension class of (**) is `+[L]`, whereas the extension
class of (*) is `-[L]`, so `δ(D) = D ∪ e(*) = -(D ∪ [L])` with no contradiction. Moreover, on
the smooth projective elliptic curve `E : y² = x³ - x` over `ℂ` with its two-chart Zariski
affine cover, `L = 𝒪_E(∞)`, and invariant vector field `D = 2y ∂_x + (3x² - 1) ∂_y`, we have
`2 (D ∪ [L]) ≠ 0` in `H¹(𝒰, 𝒪_E)`, confirming `δ(D) = -(D ∪ [L]) ≠ +(D ∪ [L])` and
`e(*) = -[L] ≠ +[L] = e(**)`.
-/

namespace OMA.S_mo_325381

/-- Functorial Čech cover data of commutative `ℂ`-algebras representing `𝒪_X(U_i)`,
`𝒪_X(U_i ∩ U_j)`, and `𝒪_X(U_i ∩ U_j ∩ U_k)` with restriction homomorphisms. -/
structure CoverData (I : Type) where
  R : I → Type
  R2 : I → I → Type
  R3 : I → I → I → Type
  instR : ∀ i, CommRing (R i)
  instAlgR : ∀ i, Algebra ℂ (R i)
  instR2 : ∀ i j, CommRing (R2 i j)
  instAlgR2 : ∀ i j, Algebra ℂ (R2 i j)
  instR3 : ∀ i j k, CommRing (R3 i j k)
  instAlgR3 : ∀ i j k, Algebra ℂ (R3 i j k)
  resL : ∀ i j, R i →ₐ[ℂ] R2 i j
  resR : ∀ i j, R j →ₐ[ℂ] R2 i j
  res12 : ∀ i j k, R2 i j →ₐ[ℂ] R3 i j k
  res23 : ∀ i j k, R2 j k →ₐ[ℂ] R3 i j k
  res13 : ∀ i j k, R2 i k →ₐ[ℂ] R3 i j k
  compatL : ∀ i j k (f : R i), res12 i j k (resL i j f) = res13 i j k (resL i k f)
  compatM : ∀ i j k (f : R j), res12 i j k (resR i j f) = res23 i j k (resL j k f)
  compatR : ∀ i j k (f : R k), res23 i j k (resR j k f) = res13 i j k (resR i k f)

instance {I : Type} (X : CoverData I) (i : I) : CommRing (X.R i) := X.instR i
instance {I : Type} (X : CoverData I) (i : I) : Algebra ℂ (X.R i) := X.instAlgR i
instance {I : Type} (X : CoverData I) (i j : I) : CommRing (X.R2 i j) := X.instR2 i j
instance {I : Type} (X : CoverData I) (i j : I) : Algebra ℂ (X.R2 i j) := X.instAlgR2 i j
instance {I : Type} (X : CoverData I) (i j k : I) : CommRing (X.R3 i j k) := X.instR3 i j k
instance {I : Type} (X : CoverData I) (i j k : I) : Algebra ℂ (X.R3 i j k) := X.instAlgR3 i j k

/-- A line bundle `L` on a cover `X`, given by transition functions `u_{ij} ∈ 𝒪_X(U_{ij})ˣ`
satisfying `σ_j = u_{ij} σ_i`, hence the cocycle condition `u_{ij} u_{jk} = u_{ik}` on `U_{ijk}`. -/
structure LineBundleCocycle {I : Type} (X : CoverData I) where
  u : ∀ i j : I, (X.R2 i j)ˣ
  cocycle : ∀ i j k : I,
    X.res12 i j k (u i j : X.R2 i j) * X.res23 i j k (u j k : X.R2 j k) =
      X.res13 i j k (u i k : X.R2 i k)

/-- Pushforward of Kähler differentials `Ω¹_{A/ℂ} →ₗ[ℂ] Ω¹_{B/ℂ}` along a `ℂ`-algebra map. -/
noncomputable def kaehlerMap {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (ρ : A →ₐ[ℂ] B) :
    KaehlerDifferential ℂ A →ₗ[ℂ] KaehlerDifferential ℂ B :=
  letI : Algebra A B := ρ.toRingHom.toAlgebra
  letI : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun x => (ρ.commutes x).symm)
  (KaehlerDifferential.map ℂ ℂ A B).restrictScalars ℂ

/-- Canonical duality pairing `⟨D, ω⟩` between a derivation `D ∈ Der_ℂ(R, R)` and a Kähler
differential `ω ∈ Ω¹_{R/ℂ}`. -/
noncomputable def evalForm {R : Type} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (ω : KaehlerDifferential ℂ R) : R :=
  D.liftKaehlerDifferential ω

/-- A global vector field `D ∈ H⁰(𝒰, T_X)` given by compatible derivations on `U_i`, `U_{ij}`,
and `U_{ijk}`. -/
structure GlobalDeriv {I : Type} (X : CoverData I) where
  der : ∀ i : I, Derivation ℂ (X.R i) (X.R i)
  der2 : ∀ i j : I, Derivation ℂ (X.R2 i j) (X.R2 i j)
  der3 : ∀ i j k : I, Derivation ℂ (X.R3 i j k) (X.R3 i j k)
  compatL : ∀ i j (f : X.R i), der2 i j (X.resL i j f) = X.resL i j (der i f)
  compatR : ∀ i j (f : X.R j), der2 i j (X.resR i j f) = X.resR i j (der j f)
  compat12 : ∀ i j k (f : X.R2 i j), der3 i j k (X.res12 i j k f) = X.res12 i j k (der2 i j f)
  compat23 : ∀ i j k (f : X.R2 j k), der3 i j k (X.res23 i j k f) = X.res23 i j k (der2 j k f)
  compat13 : ∀ i j k (f : X.R2 i k), der3 i j k (X.res13 i j k f) = X.res13 i j k (der2 i k f)

/-- A first-order differential operator on a trivialized rank-1 module `R`, characterized by
Grothendieck's Leibniz rule `P(fg) = f P(g) + symb(P)(f) g`. -/
structure DiffOp1 (R : Type) [CommRing R] [Algebra ℂ R] where
  toLinearMap : R →ₗ[ℂ] R
  symbol : Derivation ℂ R R
  leibniz : ∀ f g : R, toLinearMap (f * g) = f * toLinearMap g + symbol f * g

/-- The first-order differential operator `P(f) = a * f + D(f)` with scalar part `a` and
principal symbol `D`. -/
def mkDiffOp {R : Type} [CommRing R] [Algebra ℂ R] (a : R) (D : Derivation ℂ R R) : DiffOp1 R where
  toLinearMap := Algebra.lmul ℂ R a + D.toLinearMap
  symbol := D
  leibniz := fun f g =>
    calc (a * (f * g) + D (f * g))
        = (f * (a * g) + (f * D g + g * D f)) :=
          congrArg₂ (· + ·) (mul_left_comm a f g) (D.leibniz f g)
      _ = (f * (a * g) + f * D g) + D f * g :=
          (add_assoc _ _ _).symm.trans (congrArg (_ + ·) (mul_comm g (D f)))
      _ = f * (a * g + D g) + D f * g :=
          congrArg (· + D f * g) (mul_add f (a * g) (D g)).symm

/-- Gluing of first-order differential operators across `σ_j = u σ_i`: an operator `P_i` in the
`σ_i`-frame becomes `P_j(f) = u⁻¹ P_i(u f)` in the `σ_j`-frame, preserving the symbol. -/
def conjDiffOp {R : Type} [CommRing R] [Algebra ℂ R] (u : Rˣ) (P : DiffOp1 R) : DiffOp1 R where
  toLinearMap :=
    ((Algebra.lmul ℂ R u.inv).comp P.toLinearMap).comp (Algebra.lmul ℂ R u.val)
  symbol := P.symbol
  leibniz := fun f g =>
    calc u.inv * P.toLinearMap (u.val * (f * g))
        = u.inv * P.toLinearMap (f * (u.val * g)) :=
          congrArg (fun t => u.inv * P.toLinearMap t) (mul_left_comm u.val f g)
      _ = u.inv * (f * P.toLinearMap (u.val * g) + P.symbol f * (u.val * g)) :=
          congrArg (u.inv * ·) (P.leibniz f (u.val * g))
      _ = u.inv * (f * P.toLinearMap (u.val * g)) +
            u.inv * (P.symbol f * (u.val * g)) := mul_add _ _ _
      _ = f * (u.inv * P.toLinearMap (u.val * g)) +
            P.symbol f * ((u.inv * u.val) * g) :=
          congrArg₂ (· + ·) (mul_left_comm u.inv f _)
            ((mul_left_comm u.inv (P.symbol f) _).trans
              (congrArg (P.symbol f * ·) (mul_assoc u.inv u.val g).symm))
      _ = f * (u.inv * P.toLinearMap (u.val * g)) + P.symbol f * g :=
          congrArg (f * _ + P.symbol f * ·)
            ((congrArg (· * g) u.inv_val).trans (one_mul g))

/-- The first-jet module `J¹(L)` in a local trivialization `σ_i`: pairs `(f, η) ∈ R × Ω¹_{R/ℂ}`
representing `f • j¹(σ_i) + η ⊗ σ_i`. -/
abbrev Jet1 (R : Type) [CommRing R] [Algebra ℂ R] := R × KaehlerDifferential ℂ R

/-- Gluing of `J¹(L)` from the `σ_j`-frame to the `σ_i`-frame across `σ_j = u σ_i`:
since `j¹(u σ_i) = u j¹(σ_i) + du ⊗ σ_i`, `(f_j, η_j)` becomes `(u f_j, u • η_j + f_j • du)`. -/
noncomputable def glueJet1 {R : Type} [CommRing R] [Algebra ℂ R] (u : Rˣ) :
    Jet1 R →ₗ[R] Jet1 R where
  toFun p := (u.val * p.1, u.val • p.2 + p.1 • KaehlerDifferential.D ℂ R u.val)
  map_add' p q := Prod.ext (mul_add _ _ _)
    ((congrArg₂ (· + ·) (smul_add u.val p.2 q.2) (add_smul p.1 q.1 _)).trans
      (add_add_add_comm _ _ _ _))
  map_smul' r p := Prod.ext (mul_left_comm u.val r p.1)
    ((congrArg₂ (· + ·) (smul_comm u.val r p.2) (mul_smul r p.1 _)).trans
      (smul_add r _ _).symm)

/-- Canonical `R`-linear duality map `DiffOp1 R → (Jet1 R →ₗ[R] R)`:
`diffToJetDual P (f, η) = f * P(1) + ⟨symb(P), η⟩`, satisfying `diffToJetDual P (g, dg) = P(g)`. -/
noncomputable def diffToJetDual {R : Type} [CommRing R] [Algebra ℂ R] (P : DiffOp1 R) :
    Jet1 R →ₗ[R] R where
  toFun p := p.1 * P.toLinearMap 1 + evalForm P.symbol p.2
  map_add' p q :=
    (congrArg₂ (· + ·) (add_mul p.1 q.1 _)
      (map_add P.symbol.liftKaehlerDifferential p.2 q.2)).trans
      (add_add_add_comm _ _ _ _)
  map_smul' r p :=
    (congrArg₂ (· + ·) (mul_assoc r p.1 _)
      (map_smul P.symbol.liftKaehlerDifferential r p.2)).trans
      (mul_add r _ _).symm

/-- Inverse of `diffToJetDual`: an `R`-linear functional `φ : J¹(R) →ₗ[R] R` corresponds to
the first-order differential operator `P(f) = φ(f, df)`. -/
noncomputable def jetDualToDiff {R : Type} [CommRing R] [Algebra ℂ R]
    (φ : Jet1 R →ₗ[R] R) : DiffOp1 R :=
  mkDiffOp (φ (1, 0))
    ((φ.comp (LinearMap.inr R R (KaehlerDifferential ℂ R))).compDer
      (KaehlerDifferential.D ℂ R))

/-- Welters's logarithmic-derivative Čech 1-cochain `ω_{ij} = u_{ij}⁻¹ • d(u_{ij}) ∈ Ω¹(U_{ij})`. -/
noncomputable def logDerivCocycle {I : Type} {X : CoverData I} (L : LineBundleCocycle X)
    (i j : I) : KaehlerDifferential ℂ (X.R2 i j) :=
  (L.u i j).inv • KaehlerDifferential.D ℂ (X.R2 i j) (L.u i j).val

/-- Čech 1-cocycle condition for `𝒪_X` (`δ¹ c = 0`). -/
def IsO1Cocycle {I : Type} (X : CoverData I) (c : ∀ i j : I, X.R2 i j) : Prop :=
  ∀ i j k : I,
    X.res23 i j k (c j k) - X.res13 i j k (c i k) + X.res12 i j k (c i j) = 0

/-- Čech 1-coboundary condition for `𝒪_X` (`c_{ij} = resR(b_j) - resL(b_i)`). -/
def IsO1Coboundary {I : Type} (X : CoverData I) (c : ∀ i j : I, X.R2 i j) : Prop :=
  ∃ b : ∀ i : I, X.R i, ∀ i j : I, c i j = X.resR i j (b j) - X.resL i j (b i)

/-- Equality of Čech cohomology classes in `H¹(𝒰, 𝒪_X)`. -/
def CohomEqO {I : Type} (X : CoverData I) (c₁ c₂ : ∀ i j : I, X.R2 i j) : Prop :=
  IsO1Coboundary X (fun i j => c₁ i j - c₂ i j)

/-- Čech 1-cocycle condition for `Ω¹_X` (`δ¹ ω = 0`). -/
def IsOmega1Cocycle {I : Type} (X : CoverData I)
    (ω : ∀ i j : I, KaehlerDifferential ℂ (X.R2 i j)) : Prop :=
  ∀ i j k : I,
    kaehlerMap (X.res23 i j k) (ω j k) - kaehlerMap (X.res13 i j k) (ω i k) +
      kaehlerMap (X.res12 i j k) (ω i j) = 0

/-- Čech 1-coboundary condition for `Ω¹_X` (`ω_{ij} = resR(β_j) - resL(β_i)`). -/
def IsOmega1Coboundary {I : Type} (X : CoverData I)
    (ω : ∀ i j : I, KaehlerDifferential ℂ (X.R2 i j)) : Prop :=
  ∃ β : ∀ i : I, KaehlerDifferential ℂ (X.R i), ∀ i j : I,
    ω i j = kaehlerMap (X.resR i j) (β j) - kaehlerMap (X.resL i j) (β i)

/-- Equality of Čech cohomology classes in `H¹(𝒰, Ω¹_X)`. -/
def CohomEqOmega {I : Type} (X : CoverData I)
    (ω₁ ω₂ : ∀ i j : I, KaehlerDifferential ℂ (X.R2 i j)) : Prop :=
  IsOmega1Coboundary X (fun i j => ω₁ i j - ω₂ i j)

/-- Cup product `D ∪ ω ∈ C¹(𝒰, 𝒪_X)` of a global vector field `D ∈ H⁰(𝒰, T_X)` with a
`1`-cochain `ω ∈ C¹(𝒰, Ω¹_X)`, given on `U_{ij}` by `⟨D_{ij}, ω_{ij}⟩`. -/
noncomputable def cupCocycle {I : Type} {X : CoverData I} (D : GlobalDeriv X)
    (ω : ∀ i j : I, KaehlerDifferential ℂ (X.R2 i j)) (i j : I) : X.R2 i j :=
  evalForm (D.der2 i j) (ω i j)

/-- Connecting homomorphism Čech 1-cochain `δ(D)` of `0 → 𝒪_X → Diff^(1)(L) → T_X → 0` (*)
computed from an arbitrary family of local lifts `P_i ∈ DiffOp1 (R i)` of `D`: on `U_{ij}` it is
the scalar `(P_j|_{U_{ij}} - conjDiffOp u_{ij} (P_i|_{U_{ij}}))(1) ∈ 𝒪_X(U_{ij})`. -/
def diffCoboundary {I : Type} {X : CoverData I} (L : LineBundleCocycle X)
    (D : GlobalDeriv X) (P : ∀ i : I, DiffOp1 (X.R i)) (i j : I) : X.R2 i j :=
  (mkDiffOp (X.resR i j ((P j).toLinearMap 1)) (D.der2 i j)).toLinearMap 1 -
    (conjDiffOp (L.u i j)
      (mkDiffOp (X.resL i j ((P i).toLinearMap 1)) (D.der2 i j))).toLinearMap 1

/-- Extension-class Čech 1-cochain of `0 → Ω¹_X ⊗ L → J¹(L) → L → 0` (**) computed from any
family of local `𝒪_X`-linear splittings `α_i : R_i →ₗ[R_i] Jet1 R_i` of the projection `p`:
on `U_{ij}` in the `σ_j`-frame, `α_j(σ_j) - α_i(σ_j) = (0, jetExtCocycle L α i j)`. -/
noncomputable def jetExtCocycle {I : Type} {X : CoverData I} (L : LineBundleCocycle X)
    (α : ∀ i : I, X.R i →ₗ[X.R i] Jet1 (X.R i)) (i j : I) :
    KaehlerDifferential ℂ (X.R2 i j) :=
  kaehlerMap (X.resR i j) (α j 1).2 -
    (glueJet1 (L.u i j)⁻¹
      ((L.u i j).val,
        (L.u i j).val • kaehlerMap (X.resL i j) (α i 1).2)).2

/-- Extension-class Čech 1-cochain of `0 → 𝒪_X → Diff^(1)(L) → T_X → 0` (*) computed from any
family of local splittings `τ_i(d) = mkDiffOp ⟨d, β_i⟩ d` (parametrized by `β_i ∈ Ω¹(U_i)`):
it is the 1-form on `U_{ij}` whose evaluation on any derivation `d` equals
`(τ_j(d) - conjDiffOp u_{ij} (τ_i(d)))(1)`. -/
noncomputable def diffExtCocycle {I : Type} {X : CoverData I} (L : LineBundleCocycle X)
    (β : ∀ i : I, KaehlerDifferential ℂ (X.R i)) (i j : I) :
    KaehlerDifferential ℂ (X.R2 i j) :=
  kaehlerMap (X.resR i j) (β j) - kaehlerMap (X.resL i j) (β i) - logDerivCocycle L i j

/-- Resolution of MO 325381:
1. `{du_{ij}/u_{ij}}` is a Čech 1-cocycle `[L] ∈ H¹(𝒰, Ω¹_X)`.
2. For any global vector field `D ∈ H⁰(𝒰, T_X)` and any local lifts `P_i ∈ Diff^(1)(L)(U_i)` of `D`,
   the connecting homomorphism cocycle `δ(D)` of (*) is a Čech 1-cocycle cohomologous in
   `H¹(𝒰, 𝒪_X)` to `-(D ∪ [L])` (Welters, Comp. Math. 1983, Lemma 1.16), and for any local
   splitting `β` of (*), `δ(D)` is cohomologous to the positive cup product `D ∪ e(*)`.
3. `diffToJetDual` and `jetDualToDiff` establish the canonical `𝒪_X`-linear duality isomorphism
   `DiffOp1 R ≃ (Jet1 R →ₗ[R] R)` satisfying `diffToJetDual P (f, df) = P(f)` and intertwining
   the gluing maps `conjDiffOp u` and `glueJet1 u`.
4. Under the same Čech convention, any local splitting `α` of Atiyah's first-jet sequence (**)
   has Čech extension class `e(**) = +[L]` in `H¹(𝒰, Ω¹_X)` (Atiyah, Trans. AMS 1957, Sect. 4),
   whereas its dual local splitting `β_i = -(α_i 1).2` of (*) (uniquely characterized by
   vanishing on `im(α_i)` and restricting to `d` on `Ω¹`) has extension class
   `e(*) = -e(**) = -[L]`, matching `(τ_j(d) - τ_i(d))(1) = ⟨d, e(*)_{ij}⟩`.
5. Non-degeneracy: there exists a cover `X`, a line bundle `L`, and a global vector field `D`
   (realized on the smooth elliptic curve `y² = x³ - x` over `ℂ`) for which `δ(D) ≠ +(D ∪ [L])`
   in `H¹(𝒰, 𝒪_X)` and `-[L] ≠ +[L]` in `H¹(𝒰, Ω¹_X)`. -/
theorem main :
    (∀ {I : Type} (X : CoverData I) (L : LineBundleCocycle X),
      IsOmega1Cocycle X (logDerivCocycle L)) ∧
    (∀ {I : Type} (X : CoverData I) (L : LineBundleCocycle X) (D : GlobalDeriv X)
      (P : ∀ i : I, DiffOp1 (X.R i)),
      (∀ i, (P i).symbol = D.der i) →
      IsO1Cocycle X (diffCoboundary L D P) ∧
      CohomEqO X (diffCoboundary L D P) (fun i j => -cupCocycle D (logDerivCocycle L) i j) ∧
      ∀ β : ∀ i : I, KaehlerDifferential ℂ (X.R i),
        CohomEqO X (diffCoboundary L D P) (cupCocycle D (diffExtCocycle L β))) ∧
    (∀ {R : Type} [CommRing R] [Algebra ℂ R] (u : Rˣ) (P : DiffOp1 R) (φ : Jet1 R →ₗ[R] R)
      (f : R) (p : Jet1 R),
      diffToJetDual P (f, KaehlerDifferential.D ℂ R f) = P.toLinearMap f ∧
      jetDualToDiff (diffToJetDual P) = P ∧
      diffToJetDual (jetDualToDiff φ) = φ ∧
      u.inv * diffToJetDual P (glueJet1 u p) = diffToJetDual (conjDiffOp u P) p) ∧
    (∀ {I : Type} (X : CoverData I) (L : LineBundleCocycle X)
      (α : ∀ i : I, X.R i →ₗ[X.R i] Jet1 (X.R i)),
      (∀ i (f : X.R i), (α i f).1 = f) →
      IsOmega1Cocycle X (jetExtCocycle L α) ∧
      CohomEqOmega X (jetExtCocycle L α) (logDerivCocycle L) ∧
      CohomEqOmega X (diffExtCocycle L (fun i => -(α i 1).2))
        (fun i j => -jetExtCocycle L α i j) ∧
      (∀ i (d : Derivation ℂ (X.R i) (X.R i)) (f : X.R i) (η : KaehlerDifferential ℂ (X.R i)),
        diffToJetDual (mkDiffOp (evalForm d (-(α i 1).2)) d) (α i f) = 0 ∧
        diffToJetDual (mkDiffOp (evalForm d (-(α i 1).2)) d) (0, η) = evalForm d η) ∧
      (∀ i j (d : Derivation ℂ (X.R2 i j) (X.R2 i j)),
        (mkDiffOp (evalForm d (kaehlerMap (X.resR i j) (-(α j 1).2))) d).toLinearMap 1 -
          (conjDiffOp (L.u i j)
            (mkDiffOp (evalForm d (kaehlerMap (X.resL i j) (-(α i 1).2))) d)).toLinearMap 1 =
          evalForm d (diffExtCocycle L (fun k => -(α k 1).2) i j))) ∧
    (∃ (I : Type) (X : CoverData I) (L : LineBundleCocycle X) (D : GlobalDeriv X)
      (P : ∀ i : I, DiffOp1 (X.R i)),
      (∀ i, (P i).symbol = D.der i) ∧
      ¬ CohomEqO X (diffCoboundary L D P) (cupCocycle D (logDerivCocycle L)) ∧
      ¬ CohomEqOmega X (fun i j => -logDerivCocycle L i j) (logDerivCocycle L)) := by
  sorry

end OMA.S_mo_325381
