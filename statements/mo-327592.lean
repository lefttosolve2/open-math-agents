import Mathlib

/-!
# MO 327592: Algorithm to compute a maximal common submodule extending a common submodule

Source: https://mathoverflow.net/questions/327592

Let `R` be a commutative Noetherian ring (in particular, a multivariate polynomial ring
`k[x_1, ..., x_d]` over a field `k`), and let `N ↪ M_1` and `N ↪ M_2` be injective `R`-linear
maps between finitely generated `R`-modules given by finite presentations.

Following the question and its clarification by the author (maximality under strict extension
compatible with the given embeddings into `M_1` and `M_2`) together with the equivalent ambient
formulation in `W = M_1 × M_2` (`X ≤ X' ≤ W` maximal with `X' ⊓ Y = ⊥` and `X' ⊓ Z = ⊥` for
`Y = M_1 × 0` and `Z = 0 × M_2`), this statement establishes:
1. Exact associated-prime criterion and finite one-step augmentation theorem over any commutative
   Noetherian ring `R`: `X'` fails to be maximal iff there exists `P ∈ Ass_R(W / X')` such that
   `(Y₀ :_R V[P]) ≤ P` and `(Z₀ :_R V[P]) ≤ P`, and for any finite generating set `S` of `V[P]`
   some element of `S ∪ (S + S)` lifts to a strictly larger valid submodule `X' ⊔ R • w`.
2. Explicit finite-step terminating algorithm (`iterateExtra` / `buildPresentation`) from finite
   presentations of `N, M_1, M_2` and embedding matrices `A_1, A_2`, using only standard effective
   Noetherian submodule primitives (associated primes, colon submodule generators, ideal-quotient
   containment in a prime, and syzygy generators), producing an explicit finite presentation of a
   maximal common submodule `K` together with embedding matrices `N ↪ K ↪ M_1, M_2`.
3. Specialization to multivariate polynomial rings `MvPolynomial (Fin d) k` over any field `k`.
4. Counterexample over `ℚ[X]` showing that replacing `M_1, M_2` by `M_1 / N, M_2 / N` (as
   suggested in the question's Edit) is not equivalent: `M_1 / N ≅ M_2 / N ≠ 0` can hold even when
   `N` itself is already maximal inside `M_1` and `M_2`.
-/

namespace OMA.S_mo_327592

/-- Explicit finite presentation of an `R`-module `(Fin numGens → R) ⧸ span(rels)`. -/
structure FinPresentation (R : Type) [CommRing R] where
  numGens : ℕ
  rels : List (Fin numGens → R)

/-- The relation submodule of a finite presentation. -/
def FinPresentation.relSubmodule {R : Type} [CommRing R] (P : FinPresentation R) :
    Submodule R (Fin P.numGens → R) :=
  Submodule.span R {v | v ∈ P.rels}

/-- The finitely presented `R`-module attached to `P`. -/
abbrev FinPresentation.Mod {R : Type} [CommRing R] (P : FinPresentation R) : Type :=
  (Fin P.numGens → R) ⧸ P.relSubmodule

/-- A matrix `A : Matrix (Fin Q.numGens) (Fin P.numGens) R` defines a map `P.Mod →ₗ[R] Q.Mod`
when it sends every relation of `P` into `Q.relSubmodule`. -/
def MatrixValid {R : Type} [CommRing R] (P Q : FinPresentation R)
    (A : Matrix (Fin Q.numGens) (Fin P.numGens) R) : Prop :=
  ∀ r ∈ P.rels, Matrix.mulVecLin A r ∈ Q.relSubmodule

/-- The `R`-linear map `P.Mod →ₗ[R] Q.Mod` induced by a valid presentation matrix `A`. -/
def matrixInducedMap {R : Type} [CommRing R] (P Q : FinPresentation R)
    (A : Matrix (Fin Q.numGens) (Fin P.numGens) R) (hA : MatrixValid P Q A) :
    P.Mod →ₗ[R] Q.Mod :=
  Submodule.mapQ P.relSubmodule Q.relSubmodule (Matrix.mulVecLin A)
    (Submodule.span_le.mpr fun r hr => hA r hr)

/-- Standard effective Noetherian submodule primitives on free modules `Fin m → R` (computable via
Gröbner bases and primary decomposition over polynomial rings `k[x_1, ..., x_d]`). -/
structure EffectiveNoetherian (R : Type) [CommRing R] [IsNoetherianRing R] where
  /-- Finite list of generator lists for the associated primes of `(Fin m → R) ⧸ span(gens)`. -/
  assPrimes : (m : ℕ) → List (Fin m → R) → List (List R)
  /-- Finite generator list of the colon submodule `{w | ∀ r ∈ pGens, r • w ∈ span(gens)}`. -/
  colonGens : (m : ℕ) → List (Fin m → R) → List R → List (Fin m → R)
  /-- Decides whether `{r : R | r • w ∈ span(gens)} ⊆ Ideal.span(pGens)`. -/
  colonSubPrime : (m : ℕ) → List (Fin m → R) → (Fin m → R) → List R → Bool
  /-- Finite generator list of the syzygy module `{c | ∑ i, c i • gens i = 0}`. -/
  syzygyGens : {m k : ℕ} → (Fin k → (Fin m → R)) → List (Fin k → R)
  h_ass_mem : ∀ m gens pGens, pGens ∈ assPrimes m gens →
    Ideal.span {r | r ∈ pGens} ∈
      associatedPrimes R ((Fin m → R) ⧸ Submodule.span R {v | v ∈ gens})
  h_ass_complete : ∀ m gens P,
    P ∈ associatedPrimes R ((Fin m → R) ⧸ Submodule.span R {v | v ∈ gens}) →
    ∃ pGens ∈ assPrimes m gens, Ideal.span {r | r ∈ pGens} = P
  h_colon : ∀ m gens pGens,
    (Submodule.span R {w | w ∈ colonGens m gens pGens} : Set (Fin m → R)) =
      {w : Fin m → R | ∀ r ∈ pGens, r • w ∈ Submodule.span R {v | v ∈ gens}}
  h_colonSubPrime : ∀ m gens w pGens,
    colonSubPrime m gens w pGens = true ↔
      ∀ r : R, r • w ∈ Submodule.span R {v | v ∈ gens} → r ∈ Ideal.span {s | s ∈ pGens}
  h_syzygy : ∀ {m k : ℕ} (gens : Fin k → (Fin m → R)),
    Submodule.span R {c | c ∈ syzygyGens gens} =
      LinearMap.ker (Fintype.linearCombination R gens)

/-- Left padding `Fin m₁ → R` into `Fin (m₁ + m₂) → R`. -/
def padLeft {R : Type} [Zero R] (m₁ m₂ : ℕ) (v : Fin m₁ → R) : Fin (m₁ + m₂) → R :=
  Fin.addCases v (fun _ => 0)

/-- Right padding `Fin m₂ → R` into `Fin (m₁ + m₂) → R`. -/
def padRight {R : Type} [Zero R] (m₁ m₂ : ℕ) (w : Fin m₂ → R) : Fin (m₁ + m₂) → R :=
  Fin.addCases (fun _ => 0) w

/-- Left projection `Fin (m₁ + m₂) → R` to `Fin m₁ → R`. -/
def projLeft {R : Type} (m₁ m₂ : ℕ) (z : Fin (m₁ + m₂) → R) : Fin m₁ → R :=
  fun i => z (Fin.castAdd m₂ i)

/-- Right projection `Fin (m₁ + m₂) → R` to `Fin m₂ → R`. -/
def projRight {R : Type} (m₁ m₂ : ℕ) (z : Fin (m₁ + m₂) → R) : Fin m₂ → R :=
  fun j => z (Fin.natAdd m₁ j)

/-- Ambient relations of `M_1 × M_2` in `Fin (m₁ + m₂) → R`. -/
def ambientRels {R : Type} [CommRing R] (P₁ P₂ : FinPresentation R) :
    List (Fin (P₁.numGens + P₂.numGens) → R) :=
  P₁.rels.map (padLeft P₁.numGens P₂.numGens) ++ P₂.rels.map (padRight P₁.numGens P₂.numGens)

/-- Standard generators of `Y = M_1 × 0` in `Fin (m₁ + m₂) → R`. -/
def leftFactorGens {R : Type} [CommRing R] (m₁ m₂ : ℕ) : List (Fin (m₁ + m₂) → R) :=
  List.ofFn fun i : Fin m₁ => padLeft m₁ m₂ (Pi.single i 1)

/-- Standard generators of `Z = 0 × M_2` in `Fin (m₁ + m₂) → R`. -/
def rightFactorGens {R : Type} [CommRing R] (m₁ m₂ : ℕ) : List (Fin (m₁ + m₂) → R) :=
  List.ofFn fun j : Fin m₂ => padRight m₁ m₂ (Pi.single j 1)

/-- Graph generators of `N ↪ M_1 × M_2` lifted to `Fin (m₁ + m₂) → R`. -/
def graphVecs {R : Type} [CommRing R] {P_N P₁ P₂ : FinPresentation R}
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R) :
    Fin P_N.numGens → (Fin (P₁.numGens + P₂.numGens) → R) :=
  fun j => Fin.addCases (fun i => A₁ i j) (fun i => A₂ i j)

/-- For a single prime `pGens`, search the finite generator list of `V[P]` for a valid
augmentation witness `wY`, `wZ`, or `wY + wZ`. -/
def findWitnessForPrime {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) {m : ℕ}
    (xList yList zList : List (Fin m → R)) (pGens : List R) : Option (Fin m → R) :=
  let cands := ops.colonGens m xList pGens
  match cands.find? (fun w => ops.colonSubPrime m (xList ++ yList) w pGens),
        cands.find? (fun w => ops.colonSubPrime m (xList ++ zList) w pGens) with
  | some wY, some wZ =>
    if ops.colonSubPrime m (xList ++ zList) wY pGens then some wY
    else if ops.colonSubPrime m (xList ++ yList) wZ pGens then some wZ
    else some (wY + wZ)
  | _, _ => none

/-- Computable one-step augmentation search over `ops.assPrimes`. -/
def augmentStep {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) {m : ℕ}
    (xList yList zList : List (Fin m → R)) : Option (Fin m → R) :=
  (ops.assPrimes m xList).findSome? (findWitnessForPrime ops xList yList zList)

/-- Iteratively accumulate extra graph generators `extra` for up to `steps` rounds. -/
def iterateExtra {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) (P_N P₁ P₂ : FinPresentation R)
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R) :
    ℕ → List (Fin (P₁.numGens + P₂.numGens) → R) → List (Fin (P₁.numGens + P₂.numGens) → R)
  | 0, extra => extra
  | n + 1, extra =>
    let xList := List.ofFn (graphVecs A₁ A₂) ++ extra ++ ambientRels P₁ P₂
    match augmentStep ops xList (leftFactorGens P₁.numGens P₂.numGens)
        (rightFactorGens P₁.numGens P₂.numGens) with
    | none => extra
    | some w => iterateExtra ops P_N P₁ P₂ A₁ A₂ n (w :: extra)

/-- Relation list of `K` built from `extra` via `ops.syzygyGens`. -/
def buildPresentationRels {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) (P_N P₁ P₂ : FinPresentation R)
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R)
    (extra : List (Fin (P₁.numGens + P₂.numGens) → R)) :
    List (Fin (P_N.numGens + extra.length) → R) :=
  let kGens : Fin (P_N.numGens + extra.length) → (Fin (P₁.numGens + P₂.numGens) → R) :=
    Fin.addCases (graphVecs A₁ A₂) extra.get
  let uRels := ambientRels P₁ P₂
  let allGens := Fin.addCases kGens uRels.get
  (ops.syzygyGens allGens).map (fun s i => s (Fin.castAdd uRels.length i))

/-- Explicit finite presentation of `K` built from `extra` via `ops.syzygyGens`. -/
def buildPresentation {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) (P_N P₁ P₂ : FinPresentation R)
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R)
    (extra : List (Fin (P₁.numGens + P₂.numGens) → R)) : FinPresentation R :=
  ⟨P_N.numGens + extra.length, buildPresentationRels ops P_N P₁ P₂ A₁ A₂ extra⟩

/-- Explicit inclusion matrix `N → K` (embedding the initial `P_N.numGens` generators). -/
def inclMatrixN {R : Type} [CommRing R] (n e : ℕ) : Matrix (Fin (n + e)) (Fin n) R :=
  Matrix.of fun i j => if i = Fin.castAdd e j then 1 else 0

/-- Explicit projection matrix `K → M_1` from the accumulated graph generators. -/
def projMatrix1 {R : Type} [CommRing R] (P_N P₁ P₂ : FinPresentation R)
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R)
    (extra : List (Fin (P₁.numGens + P₂.numGens) → R)) :
    Matrix (Fin P₁.numGens) (Fin (P_N.numGens + extra.length)) R :=
  Matrix.of fun i t =>
    projLeft P₁.numGens P₂.numGens (Fin.addCases (graphVecs A₁ A₂) extra.get t) i

/-- Explicit projection matrix `K → M_2` from the accumulated graph generators. -/
def projMatrix2 {R : Type} [CommRing R] (P_N P₁ P₂ : FinPresentation R)
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R)
    (extra : List (Fin (P₁.numGens + P₂.numGens) → R)) :
    Matrix (Fin P₂.numGens) (Fin (P_N.numGens + extra.length)) R :=
  Matrix.of fun i t =>
    projRight P₁.numGens P₂.numGens (Fin.addCases (graphVecs A₁ A₂) extra.get t) i

/-- Maximality of a common submodule `K` with embeddings `p₁ : K ↪ M₁`, `p₂ : K ↪ M₂`:
no module `Q` has a strictly larger compatible embedding `K ↪ Q ↪ M₁, M₂`. -/
def IsMaximalCommonSubmodule {R : Type} [CommRing R]
    {M₁ M₂ K : Type} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup K] [Module R K]
    (p₁ : K →ₗ[R] M₁) (p₂ : K →ₗ[R] M₂) : Prop :=
  Function.Injective p₁ ∧ Function.Injective p₂ ∧
  ∀ (Q : Type) [AddCommGroup Q] [Module R Q]
    (g : K →ₗ[R] Q) (q₁ : Q →ₗ[R] M₁) (q₂ : Q →ₗ[R] M₂),
    Function.Injective g → Function.Injective q₁ → Function.Injective q₂ →
    q₁.comp g = p₁ → q₂.comp g = p₂ → Function.Surjective g

/-- Ambient maximality of `X' ≤ W` disjoint from `Y` and `Z`. -/
def IsMaximalDisjoint {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
    (X' Y Z : Submodule R W) : Prop :=
  X' ⊓ Y = ⊥ ∧ X' ⊓ Z = ⊥ ∧
  ∀ X'' : Submodule R W, X' ≤ X'' → X'' ⊓ Y = ⊥ → X'' ⊓ Z = ⊥ → X'' = X'

/-- `P`-torsion submodule `V[P] = {v ∈ V | ∀ r ∈ P, r • v = 0}`. -/
def primeTorsion {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    (P : Ideal R) : Submodule R V where
  carrier := {v : V | ∀ r ∈ P, r • v = 0}
  add_mem' := fun {a b} ha hb r hr =>
    (smul_add r a b).trans ((congrArg₂ (· + ·) (ha r hr) (hb r hr)).trans (add_zero 0))
  zero_mem' := fun r _ => smul_zero r
  smul_mem' := fun c {a} ha r hr =>
    (smul_comm r c a).trans ((congrArg (c • ·) (ha r hr)).trans (smul_zero c))

/-- Specification that the accumulated generator list `extra` halts `augmentStep` and yields
an explicit finite presentation and compatible embeddings of a maximal common submodule `K`. -/
def ExtraProducesMaximal {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) (P_N P₁ P₂ : FinPresentation R)
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R)
    (hA₁ : MatrixValid P_N P₁ A₁) (hA₂ : MatrixValid P_N P₂ A₂)
    (extra : List (Fin (P₁.numGens + P₂.numGens) → R)) : Prop :=
  augmentStep ops (List.ofFn (graphVecs A₁ A₂) ++ extra ++ ambientRels P₁ P₂)
    (leftFactorGens P₁.numGens P₂.numGens)
    (rightFactorGens P₁.numGens P₂.numGens) = none ∧
  ∃ (hJ : MatrixValid P_N (buildPresentation ops P_N P₁ P₂ A₁ A₂ extra)
      (inclMatrixN P_N.numGens extra.length))
    (hB₁ : MatrixValid (buildPresentation ops P_N P₁ P₂ A₁ A₂ extra) P₁
      (projMatrix1 P_N P₁ P₂ A₁ A₂ extra))
    (hB₂ : MatrixValid (buildPresentation ops P_N P₁ P₂ A₁ A₂ extra) P₂
      (projMatrix2 P_N P₁ P₂ A₁ A₂ extra)),
    Function.Injective (matrixInducedMap P_N _ _ hJ) ∧
    (matrixInducedMap _ P₁ _ hB₁).comp (matrixInducedMap P_N _ _ hJ) =
      matrixInducedMap P_N P₁ A₁ hA₁ ∧
    (matrixInducedMap _ P₂ _ hB₂).comp (matrixInducedMap P_N _ _ hJ) =
      matrixInducedMap P_N P₂ A₂ hA₂ ∧
    IsMaximalCommonSubmodule (matrixInducedMap _ P₁ _ hB₁) (matrixInducedMap _ P₂ _ hB₂)

/-- Complete algorithmic and algebraic resolution of MO 327592. -/
theorem main :
    (∀ {R W : Type} [CommRing R] [IsNoetherianRing R]
      [AddCommGroup W] [Module R W] [Module.Finite R W]
      (X' Y Z : Submodule R W),
      X' ⊓ Y = ⊥ → X' ⊓ Z = ⊥ →
      let V := W ⧸ X'
      let Y₀ := Y.map X'.mkQ
      let Z₀ := Z.map X'.mkQ
      (¬ IsMaximalDisjoint X' Y Z ↔
        ∃ P ∈ associatedPrimes R V,
          Y₀.colon (primeTorsion (V := V) P : Set V) ≤ P ∧
          Z₀.colon (primeTorsion (V := V) P : Set V) ≤ P) ∧
      (∀ P ∈ associatedPrimes R V,
        Y₀.colon (primeTorsion (V := V) P : Set V) ≤ P →
        Z₀.colon (primeTorsion (V := V) P : Set V) ≤ P →
        ∀ S : Finset V, Submodule.span R (S : Set V) = primeTorsion P →
          ∃ v : V, (v ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, v = a + b) ∧
            ∀ w : W, X'.mkQ w = v →
              X' < X' ⊔ Submodule.span R {w} ∧
              (X' ⊔ Submodule.span R {w}) ⊓ Y = ⊥ ∧
              (X' ⊔ Submodule.span R {w}) ⊓ Z = ⊥)) ∧
    (∀ {R : Type} [CommRing R] [IsNoetherianRing R]
      (ops : EffectiveNoetherian R) (P_N P₁ P₂ : FinPresentation R)
      (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
      (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R)
      (hA₁ : MatrixValid P_N P₁ A₁) (hA₂ : MatrixValid P_N P₂ A₂),
      Function.Injective (matrixInducedMap P_N P₁ A₁ hA₁) →
      Function.Injective (matrixInducedMap P_N P₂ A₂ hA₂) →
      ∃ steps : ℕ,
        ExtraProducesMaximal ops P_N P₁ P₂ A₁ A₂ hA₁ hA₂
          (iterateExtra ops P_N P₁ P₂ A₁ A₂ steps [])) ∧
    (∀ (d : ℕ) (k : Type) [Field k], IsNoetherianRing (MvPolynomial (Fin d) k)) ∧
    (∃ (N M₁ M₂ : Type) (_ : AddCommGroup N) (_ : Module (Polynomial ℚ) N)
      (_ : Module.Finite (Polynomial ℚ) N)
      (_ : AddCommGroup M₁) (_ : Module (Polynomial ℚ) M₁)
      (_ : Module.Finite (Polynomial ℚ) M₁)
      (_ : AddCommGroup M₂) (_ : Module (Polynomial ℚ) M₂)
      (_ : Module.Finite (Polynomial ℚ) M₂)
      (ι₁ : N →ₗ[Polynomial ℚ] M₁) (ι₂ : N →ₗ[Polynomial ℚ] M₂),
      Nontrivial (M₁ ⧸ LinearMap.range ι₁) ∧
      Nonempty ((M₁ ⧸ LinearMap.range ι₁) ≃ₗ[Polynomial ℚ] (M₂ ⧸ LinearMap.range ι₂)) ∧
      IsMaximalCommonSubmodule ι₁ ι₂) := by
  sorry

end OMA.S_mo_327592
