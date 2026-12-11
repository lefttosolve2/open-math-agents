import Mathlib.Algebra.Exact.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UnitInterval

/-!
# Does every exact six-term sequence arise as the K-theory of a locally compact pair?

Source: https://mathoverflow.net/questions/56267

Given six countable abelian groups `G, H, I, J, K, L` and six group homomorphisms forming a
cyclic six-term sequence `G → H → I → J → K → L → G` that is exact at all six entries, asks
whether there exists a second-countable locally compact Hausdorff space `X` with a closed
subspace `A` whose six-term exact sequence in complex topological / `C_0` `K`-theory
`K_0(X, A) → K_0(X) → K_0(A) → K_1(X, A) → K_1(X) → K_1(A) → K_0(X, A)` (with relative groups
`K_i(X, A) = K_i(C_0(X \ A, ℂ))`, functorial maps induced by `0 → C_0(X \ A) → C_0(X) → C_0(A) → 0`,
and standard exponential and index connecting homomorphisms) is isomorphic to it.
-/

namespace OMA.S_mo_56267

noncomputable section

/-- Continuous `n × n` complex matrix-valued functions on the one-point compactification `Y⁺`,
identifying `C(Y⁺, M_n(ℂ))` with `M_n(C_0(Y, ℂ)⁺)`. -/
abbrev MatMap (Y : Type) [TopologicalSpace Y] (n : ℕ) : Type :=
  C(OnePoint Y, Matrix (Fin n) (Fin n) ℂ)

/-- Block-diagonal direct sum of an `n × n` and an `m × m` complex matrix. -/
def blockMat {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (N : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (n + m)) (Fin (n + m)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 N)

/-- Reindexing of square complex matrices along an equality of sizes. -/
def castMat {n m : ℕ} (h : n = m)
    (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.reindex (finCongr h) (finCongr h) M

/-- A self-adjoint idempotent (orthogonal projection) in `M_n(ℂ)`. -/
def IsProjMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  M * M = M ∧ M.conjTranspose = M

/-- A unitary matrix in `M_n(ℂ)`. -/
def IsUnitMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  M * M.conjTranspose = 1 ∧ M.conjTranspose * M = 1

/-- Homotopy of projections in `C(Y⁺, M_n(ℂ))`. -/
def ProjHomotopic {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (p q : OnePoint Y → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ F : C(unitInterval × OnePoint Y, Matrix (Fin n) (Fin n) ℂ),
    (∀ t y, IsProjMat (F (t, y))) ∧
    (∀ y, F (0, y) = p y) ∧ (∀ y, F (1, y) = q y)

/-- Homotopy of unitaries in `C(Y⁺, M_n(ℂ))` normalized to `1` at `∞`. -/
def UnitHomotopic {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (u v : OnePoint Y → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ F : C(unitInterval × OnePoint Y, Matrix (Fin n) (Fin n) ℂ),
    (∀ t y, IsUnitMat (F (t, y))) ∧ (∀ t, F (t, OnePoint.infty) = 1) ∧
    (∀ y, F (0, y) = u y) ∧ (∀ y, F (1, y) = v y)

/-- Projections over `C_0(Y, ℂ)⁺` of arbitrary matrix size. -/
abbrev ProjObj (Y : Type) [TopologicalSpace Y] : Type :=
  Σ n : ℕ, { p : MatMap Y n // ∀ y, IsProjMat (p y) }

/-- Unitaries over `C_0(Y, ℂ)⁺` normalized to `1` at `∞`, of arbitrary matrix size. -/
abbrev UnitObj (Y : Type) [TopologicalSpace Y] : Type :=
  Σ n : ℕ, { u : MatMap Y n // (∀ y, IsUnitMat (u y)) ∧ u OnePoint.infty = 1 }

/-- Stable homotopy equivalence of projections over `C_0(Y, ℂ)⁺`. -/
def ProjEquiv {Y : Type} [TopologicalSpace Y] (a b : ProjObj Y) : Prop :=
  ∃ (k₁ k₂ : ℕ) (h : a.1 + k₁ = b.1 + k₂),
    ProjHomotopic
      (fun y => castMat h (blockMat (a.2.1 y) (0 : Matrix (Fin k₁) (Fin k₁) ℂ)))
      (fun y => blockMat (b.2.1 y) (0 : Matrix (Fin k₂) (Fin k₂) ℂ))

/-- Stable homotopy equivalence of normalized unitaries over `C_0(Y, ℂ)⁺`. -/
def UnitEquiv {Y : Type} [TopologicalSpace Y] (a b : UnitObj Y) : Prop :=
  ∃ (k₁ k₂ : ℕ) (h : a.1 + k₁ = b.1 + k₂),
    UnitHomotopic
      (fun y => castMat h (blockMat (a.2.1 y) (1 : Matrix (Fin k₁) (Fin k₁) ℂ)))
      (fun y => blockMat (b.2.1 y) (1 : Matrix (Fin k₂) (Fin k₂) ℂ))

/-- Relations defining the Grothendieck group `K_0(C_0(Y, ℂ)⁺)`. -/
def k0Subgroup (Y : Type) [TopologicalSpace Y] :
    AddSubgroup (FreeAbelianGroup (ProjObj Y)) :=
  AddSubgroup.closure
    ({ z | ∃ a b : ProjObj Y, ProjEquiv a b ∧
        z = FreeAbelianGroup.of a - FreeAbelianGroup.of b } ∪
     { z | ∃ a b c : ProjObj Y,
        (∃ h : a.1 + b.1 = c.1, ∀ y, c.2.1 y = castMat h (blockMat (a.2.1 y) (b.2.1 y))) ∧
        z = FreeAbelianGroup.of c - FreeAbelianGroup.of a - FreeAbelianGroup.of b })

/-- Unreduced group `K_0(C_0(Y, ℂ)⁺)` and canonical class map from `ProjObj Y`. -/
abbrev K0Plus (Y : Type) [TopologicalSpace Y] : Type :=
  FreeAbelianGroup (ProjObj Y) ⧸ k0Subgroup Y

def k0PlusMk {Y : Type} [TopologicalSpace Y] (a : ProjObj Y) : K0Plus Y :=
  QuotientAddGroup.mk (FreeAbelianGroup.of a)

/-- Reduced group `K_0(Y) = K_0(C_0(Y, ℂ)) = ker(s_* : K_0(C_0(Y, ℂ)⁺) → K_0(ℂ))`. -/
def k0BaseMap (Y : Type) [TopologicalSpace Y] :
    FreeAbelianGroup (ProjObj Y) →+ FreeAbelianGroup (ProjObj Empty) :=
  FreeAbelianGroup.map fun a : ProjObj Y =>
    ⟨a.1, ContinuousMap.const (OnePoint Empty) (a.2.1 OnePoint.infty),
      fun _ => a.2.2 OnePoint.infty⟩

def k0AugSubgroup (Y : Type) [TopologicalSpace Y] : AddSubgroup (K0Plus Y) :=
  (QuotientAddGroup.map (k0Subgroup Y) (k0Subgroup Empty) (k0BaseMap Y)
    ((AddSubgroup.closure_le _).mpr fun _ hz =>
      Or.elim hz
        (fun ⟨_, _, ⟨k₁, k₂, h, F, hF, h0, h1⟩, hz'⟩ =>
          hz'.symm ▸ AddSubgroup.subset_closure (Set.mem_union_left _
            ⟨_, _, ⟨k₁, k₂, h,
              ⟨fun p => F (p.1, OnePoint.infty),
                F.continuous.comp (continuous_fst.prodMk continuous_const)⟩,
              fun t _ => hF t OnePoint.infty,
              fun _ => h0 OnePoint.infty, fun _ => h1 OnePoint.infty⟩,
            map_sub (k0BaseMap Y) _ _⟩))
        (fun ⟨_, _, _, ⟨h, hc⟩, hz'⟩ =>
          hz'.symm ▸ AddSubgroup.subset_closure (Set.mem_union_right _
            ⟨_, _, _, ⟨h, fun _ => hc OnePoint.infty⟩,
              (map_sub (k0BaseMap Y) _ _).trans
                (congrArg (· - _) (map_sub (k0BaseMap Y) _ _))⟩)))).ker

abbrev K0 (Y : Type) [TopologicalSpace Y] : Type := k0AugSubgroup Y

/-- Relations defining `K_1(Y) = K_1(C_0(Y, ℂ)) = U_∞⁺(C_0(Y, ℂ)) / U_∞⁺(C_0(Y, ℂ))_0`. -/
def k1Subgroup (Y : Type) [TopologicalSpace Y] :
    AddSubgroup (FreeAbelianGroup (UnitObj Y)) :=
  AddSubgroup.closure
    ({ z | ∃ a b : UnitObj Y, UnitEquiv a b ∧
        z = FreeAbelianGroup.of a - FreeAbelianGroup.of b } ∪
     { z | ∃ a b c : UnitObj Y,
        (∃ h : a.1 + b.1 = c.1, ∀ y, c.2.1 y = castMat h (blockMat (a.2.1 y) (b.2.1 y))) ∧
        z = FreeAbelianGroup.of c - FreeAbelianGroup.of a - FreeAbelianGroup.of b })

abbrev K1 (Y : Type) [TopologicalSpace Y] : Type :=
  FreeAbelianGroup (UnitObj Y) ⧸ k1Subgroup Y

def k1Mk {Y : Type} [TopologicalSpace Y] (a : UnitObj Y) : K1 Y :=
  QuotientAddGroup.mk (FreeAbelianGroup.of a)

/-- Open complement `X \ A`, pointed inclusion `A⁺ → X⁺`, and pointed collapse `X⁺ → (X \ A)⁺`. -/
abbrev OpenCompl {X : Type} (A : Set X) : Type := { x : X // x ∉ A }

def inclOnePoint {X : Type} (A : Set X) : OnePoint A → OnePoint X :=
  OnePoint.rec OnePoint.infty (fun a => (a.1 : OnePoint X))

def collapseOnePoint {X : Type} (A : Set X) : OnePoint X → OnePoint (OpenCompl A) :=
  OnePoint.rec OnePoint.infty
    (fun x => @dite _ (x ∉ A) (Classical.propDecidable _)
      (fun hx => ((⟨x, hx⟩ : OpenCompl A) : OnePoint (OpenCompl A)))
      (fun _ => OnePoint.infty))

/-- Functoriality on `K_0` and `K_1` along a pointed continuous map `φ : Y₁⁺ → Y₂⁺`. -/
def IsK0Pull {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (φ : OnePoint Y₁ → OnePoint Y₂) (f : K0 Y₂ →+ K0 Y₁) : Prop :=
  ∃ F : K0Plus Y₂ →+ K0Plus Y₁,
    (∀ x : K0 Y₂, (f x).1 = F x.1) ∧
    ∀ (a : ProjObj Y₂) (ha : Continuous (a.2.1 ∘ φ)),
      F (k0PlusMk a) = k0PlusMk ⟨a.1, ⟨a.2.1 ∘ φ, ha⟩, fun y => a.2.2 (φ y)⟩

def IsK1Pull {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (φ : OnePoint Y₁ → OnePoint Y₂) (f : K1 Y₂ →+ K1 Y₁) : Prop :=
  ∀ (a : UnitObj Y₂) (ha : Continuous (a.2.1 ∘ φ))
    (h0 : a.2.1 (φ OnePoint.infty) = 1),
    f (k1Mk a) = k1Mk ⟨a.1, ⟨a.2.1 ∘ φ, ha⟩, fun y => a.2.2.1 (φ y), h0⟩

/-- Standard exponential connecting map `δ_0 : K_0(A) → K_1(X, A)` via self-adjoint lifts. -/
def IsExpConnecting {X : Type} [TopologicalSpace X] (A : Set X)
    (d₀ : K0 A →+ K1 (OpenCompl A)) : Prop :=
  ∃ D : K0Plus A →+ K1 (OpenCompl A),
    (∀ x : K0 A, d₀ x = D x.1) ∧
    ∀ (p : ProjObj A) (g : MatMap (OpenCompl A) p.1)
      (hg : ∀ y, IsUnitMat (g y)) (hg0 : g OnePoint.infty = 1) (a : MatMap X p.1),
      (∀ z, (a z).conjTranspose = a z) →
      (∀ w : OnePoint A, a (inclOnePoint A w) = p.2.1 w) →
      (∀ z : OnePoint X, g (collapseOnePoint A z) =
        NormedSpace.exp (((2 * Real.pi : ℝ) * Complex.I) • a z)) →
      D (k0PlusMk p) = -k1Mk ⟨p.1, g, hg, hg0⟩

/-- Standard index connecting map `δ_1 : K_1(A) → K_0(X, A)` via unitary lifts of `diag(u, u*)`. -/
def IsIndexConnecting {X : Type} [TopologicalSpace X] (A : Set X)
    (d₁ : K1 A →+ K0 (OpenCompl A)) : Prop :=
  ∀ (u : UnitObj A) (p : MatMap (OpenCompl A) (u.1 + u.1))
    (hp : ∀ y, IsProjMat (p y))
    (he : ∀ _ : OnePoint (OpenCompl A),
      IsProjMat (blockMat (1 : Matrix (Fin u.1) (Fin u.1) ℂ)
        (0 : Matrix (Fin u.1) (Fin u.1) ℂ)))
    (v : MatMap X (u.1 + u.1)),
    (∀ z, IsUnitMat (v z)) → v OnePoint.infty = 1 →
    (∀ w : OnePoint A, v (inclOnePoint A w) = blockMat (u.2.1 w) (u.2.1 w).conjTranspose) →
    (∀ z : OnePoint X, p (collapseOnePoint A z) =
      v z * blockMat (1 : Matrix (Fin u.1) (Fin u.1) ℂ) (0 : Matrix (Fin u.1) (Fin u.1) ℂ) *
        (v z).conjTranspose) →
    (d₁ (k1Mk u)).1 = k0PlusMk ⟨u.1 + u.1, p, hp⟩ -
      k0PlusMk ⟨u.1 + u.1, ContinuousMap.const _
        (blockMat (1 : Matrix (Fin u.1) (Fin u.1) ℂ)
          (0 : Matrix (Fin u.1) (Fin u.1) ℂ)), he⟩

/-- Exactness at all six vertices of a cyclic diagram `G → H → I → J → K → L → G`. -/
def IsExactSixTerm {G H I J K L : Type}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup I]
    [AddCommGroup J] [AddCommGroup K] [AddCommGroup L]
    (fGH : G →+ H) (fHI : H →+ I) (fIJ : I →+ J)
    (fJK : J →+ K) (fKL : K →+ L) (fLG : L →+ G) : Prop :=
  Function.Exact fGH fHI ∧ Function.Exact fHI fIJ ∧ Function.Exact fIJ fJK ∧
  Function.Exact fJK fKL ∧ Function.Exact fKL fLG ∧ Function.Exact fLG fGH

/-- Realization of a six-term sequence as the `K`-theory sequence of a pair `(X, A)`. -/
def RealizesSixTerm (X : Type) [TopologicalSpace X] (A : Set X)
    {G H I J K L : Type}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup I]
    [AddCommGroup J] [AddCommGroup K] [AddCommGroup L]
    (fGH : G →+ H) (fHI : H →+ I) (fIJ : I →+ J)
    (fJK : J →+ K) (fKL : K →+ L) (fLG : L →+ G) : Prop :=
  ∃ (j₀ : K0 (OpenCompl A) →+ K0 X) (q₀ : K0 X →+ K0 A) (d₀ : K0 A →+ K1 (OpenCompl A))
    (j₁ : K1 (OpenCompl A) →+ K1 X) (q₁ : K1 X →+ K1 A) (d₁ : K1 A →+ K0 (OpenCompl A))
    (eG : K0 (OpenCompl A) ≃+ G) (eH : K0 X ≃+ H) (eI : K0 A ≃+ I)
    (eJ : K1 (OpenCompl A) ≃+ J) (eK : K1 X ≃+ K) (eL : K1 A ≃+ L),
    IsK0Pull (collapseOnePoint A) j₀ ∧ IsK0Pull (inclOnePoint A) q₀ ∧ IsExpConnecting A d₀ ∧
    IsK1Pull (collapseOnePoint A) j₁ ∧ IsK1Pull (inclOnePoint A) q₁ ∧ IsIndexConnecting A d₁ ∧
    (∀ x, eH (j₀ x) = fGH (eG x)) ∧ (∀ x, eI (q₀ x) = fHI (eH x)) ∧
    (∀ x, eJ (d₀ x) = fIJ (eI x)) ∧ (∀ x, eK (j₁ x) = fJK (eJ x)) ∧
    (∀ x, eL (q₁ x) = fKL (eK x)) ∧ (∀ x, eG (d₁ x) = fLG (eL x))

/-- Does every exact six-term sequence of countable abelian groups arise as the `K`-theory
six-term sequence of a second-countable locally compact Hausdorff space `X` and closed `A ⊆ X`? -/
theorem main :
    ∀ (G H I J K L : Type)
      [AddCommGroup G] [AddCommGroup H] [AddCommGroup I]
      [AddCommGroup J] [AddCommGroup K] [AddCommGroup L]
      [Countable G] [Countable H] [Countable I]
      [Countable J] [Countable K] [Countable L]
      (fGH : G →+ H) (fHI : H →+ I) (fIJ : I →+ J)
      (fJK : J →+ K) (fKL : K →+ L) (fLG : L →+ G),
      IsExactSixTerm fGH fHI fIJ fJK fKL fLG →
      ∃ (X : Type) (_ : TopologicalSpace X),
        ∃ (_ : LocallyCompactSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
          (A : Set X),
          IsClosed A ∧ RealizesSixTerm X A fGH fHI fIJ fJK fKL fLG := by
  sorry

end

end OMA.S_mo_56267
