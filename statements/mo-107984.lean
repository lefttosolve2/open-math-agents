import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Low Dimensional Spin Manifolds

Source: https://mathoverflow.net/questions/107984

Complete classification of 2- and 3-dimensional connected oriented flat spin manifolds
in Euclidean and Lorentzian signatures admitting a 1-dimensional space of parallel spinors
(for 2-dimensional complex Dirac spinors and, where real representations exist,
2-dimensional real Majorana spinors), together with verification of the two Lorentzian
examples $\mathbb{R}^{1,1}_*/\mathbb{Z}_2$ and $\mathbb{R}^{1,1}_*/\mathbb{Z}_2 \times \mathbb{R}$,
the obstruction to time-oriented or geodesically complete examples in signature $(1,1)$,
and an explicit complete time-oriented flat Lorentzian 3-manifold $\mathbb{R}^{1,2}/\mathbb{Z}$.
-/

namespace OMA.S_mo_107984

/-- Diagonal sign entries for a pseudo-Euclidean metric of signature `(p, q)`. -/
def sigSign (p q : ℕ) (i : Fin (p + q)) : ℝ :=
  if i.val < p then 1 else -1

/-- Diagonal metric matrix of signature `(p, q)`. -/
def etaMatrix (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.diagonal (sigSign p q)

/-- Standard quadratic form of signature `(p, q)` on `ℝ^{p+q}`. -/
noncomputable def sigForm (p q : ℕ) : QuadraticForm ℝ (Fin (p + q) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (sigSign p q)

/-- Membership in `SO(p, q)`. -/
def IsSO (p q : ℕ) (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) : Prop :=
  A.transpose * etaMatrix p q * A = etaMatrix p q ∧ A.det = 1

/-- Orthochronous special orthogonal group `SO^+(1, q)` (timelike index `0`). -/
def IsSOPlusFirst (q : ℕ) (A : Matrix (Fin (1 + q)) (Fin (1 + q)) ℝ) : Prop :=
  IsSO 1 q A ∧ 0 < A 0 0

/-- Orthochronous special orthogonal group `SO^+(p, 1)` (timelike index `p`). -/
def IsSOPlusLast (p : ℕ) (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) : Prop :=
  IsSO p 1 A ∧ 0 < A ⟨p, Nat.lt_succ_self p⟩ ⟨p, Nat.lt_succ_self p⟩

/-- Unit vectors `Q(v) = ±1` generating the Pin/Spin group in `Cl(p, q)`. -/
def isUnitVec (p q : ℕ) (v : Fin (p + q) → ℝ) : Prop :=
  sigForm p q v = 1 ∨ sigForm p q v = -1

/-- Product of pairs of vectors inside the Clifford algebra `Cl(p, q)`. -/
noncomputable def prodPairs (p q : ℕ) :
    List ((Fin (p + q) → ℝ) × (Fin (p + q) → ℝ)) → CliffordAlgebra (sigForm p q)
  | [] => 1
  | (u, v) :: rest =>
      CliffordAlgebra.ι (sigForm p q) u * CliffordAlgebra.ι (sigForm p q) v * prodPairs p q rest

/-- The spin group `Spin(p, q)` as even products of unit vectors in `Cl(p, q)`. -/
def IsSpin (p q : ℕ) (x : CliffordAlgebra (sigForm p q)) : Prop :=
  ∃ l : List ((Fin (p + q) → ℝ) × (Fin (p + q) → ℝ)),
    (∀ uv ∈ l, isUnitVec p q uv.1 ∧ isUnitVec p q uv.2) ∧ x = prodPairs p q l

/-- The reduced spin group `Spin^+(p, q)` of spinor norm `+1`. -/
def IsSpinPlus (p q : ℕ) (x : CliffordAlgebra (sigForm p q)) : Prop :=
  IsSpin p q x ∧ x * CliffordAlgebra.reverse x = 1

/-- The standard double-cover relation `x · ι(v) = ι(A v) · x` for `x ∈ Spin(p, q)`. -/
def CoversMatrix (p q : ℕ) (x : CliffordAlgebra (sigForm p q))
    (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) : Prop :=
  ∀ v : Fin (p + q) → ℝ,
    x * CliffordAlgebra.ι (sigForm p q) v =
      CliffordAlgebra.ι (sigForm p q) (A.mulVec v) * x

/-- A flat oriented pseudo-Riemannian spin structure of signature `(p, q)` on a space `X`,
given by an `(SO(p, q) ⋉ ℝ^{p+q})`-atlas together with a locally constant `Spin(p, q)`-cocycle
lifting the transition derivatives. -/
structure FlatSpinStructure (p q : ℕ) (X : Type) [TopologicalSpace X] where
  Idx : Type
  chart : Idx → OpenPartialHomeomorph X (Fin (p + q) → ℝ)
  cover : ∀ x : X, ∃ i : Idx, x ∈ (chart i).source
  transLin : Idx → Idx → X → Matrix (Fin (p + q)) (Fin (p + q)) ℝ
  transVec : Idx → Idx → X → (Fin (p + q) → ℝ)
  transLin_isSO : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    IsSO p q (transLin j i x)
  trans_local_affine : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (chart i).source ∩ (chart j).source ∧
      ∀ y ∈ U, chart j y = (transLin j i x).mulVec (chart i y) + transVec j i x
  spinCocycle : Idx → Idx → X → CliffordAlgebra (sigForm p q)
  spinCocycle_isSpin : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    IsSpin p q (spinCocycle j i x)
  spinCocycle_covers : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    CoversMatrix p q (spinCocycle j i x) (transLin j i x)
  spinCocycle_locally_const : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (chart i).source ∩ (chart j).source ∧
      ∀ y ∈ U, spinCocycle j i y = spinCocycle j i x
  spinCocycle_refl : ∀ i x, x ∈ (chart i).source → spinCocycle i i x = 1
  spinCocycle_comp : ∀ i j k x,
    x ∈ (chart i).source → x ∈ (chart j).source → x ∈ (chart k).source →
    spinCocycle k j x * spinCocycle j i x = spinCocycle k i x

/-- Time-orientability in signature `(1, q)` (`Spin^+(1, q)`-structure over `SO^+(1, q)`). -/
def IsTimeOrientedFirst (q : ℕ) {X : Type} [TopologicalSpace X]
    (S : FlatSpinStructure 1 q X) : Prop :=
  ∀ i j x, x ∈ (S.chart i).source → x ∈ (S.chart j).source →
    IsSOPlusFirst q (S.transLin j i x) ∧ IsSpinPlus 1 q (S.spinCocycle j i x)

/-- Time-orientability in signature `(p, 1)` (`Spin^+(p, 1)`-structure over `SO^+(p, 1)`). -/
def IsTimeOrientedLast (p : ℕ) {X : Type} [TopologicalSpace X]
    (S : FlatSpinStructure p 1 X) : Prop :=
  ∀ i j x, x ∈ (S.chart i).source → x ∈ (S.chart j).source →
    IsSOPlusLast p (S.transLin j i x) ∧ IsSpinPlus p 1 (S.spinCocycle j i x)

/-- The `K`-vector space of global parallel spinor sections (`∇ψ = 0` in flat charts)
associated to a 2-dimensional Clifford algebra representation `ρ`. -/
def parallelSpinors {p q : ℕ} {K : Type} [RCLike K] {X : Type} [TopologicalSpace X]
    (ρ : CliffordAlgebra (sigForm p q) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K)
    (S : FlatSpinStructure p q X) :
    Submodule K (S.Idx → X → Fin 2 → K) where
  carrier := { ψ |
    (∀ i x, x ∉ (S.chart i).source → ψ i x = 0) ∧
    (∀ i x, x ∈ (S.chart i).source →
      HasFDerivAt (fun u => ψ i ((S.chart i).symm u))
        (0 : (Fin (p + q) → ℝ) →L[ℝ] (Fin 2 → K)) (S.chart i x)) ∧
    (∀ i j x, x ∈ (S.chart i).source → x ∈ (S.chart j).source →
      ψ j x = (ρ (S.spinCocycle j i x)).mulVec (ψ i x)) }
  zero_mem' :=
    ⟨fun _ _ _ => rfl,
     fun i x _ => hasFDerivAt_const 0 (S.chart i x),
     fun _ _ _ _ _ => (Matrix.mulVec_zero _).symm⟩
  add_mem' := fun h1 h2 =>
    ⟨fun i x hx => (congrArg₂ (· + ·) (h1.1 i x hx) (h2.1 i x hx)).trans (add_zero 0),
     fun i x hx => add_zero (0 : (Fin (p + q) → ℝ) →L[ℝ] (Fin 2 → K)) ▸
       (h1.2.1 i x hx).add (h2.2.1 i x hx),
     fun i j x hi hj =>
       (congrArg₂ (· + ·) (h1.2.2 i j x hi hj) (h2.2.2 i j x hi hj)).trans
         (Matrix.mulVec_add _ _ _).symm⟩
  smul_mem' := fun c _ h =>
    ⟨fun i x hx => (congrArg (c • ·) (h.1 i x hx)).trans (smul_zero c),
     fun i x hx =>
       (ContinuousLinearMap.ext (fun _ => smul_zero c) :
         c • (0 : (Fin (p + q) → ℝ) →L[ℝ] (Fin 2 → K)) = 0) ▸
       (h.2.1 i x hx).const_smul c,
     fun i j x hi hj =>
       (congrArg (c • ·) (h.2.2 i j x hi hj)).trans (Matrix.mulVec_smul _ c _).symm⟩

/-- Punctured plane `ℝ^{1,1}_* = ℝ² \ {(0, 0)}`. -/
abbrev PuncturedR2 : Type := { x : Fin 2 → ℝ // x ≠ 0 }

/-- Antipodal equivalence relation `x ~ ±x` generating the `ℤ/2ℤ`-action on `ℝ^{1,1}_*`. -/
def antipodalSetoid : Setoid PuncturedR2 where
  r x y := x.val = y.val ∨ x.val = -y.val
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun e => Or.inl e.symm)
        (fun e => Or.inr (neg_eq_iff_eq_neg.mp e.symm))
      trans := fun h1 h2 => h1.elim
        (fun e1 => h2.elim (fun e2 => Or.inl (e1.trans e2)) (fun e2 => Or.inr (e1.trans e2)))
        (fun e1 => h2.elim (fun e2 => Or.inr (e1.trans (congrArg Neg.neg e2)))
          (fun e2 => Or.inl (e1.trans ((congrArg Neg.neg e2).trans (neg_neg _))))) }

/-- The 2-dimensional quotient `ℝ^{1,1}_* / ℤ₂` from the question. -/
abbrev LorentzQuot2 : Type := Quotient antipodalSetoid

/-- The 3-dimensional product `ℝ^{1,1}_* / ℤ₂ × ℝ` from the question. -/
abbrev LorentzQuot3 : Type := LorentzQuot2 × ℝ

/-- A free action of a group `G` on `ℝ^{p+q}` by oriented flat isometries in `SO(p, q) ⋉ ℝ^{p+q}`,
modeling the deck group of a geodesically complete connected flat oriented manifold. -/
structure FreeAffineAction (p q : ℕ) (G : Type) [Group G] where
  lin : G → Matrix (Fin (p + q)) (Fin (p + q)) ℝ
  vec : G → (Fin (p + q) → ℝ)
  isSO : ∀ g, IsSO p q (lin g)
  act_one : ∀ x, (lin 1).mulVec x + vec 1 = x
  act_mul : ∀ g h x,
    (lin (g * h)).mulVec x + vec (g * h) =
      (lin g).mulVec ((lin h).mulVec x + vec h) + vec g
  free : ∀ g x, (lin g).mulVec x + vec g = x → g = 1

/-- Orbit equivalence relation for a `FreeAffineAction`. -/
def orbitSetoid {p q : ℕ} {G : Type} [Group G] (A : FreeAffineAction p q G) :
    Setoid (Fin (p + q) → ℝ) where
  r x y := ∃ g : G, (A.lin g).mulVec x + A.vec g = y
  iseqv :=
    { refl := fun x => ⟨1, A.act_one x⟩
      symm := fun ⟨g, hg⟩ =>
        ⟨g⁻¹, hg ▸ (A.act_mul g⁻¹ g _).symm.trans ((congrArg (fun k =>
          (A.lin k).mulVec _ + A.vec k) (inv_mul_cancel g)).trans (A.act_one _))⟩
      trans := fun ⟨g, hg⟩ ⟨h, hh⟩ =>
        ⟨h * g, (A.act_mul h g _).trans (hg.symm ▸ hh)⟩ }

/-- The quotient space `ℝ^{p+q} / G` of a free affine isometry action. -/
abbrev OrbitSpace {p q : ℕ} {G : Type} [Group G] (A : FreeAffineAction p q G) : Type :=
  Quotient (orbitSetoid A)

/-- A `Spin(p, q)`-lift of a free affine isometry action. -/
structure SpinLift {p q : ℕ} {G : Type} [Group G] (A : FreeAffineAction p q G) where
  lift : G → CliffordAlgebra (sigForm p q)
  isSpin : ∀ g, IsSpin p q (lift g)
  covers : ∀ g, CoversMatrix p q (lift g) (A.lin g)
  map_one : lift 1 = 1
  map_mul : ∀ g h, lift (g * h) = lift g * lift h

/-- Spinors in `K²` invariant under a spin holonomy lift. -/
def fixedSpinors {p q : ℕ} {K : Type} [RCLike K] {G : Type} [Group G]
    {A : FreeAffineAction p q G}
    (ρ : CliffordAlgebra (sigForm p q) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K)
    (L : SpinLift A) : Submodule K (Fin 2 → K) where
  carrier := { v | ∀ g : G, (ρ (L.lift g)).mulVec v = v }
  zero_mem' := fun _ => Matrix.mulVec_zero _
  add_mem' := fun hv hw g => (Matrix.mulVec_add _ _ _).trans (congrArg₂ (· + ·) (hv g) (hw g))
  smul_mem' := fun c _ hv g => (Matrix.mulVec_smul _ c _).trans (congrArg (c • ·) (hv g))

/-- Complete classification answering MathOverflow 107984 across all 2- and 3-dimensional
Euclidean and Lorentzian signatures:
1. All relevant 2-dimensional real/complex Clifford spinor representations exist.
2. In 2D Euclidean signature (`(2, 0)` over `ℝ` and `ℂ`, `(0, 2)` over `ℂ`), no connected
   flat oriented spin manifold has a 1-dimensional space of parallel spinors (`dim ∈ {0, 2}`).
3. In 3D Euclidean signature (`(3, 0)` and `(0, 3)` over `ℂ`), no connected flat oriented
   spin manifold has a 1-dimensional space of parallel spinors (`dim ∈ {0, 2}`).
4. In 2D Lorentzian signature `(1, 1)`, the proposed quotient `ℝ^{1,1}_* / ℤ₂` is a valid
   connected Hausdorff second-countable flat oriented spin manifold with a 1-dimensional
   space of parallel spinors (both over `ℝ` and over `ℂ`), while no time-oriented
   (`Spin^+(1, 1)`) flat spin 2-manifold and no geodesically complete quotient `ℝ^{1,1} / G`
   has dimension 1 (`dim ∈ {0, 2}`).
5. In 3D Lorentzian signature (`(1, 2)` over `ℂ`, and `(2, 1)` over both `ℝ` and `ℂ`),
   the proposed product `ℝ^{1,1}_* / ℤ₂ × ℝ` is a valid flat oriented spin manifold with
   a 1-dimensional space of parallel spinors, AND there also exists a geodesically complete,
   connected, oriented, time-oriented flat quotient `ℝ^{1,2} / ℤ` (and `ℝ^{2,1} / ℤ`) with
   a 1-dimensional space of parallel spinors. -/
theorem main :
    (Nonempty (CliffordAlgebra (sigForm 2 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) ∧
     Nonempty (CliffordAlgebra (sigForm 2 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ∧
     Nonempty (CliffordAlgebra (sigForm 0 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ∧
     Nonempty (CliffordAlgebra (sigForm 3 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ∧
     Nonempty (CliffordAlgebra (sigForm 0 3) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ∧
     Nonempty (CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) ∧
     Nonempty (CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ∧
     Nonempty (CliffordAlgebra (sigForm 1 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ∧
     Nonempty (CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) ∧
     Nonempty (CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
        (S : FlatSpinStructure 2 0 X),
      (∀ ρ : CliffordAlgebra (sigForm 2 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
        Module.finrank ℝ (parallelSpinors ρ S) = 0 ∨
          Module.finrank ℝ (parallelSpinors ρ S) = 2) ∧
      (∀ ρ : CliffordAlgebra (sigForm 2 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        Module.finrank ℂ (parallelSpinors ρ S) = 0 ∨
          Module.finrank ℂ (parallelSpinors ρ S) = 2)) ∧
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
        (S : FlatSpinStructure 0 2 X)
        (ρ : CliffordAlgebra (sigForm 0 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      Module.finrank ℂ (parallelSpinors ρ S) = 0 ∨
        Module.finrank ℂ (parallelSpinors ρ S) = 2) ∧
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
        (S : FlatSpinStructure 3 0 X)
        (ρ : CliffordAlgebra (sigForm 3 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      Module.finrank ℂ (parallelSpinors ρ S) = 0 ∨
        Module.finrank ℂ (parallelSpinors ρ S) = 2) ∧
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
        (S : FlatSpinStructure 0 3 X)
        (ρ : CliffordAlgebra (sigForm 0 3) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      Module.finrank ℂ (parallelSpinors ρ S) = 0 ∨
        Module.finrank ℂ (parallelSpinors ρ S) = 2) ∧
    (T2Space LorentzQuot2 ∧ SecondCountableTopology LorentzQuot2 ∧ ConnectedSpace LorentzQuot2 ∧
     ∃ S : FlatSpinStructure 1 1 LorentzQuot2,
       (∀ i x, x ∈ (S.chart i).source →
         ∃ hne : S.chart i x ≠ 0, Quotient.mk antipodalSetoid ⟨S.chart i x, hne⟩ = x) ∧
       (∀ ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
         Module.finrank ℝ (parallelSpinors ρ S) = 1) ∧
       (∀ ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
         Module.finrank ℂ (parallelSpinors ρ S) = 1)) ∧
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
        (S : FlatSpinStructure 1 1 X),
      IsTimeOrientedFirst 1 S →
      (∀ ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
        Module.finrank ℝ (parallelSpinors ρ S) = 0 ∨
          Module.finrank ℝ (parallelSpinors ρ S) = 2) ∧
      (∀ ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        Module.finrank ℂ (parallelSpinors ρ S) = 0 ∨
          Module.finrank ℂ (parallelSpinors ρ S) = 2)) ∧
    (∀ (G : Type) [Group G] (A : FreeAffineAction 1 1 G) (L : SpinLift A),
      (∀ g : G, A.lin g = 1) ∧
      (∀ ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
        Module.finrank ℝ (fixedSpinors ρ L) = 0 ∨
          Module.finrank ℝ (fixedSpinors ρ L) = 2) ∧
      (∀ ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        Module.finrank ℂ (fixedSpinors ρ L) = 0 ∨
          Module.finrank ℂ (fixedSpinors ρ L) = 2)) ∧
    (T2Space LorentzQuot3 ∧ SecondCountableTopology LorentzQuot3 ∧ ConnectedSpace LorentzQuot3 ∧
     (∃ S : FlatSpinStructure 1 2 LorentzQuot3,
       (∀ i x, x ∈ (S.chart i).source →
         ∃ hne : (fun k : Fin 2 => S.chart i x k.castSucc) ≠ 0,
           (Quotient.mk antipodalSetoid ⟨fun k : Fin 2 => S.chart i x k.castSucc, hne⟩,
             S.chart i x 2) = x) ∧
       ∀ ρ : CliffordAlgebra (sigForm 1 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
         Module.finrank ℂ (parallelSpinors ρ S) = 1) ∧
     (∃ S : FlatSpinStructure 2 1 LorentzQuot3,
       (∀ i x, x ∈ (S.chart i).source →
         ∃ hne : ![S.chart i x 0, S.chart i x 2] ≠ 0,
           (Quotient.mk antipodalSetoid ⟨![S.chart i x 0, S.chart i x 2], hne⟩,
             S.chart i x 1) = x) ∧
       (∀ ρ : CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
         Module.finrank ℝ (parallelSpinors ρ S) = 1) ∧
       (∀ ρ : CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
         Module.finrank ℂ (parallelSpinors ρ S) = 1))) ∧
    ((∃ (A : FreeAffineAction 1 2 (Multiplicative ℤ)) (L : SpinLift A)
        (S : FlatSpinStructure 1 2 (OrbitSpace A)),
      T2Space (OrbitSpace A) ∧ SecondCountableTopology (OrbitSpace A) ∧
      ConnectedSpace (OrbitSpace A) ∧
      (∀ k : Multiplicative ℤ, IsSOPlusFirst 2 (A.lin k) ∧ IsSpinPlus 1 2 (L.lift k)) ∧
      IsTimeOrientedFirst 2 S ∧
      (∀ i x, x ∈ (S.chart i).source → Quotient.mk (orbitSetoid A) (S.chart i x) = x) ∧
      ∀ ρ : CliffordAlgebra (sigForm 1 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        Module.finrank ℂ (parallelSpinors ρ S) = 1 ∧
        Module.finrank ℂ (fixedSpinors ρ L) = 1) ∧
     (∃ (A : FreeAffineAction 2 1 (Multiplicative ℤ)) (L : SpinLift A)
        (S : FlatSpinStructure 2 1 (OrbitSpace A)),
      T2Space (OrbitSpace A) ∧ SecondCountableTopology (OrbitSpace A) ∧
      ConnectedSpace (OrbitSpace A) ∧
      (∀ k : Multiplicative ℤ, IsSOPlusLast 2 (A.lin k) ∧ IsSpinPlus 2 1 (L.lift k)) ∧
      IsTimeOrientedLast 2 S ∧
      (∀ i x, x ∈ (S.chart i).source → Quotient.mk (orbitSetoid A) (S.chart i x) = x) ∧
      (∀ ρ : CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
        Module.finrank ℝ (parallelSpinors ρ S) = 1 ∧
        Module.finrank ℝ (fixedSpinors ρ L) = 1) ∧
      (∀ ρ : CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        Module.finrank ℂ (parallelSpinors ρ S) = 1 ∧
        Module.finrank ℂ (fixedSpinors ρ L) = 1))) := by
  sorry

end OMA.S_mo_107984
