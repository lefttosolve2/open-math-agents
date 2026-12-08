import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Homotopy.Equiv

/-!
# MathOverflow 489722: Extending gauge transformations with respect to connections

Given a smooth compact connected manifold `M` (even of dimension `6`), a smooth principal
`SU(n)`-bundle `P` over `M`, a closed compact nonempty subset `D ⊆ M` (even with `M \ D`
having the homotopy type of a finite 2-dimensional CW complex), two smooth connections
`nabla1` and `nabla2` on `P` (even both flat outside an open neighborhood of `D`), and a
smooth gauge transformation `g` defined on an open neighborhood `U_g` of the closure `closure U`
of an open neighborhood `U` of `D` such that `g^* nabla1 = nabla2` on `U`, must there exist a
global smooth gauge transformation `gbar` on `M` and an open neighborhood `W ⊆ U` of `D` such
that `gbar^* nabla1 = nabla2` on `W`?

Reference: https://mathoverflow.net/questions/489722
-/

open scoped Manifold

namespace OMA.S_mo_489722

/-- Space of `n × n` complex matrices with the standard product normed structure. -/
abbrev MatC (n : ℕ) : Type := Fin n → Fin n → ℂ

/-- Matrix multiplication on `MatC n`. -/
def matMul {n : ℕ} (A B : MatC n) : MatC n :=
  fun i j => ∑ k : Fin n, A i k * B k j

/-- Conjugate transpose on `MatC n`. -/
def matConjT {n : ℕ} (A : MatC n) : MatC n :=
  fun i j => star (A j i)

/-- Identity matrix in `MatC n`. -/
def matOne (n : ℕ) : MatC n :=
  fun i j => if i = j then 1 else 0

/-- Membership in the special unitary group `SU(n)`. -/
def IsSU (n : ℕ) (A : MatC n) : Prop :=
  matMul (matConjT A) A = matOne n ∧
    matMul A (matConjT A) = matOne n ∧
    (Matrix.of A).det = 1

/-- Membership in the Lie algebra `su(n)` of traceless skew-Hermitian matrices. -/
def IsLieSU (n : ℕ) (X : MatC n) : Prop :=
  matConjT X + X = 0 ∧ (Matrix.of X).trace = 0

/-- Local representation of a manifold `1`-form in a chart `e`. -/
noncomputable def localForm {E H M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ} (omega : (x : M) → TangentSpace I x →L[ℝ] MatC n)
    (e : OpenPartialHomeomorph M H) (y : E) : E →L[ℝ] MatC n :=
  (omega (e.symm (I.symm y))).comp
    (mfderiv (𝓘(ℝ, E)) I (fun z => e.symm (I.symm z)) y)

/-- A smooth principal `SU(n)`-bundle over `M` presented by an open cover and cocycle. -/
structure PrincipalSUBundle {E H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] (n : ℕ) where
  ι : Type
  openSet : ι → Set M
  isOpen_openSet : ∀ i, IsOpen (openSet i)
  cover : ∀ x : M, ∃ i, x ∈ openSet i
  trans : ι → ι → M → MatC n
  trans_mem : ∀ i j x, x ∈ openSet i → x ∈ openSet j → IsSU n (trans i j x)
  trans_smooth : ∀ i j,
    ContMDiffOn I (𝓘(ℝ, MatC n)) (⊤ : ℕ∞) (trans i j) (openSet i ∩ openSet j)
  trans_diag : ∀ i x, x ∈ openSet i → trans i i x = matOne n
  trans_cocycle : ∀ i j k x,
    x ∈ openSet i → x ∈ openSet j → x ∈ openSet k →
      matMul (trans i j x) (trans j k x) = trans i k x

/-- A smooth connection on a principal `SU(n)`-bundle `P`, given by compatible local
`su(n)`-valued `1`-forms `A_i` transforming as `A_j = g_{ij}⁻¹ A_i g_{ij} + g_{ij}⁻¹ d g_{ij}`. -/
structure SUConnection {E H M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
    (P : PrincipalSUBundle I M n) where
  form : P.ι → (x : M) → TangentSpace I x →L[ℝ] MatC n
  form_mem : ∀ i x v, x ∈ P.openSet i → IsLieSU n (form i x v)
  form_smooth : ∀ i (e : OpenPartialHomeomorph M H), e ∈ atlas H M →
    ContDiffOn ℝ (⊤ : ℕ∞) (localForm I (form i) e)
      ((e.extend I).target ∩ (e.extend I).symm ⁻¹' P.openSet i)
  form_trans : ∀ i j x v, x ∈ P.openSet i → x ∈ P.openSet j →
    form j x v =
      matMul (matMul (matConjT (P.trans i j x)) (form i x v)) (P.trans i j x) +
        matMul (matConjT (P.trans i j x))
          (mfderiv I (𝓘(ℝ, MatC n)) (P.trans i j) x v)

/-- Flatness of a connection `nabla` on a subset `S ⊆ M`: the local curvature `2`-form
`dA + A ∧ A` vanishes at every point of `S` in every atlas chart. -/
def IsFlatOn {E H M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
    {P : PrincipalSUBundle I M n} (nabla : SUConnection P) (S : Set M) : Prop :=
  ∀ i (e : OpenPartialHomeomorph M H), e ∈ atlas H M →
    ∀ y : E, y ∈ (e.extend I).target → e.symm (I.symm y) ∈ P.openSet i →
      e.symm (I.symm y) ∈ S → ∀ v w : E,
        let α := localForm I (nabla.form i) e
        fderiv ℝ α y v w - fderiv ℝ α y w v +
          (matMul (α y v) (α y w) - matMul (α y w) (α y v)) = 0

/-- A smooth gauge transformation of `P` defined on a subset `U ⊆ M`. -/
structure GaugeTrans {E H M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
    (P : PrincipalSUBundle I M n) (U : Set M) where
  map : P.ι → M → MatC n
  map_mem : ∀ i x, x ∈ P.openSet i → x ∈ U → IsSU n (map i x)
  map_smooth : ∀ i,
    ContMDiffOn I (𝓘(ℝ, MatC n)) (⊤ : ℕ∞) (map i) (P.openSet i ∩ U)
  map_trans : ∀ i j x, x ∈ P.openSet i → x ∈ P.openSet j → x ∈ U →
    map j x = matMul (matMul (matConjT (P.trans i j x)) (map i x)) (P.trans i j x)

/-- Condition `g^* nabla1 = nabla2` on a subset `S ⊆ M`. -/
def ConjugatesOn {E H M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
    {P : PrincipalSUBundle I M n} {U : Set M}
    (g : GaugeTrans P U) (nabla1 nabla2 : SUConnection P) (S : Set M) : Prop :=
  ∀ i x v, x ∈ P.openSet i → x ∈ S →
    matMul (matMul (matConjT (g.map i x)) (nabla1.form i x v)) (g.map i x) +
      matMul (matConjT (g.map i x)) (mfderiv I (𝓘(ℝ, MatC n)) (g.map i) x v) =
      nabla2.form i x v

/-- Generating relation for attaching `k1` closed `1`-cells to `Fin k0`. -/
def skel1Rel (k0 k1 : ℕ) (att1 : Fin k1 → Bool → Fin k0) :
    (Fin k0 ⊕ (Fin k1 × Set.Icc (0 : ℝ) 1)) →
    (Fin k0 ⊕ (Fin k1 × Set.Icc (0 : ℝ) 1)) → Prop
  | Sum.inr (j, t), Sum.inl p =>
      (t.1 = 0 ∧ p = att1 j false) ∨ (t.1 = 1 ∧ p = att1 j true)
  | _, _ => False

/-- The `1`-skeleton obtained by attaching `k1` `1`-cells to `Fin k0`. -/
abbrev Skel1 (k0 k1 : ℕ) (att1 : Fin k1 → Bool → Fin k0) : Type :=
  Quot (skel1Rel k0 k1 att1)

/-- Generating relation for attaching `k2` closed `2`-disks to a `1`-skeleton. -/
def skel2Rel {X1 : Type} (k2 : ℕ)
    (att2 : Fin k2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → X1) :
    (X1 ⊕ (Fin k2 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) →
    (X1 ⊕ (Fin k2 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) → Prop
  | Sum.inr (j, z), Sum.inl p =>
      ∃ hz : z.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, p = att2 j ⟨z.1, hz⟩
  | _, _ => False

/-- A finite `2`-dimensional CW complex built from `k0` `0`-cells, `k1` `1`-cells,
and `k2` `2`-cells. -/
structure Fin2CW where
  k0 : ℕ
  k1 : ℕ
  att1 : Fin k1 → Bool → Fin k0
  k2 : ℕ
  att2 : Fin k2 →
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Skel1 k0 k1 att1
  att2_cont : ∀ j, Continuous (att2 j)

/-- A topological space has the homotopy type of a finite `2`-dimensional CW complex. -/
def HasFin2CWType (X : Type) [TopologicalSpace X] : Prop :=
  ∃ C : Fin2CW,
    Nonempty (ContinuousMap.HomotopyEquiv X (Quot (skel2Rel C.k2 C.att2)))

/-- MathOverflow 489722: even on a smooth compact connected `6`-manifold `M` with `M \ D`
homotopy equivalent to a finite `2`-dimensional CW complex and both connections `nabla1`,
`nabla2` flat outside an open neighborhood of `D`, must every local smooth gauge equivalence
`g` on an open neighborhood of `closure U` possess a globally extendable replacement `gbar`
conjugating `nabla1` to `nabla2` on some open neighborhood `W ⊆ U` of `D`? -/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [SecondCountableTopology M] [ConnectedSpace M]
      [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
      (n : ℕ), 1 ≤ n → Module.finrank ℝ E = 6 →
      ∀ (P : PrincipalSUBundle I M n)
        (D U U_g O : Set M),
        IsClosed D → IsCompact D → D.Nonempty →
        IsOpen U → D ⊆ U →
        IsOpen U_g → closure U ⊆ U_g →
        IsOpen O → D ⊆ O →
        HasFin2CWType (↥(Dᶜ)) →
        ∀ (nabla1 nabla2 : SUConnection P),
          IsFlatOn nabla1 Oᶜ → IsFlatOn nabla2 Oᶜ →
          ∀ (g : GaugeTrans P U_g),
            ConjugatesOn g nabla1 nabla2 U →
            ∃ (gbar : GaugeTrans P Set.univ) (W : Set M),
              IsOpen W ∧ D ⊆ W ∧ W ⊆ U ∧ ConjugatesOn gbar nabla1 nabla2 W := by
  sorry

end OMA.S_mo_489722
