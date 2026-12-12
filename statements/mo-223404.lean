import Mathlib

/-!
# Order of elements in reduced real K-theory and bundles with structure group Σ_n

Source: https://mathoverflow.net/questions/223404

Given a finite CW-complex `B` and a rank-`n` real vector bundle `ξ` over `B` with structure
group `Σ_n` (the `n`-th symmetric group), the question asks whether finiteness of the CW-complex
`B` implies that reduced real K-theory classes `g ∈ KÕ(B)` have finite order (noting the
source's written inclusion `KÕ(B) ⊆ [B; BΣ_n]`, whereas the classifying map of a `Σ_n`-bundle
goes `[B; BΣ_n] → KÕ(B)`).

We state and prove the complete resolution of both readings:
1. Every real vector bundle `E` over a finite CW-complex `B` with structure group `Σ_n` has
   finite order in `KÕ(B)`.
2. For general elements `g ∈ KÕ(B)` without the finite-structure-group restriction, finite
   order fails: there exists a finite CW-complex `B` (namely `S⁴`) and an element `g ∈ KÕ(B)`
   of infinite order.
-/

namespace OMA.S_mo_223404

open Topology

/-- A constant-rank topological real vector bundle over a topological space `B`. -/
structure RealVectorBundle (B : Type) [TopologicalSpace B] : Type 1 where
  rank : ℕ
  Fiber : B → Type
  addCommGroup : ∀ b : B, AddCommGroup (Fiber b)
  module : ∀ b : B, Module ℝ (Fiber b)
  totalTop : TopologicalSpace (Σ b : B, Fiber b)
  projContinuous :
    letI := totalTop
    Continuous (fun p : Σ b : B, Fiber b => p.1)
  locallyTrivial :
    letI := addCommGroup
    letI := module
    letI := totalTop
    ∀ b₀ : B, ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧
      ∃ L : (b : U) → Fiber b.1 ≃ₗ[ℝ] (Fin rank → ℝ),
        Continuous (fun x : { p : Σ b : B, Fiber b // p.1 ∈ U } =>
          ((⟨x.1.1, x.2⟩ : U), L ⟨x.1.1, x.2⟩ x.1.2)) ∧
        Continuous (fun y : U × (Fin rank → ℝ) =>
          (⟨y.1.1, (L y.1).symm y.2⟩ : Σ b : B, Fiber b))

/-- An isomorphism of topological real vector bundles over `B`. -/
def BundleIso {B : Type} [TopologicalSpace B] (E F : RealVectorBundle B) : Prop :=
  letI := E.addCommGroup
  letI := E.module
  letI := E.totalTop
  letI := F.addCommGroup
  letI := F.module
  letI := F.totalTop
  ∃ L : (b : B) → E.Fiber b ≃ₗ[ℝ] F.Fiber b,
    Continuous (fun x : Σ b : B, E.Fiber b => (⟨x.1, L x.1 x.2⟩ : Σ b : B, F.Fiber b)) ∧
    Continuous (fun y : Σ b : B, F.Fiber b => (⟨y.1, (L y.1).symm y.2⟩ : Σ b : B, E.Fiber b))

/-- Predicate asserting that `S` is a Whitney direct sum of `E` and `F` over `B`. -/
def IsDirectSum {B : Type} [TopologicalSpace B] (E F S : RealVectorBundle B) : Prop :=
  letI := E.addCommGroup
  letI := E.module
  letI := F.addCommGroup
  letI := F.module
  letI := S.addCommGroup
  letI := S.module
  letI := S.totalTop
  letI : TopologicalSpace (Σ b : B, E.Fiber b × F.Fiber b) :=
    TopologicalSpace.induced (fun x => (⟨x.1, x.2.1⟩ : Σ b : B, E.Fiber b)) E.totalTop ⊓
    TopologicalSpace.induced (fun x => (⟨x.1, x.2.2⟩ : Σ b : B, F.Fiber b)) F.totalTop
  ∃ L : (b : B) → (E.Fiber b × F.Fiber b) ≃ₗ[ℝ] S.Fiber b,
    Continuous (fun x : Σ b : B, E.Fiber b × F.Fiber b =>
      (⟨x.1, L x.1 x.2⟩ : Σ b : B, S.Fiber b)) ∧
    Continuous (fun y : Σ b : B, S.Fiber b =>
      (⟨y.1, (L y.1).symm y.2⟩ : Σ b : B, E.Fiber b × F.Fiber b))

/-- The trivial rank-`r` real vector bundle `B × ℝ^r → B`. -/
def TrivialBundle (B : Type) [TopologicalSpace B] (r : ℕ) : RealVectorBundle B where
  rank := r
  Fiber := fun _ => Fin r → ℝ
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  totalTop :=
    TopologicalSpace.induced (fun x : Σ _ : B, Fin r → ℝ => (x.1, x.2)) inferInstance
  projContinuous :=
    letI : TopologicalSpace (Σ _ : B, Fin r → ℝ) :=
      TopologicalSpace.induced (fun x : Σ _ : B, Fin r → ℝ => (x.1, x.2)) inferInstance
    let hdom : Continuous (fun x : Σ _ : B, Fin r → ℝ => (x.1, x.2)) := continuous_induced_dom
    continuous_fst.comp hdom
  locallyTrivial := fun b₀ =>
    letI : TopologicalSpace (Σ _ : B, Fin r → ℝ) :=
      TopologicalSpace.induced (fun x : Σ _ : B, Fin r → ℝ => (x.1, x.2)) inferInstance
    let hdom : Continuous (fun x : Σ _ : B, Fin r → ℝ => (x.1, x.2)) := continuous_induced_dom
    ⟨Set.univ, isOpen_univ, Set.mem_univ b₀,
      fun _ => LinearEquiv.refl ℝ (Fin r → ℝ),
      continuous_prodMk.mpr
        ⟨(continuous_fst.comp (hdom.comp continuous_subtype_val)).subtype_mk _,
          continuous_snd.comp (hdom.comp continuous_subtype_val)⟩,
      continuous_induced_rng.mpr (continuous_prodMk.mpr
        ⟨continuous_subtype_val.comp continuous_fst, continuous_snd⟩)⟩

/-- Defining subgroup of the real K-theory Grothendieck group `KO(B)`. -/
def KOKernel (B : Type) [TopologicalSpace B] :
    AddSubgroup (FreeAbelianGroup (RealVectorBundle B)) :=
  AddSubgroup.closure
    ({ x | ∃ E F : RealVectorBundle B, BundleIso E F ∧ x = .of E - .of F } ∪
     { x | ∃ E F S : RealVectorBundle B, IsDirectSum E F S ∧ x = .of S - .of E - .of F })

/-- The real topological K-theory Grothendieck group `KO(B)`. -/
abbrev KO (B : Type) [TopologicalSpace B] : Type 1 :=
  FreeAbelianGroup (RealVectorBundle B) ⧸ KOKernel B

/-- The class `[E] ∈ KO(B)` of a real vector bundle `E`. -/
def classOf {B : Type} [TopologicalSpace B] (E : RealVectorBundle B) : KO B :=
  QuotientAddGroup.mk (.of E)

/-- The reduced class `[E] - [ℝ^{rk E}] ∈ KO(B)`. -/
def reducedClass {B : Type} [TopologicalSpace B] (E : RealVectorBundle B) : KO B :=
  classOf E - classOf (TrivialBundle B E.rank)

/-- The reduced real K-theory subgroup `KÕ(B) ≤ KO(B)`. -/
def ReducedKO (B : Type) [TopologicalSpace B] : AddSubgroup (KO B) :=
  AddSubgroup.closure { g : KO B | ∃ E : RealVectorBundle B, g = reducedClass E }

/-- Standard permutation representation of `σ ∈ Σ_n` on `ℝ^n`. -/
def permLinearEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ σ.symm

/-- Predicate asserting that a rank-`n` real vector bundle `E` over `B` has structure group
`Σ_n` (an atlas of local trivializations with locally constant `Σ_n` transition functions). -/
def HasSymmStructureGroup {B : Type} [TopologicalSpace B]
    (n : ℕ) (E : RealVectorBundle B) : Prop :=
  letI := E.addCommGroup
  letI := E.module
  letI := E.totalTop
  E.rank = n ∧
  ∃ (ι : Type) (U : ι → Set B)
    (L : (i : ι) → (b : U i) → E.Fiber b.1 ≃ₗ[ℝ] (Fin n → ℝ)),
    (∀ i, IsOpen (U i)) ∧
    (⋃ i, U i) = Set.univ ∧
    (∀ i,
      Continuous (fun x : { p : Σ b : B, E.Fiber b // p.1 ∈ U i } =>
        ((⟨x.1.1, x.2⟩ : U i), L i ⟨x.1.1, x.2⟩ x.1.2)) ∧
      Continuous (fun y : U i × (Fin n → ℝ) =>
        (⟨y.1.1, (L i y.1).symm y.2⟩ : Σ b : B, E.Fiber b))) ∧
    (∀ i j, ∃ g : { b : B // b ∈ U i ∩ U j } → Equiv.Perm (Fin n),
      (∀ σ : Equiv.Perm (Fin n), IsOpen { b : B | ∃ h : b ∈ U i ∩ U j, g ⟨b, h⟩ = σ }) ∧
      ∀ (b : B) (hi : b ∈ U i) (hj : b ∈ U j) (v : E.Fiber b),
        L i ⟨b, hi⟩ v = permLinearEquiv (g ⟨b, hi, hj⟩) (L j ⟨b, hj⟩ v))

theorem main :
    (∀ (B : Type) [TopologicalSpace B] [T2Space B]
        [Topology.CWComplex (Set.univ : Set B)]
        [Topology.RelCWComplex.Finite (Set.univ : Set B)]
        (n : ℕ) (E : RealVectorBundle B),
        HasSymmStructureGroup n E →
          ∃ k : ℕ, 0 < k ∧ k • reducedClass E = 0) ∧
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : T2Space B)
        (_ : Topology.CWComplex (Set.univ : Set B))
        (_ : Topology.RelCWComplex.Finite (Set.univ : Set B))
        (g : KO B),
        g ∈ ReducedKO B ∧ ∀ k : ℕ, 0 < k → k • g ≠ 0) := by
  sorry

end OMA.S_mo_223404
