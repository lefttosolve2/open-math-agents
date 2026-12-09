/-
Problem: mo-275979
Title: Sections of forgetful projections between flag manifolds
Source: https://mathoverflow.net/questions/275979
-/

import Mathlib

namespace OMA.S_mo_275979

/-- A real `n × n` matrix is the orthogonal projection onto a `k`-dimensional
subspace of `ℝ^n` iff it is symmetric, idempotent, and has rank `k`. -/
def IsSubspaceProj (n k : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.transpose = P ∧ P * P = P ∧
    Module.finrank ℝ (LinearMap.range P.mulVecLin) = k

/-- The real flag manifold `F(S)` in `ℝ^n`, topologized as the subspace of
nested tuples of orthogonal projection matrices of ranks `k ∈ S`. -/
abbrev FlagManifold (n : ℕ) (S : Finset ℕ) : Type :=
  { P : S → Matrix (Fin n) (Fin n) ℝ //
    (∀ k : S, IsSubspaceProj n k.1 (P k)) ∧
    (∀ j k : S, j.1 ≤ k.1 → P k * P j = P j) }

/-- The forgetful projection `F(B) → F(A)` for `A ⊆ B`. -/
def forgetProj {n : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) :
    FlagManifold n B → FlagManifold n A :=
  fun F =>
    ⟨fun k => F.1 ⟨k.1, hAB k.2⟩,
      ⟨fun k => F.2.1 ⟨k.1, hAB k.2⟩,
       fun j k hjk => F.2.2 ⟨j.1, hAB j.2⟩ ⟨k.1, hAB k.2⟩ hjk⟩⟩

/-- A continuous section of the forgetful projection `F(B) → F(A)`. -/
def IsContinuousSection {n : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B)
    (s : FlagManifold n A → FlagManifold n B) : Prop :=
  Continuous s ∧ ∀ F, forgetProj hAB (s F) = F

/-- A Steiner triple system `S(2, 3, n)` on `Fin n`: a collection of 3-element
subsets such that every pair of distinct points lies in a unique block. -/
def IsSteinerTripleSystem (n : ℕ) (blocks : Set (Finset (Fin n))) : Prop :=
  (∀ B ∈ blocks, B.card = 3) ∧
  (∀ i j : Fin n, i ≠ j → ∃! B, B ∈ blocks ∧ i ∈ B ∧ j ∈ B)

/-- A Steiner triple system `S(2, 3, n)` is induced by a continuous section of
`F(2, 3, n) → F(2, n)` if there is a basis of `ℝ^n` in which the section sends
every coordinate 2-plane `span {b i, b j}` to the coordinate 3-plane spanned by
the unique block `B` containing `i` and `j`. -/
def InducedByFlagSection (n : ℕ) (blocks : Set (Finset (Fin n))) : Prop :=
  ∃ (h : ({2, n} : Finset ℕ) ⊆ {2, 3, n})
    (s : FlagManifold n {2, n} → FlagManifold n {2, 3, n})
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)),
    IsContinuousSection h s ∧
    ∀ (F : FlagManifold n {2, n}) (B : Finset (Fin n)) (i j : Fin n),
      B ∈ blocks → i ∈ B → j ∈ B → i ≠ j →
      (∀ h2 : (2 : ℕ) ∈ ({2, n} : Finset ℕ),
        LinearMap.range (F.1 ⟨2, h2⟩).mulVecLin =
          Submodule.span ℝ ({b i, b j} : Set (Fin n → ℝ))) →
      ∀ h3 : (3 : ℕ) ∈ ({2, 3, n} : Finset ℕ),
        LinearMap.range ((s F).1 ⟨3, h3⟩).mulVecLin =
          Submodule.span ℝ (b '' (B : Set (Fin n)))

/-- A flag `F ∈ F(S)` is a coordinate flag with respect to a basis `b` of `ℝ^n`
if each of its subspaces is spanned by a subset of the basis vectors. -/
def IsCoordFlag {n : ℕ} {S : Finset ℕ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (F : FlagManifold n S) : Prop :=
  ∀ k : S, ∃ I : Finset (Fin n),
    LinearMap.range (F.1 k).mulVecLin =
      Submodule.span ℝ (b '' (I : Set (Fin n)))

/-- A section `s : F(A) → F(B)` has a discrete version on coordinate axes if
there exists a basis of `ℝ^n` in which `s` sends coordinate flags to coordinate
flags. -/
def HasDiscreteVersion {n : ℕ} {A B : Finset ℕ}
    (s : FlagManifold n A → FlagManifold n B) : Prop :=
  ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ),
    ∀ F : FlagManifold n A, IsCoordFlag b F → IsCoordFlag b (s F)

/-- Q1: Is every Steiner triple system `S(2, 3, n)` induced by a continuous
section of `F(2, 3, n) → F(2, n)`? -/
def Q1 : Prop :=
  ∀ (n : ℕ) (blocks : Set (Finset (Fin n))),
    3 ≤ n → IsSteinerTripleSystem n blocks → InducedByFlagSection n blocks

/-- Q2: Does every continuous section of a forgetful projection between real
flag manifolds admit coordinates in which it maps coordinate subspaces to
coordinate subspaces? -/
def Q2 : Prop :=
  ∀ (n : ℕ) (A B : Finset ℕ) (hAB : A ⊆ B)
    (s : FlagManifold n A → FlagManifold n B),
    A.Nonempty → n ∈ A → (∀ k ∈ B, 1 ≤ k ∧ k ≤ n) →
    IsContinuousSection hAB s → HasDiscreteVersion s

/-- Both Q1 and Q2 of MO 275979 have negative answers. -/
theorem main : ¬ Q1 ∧ ¬ Q2 := by
  sorry

end OMA.S_mo_275979
