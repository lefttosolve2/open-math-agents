import Mathlib

/-!
# MathOverflow 112368: Containment of an element in an operator system cone

Source: https://mathoverflow.net/questions/112368

Let `V ⊂ B(H)` be a real subspace of Hermitian operators on a finite-dimensional complex
Hilbert space `H ≅ ℂ^n` containing `1`. Let `{X_i, Y_j}` (`1 ≤ i ≤ r`, `1 ≤ j ≤ d`) be a
basis of `V` with Hilbert-Schmidt dual basis `{X̃_i, Ỹ_j}` in `V`, and suppose
`1 ∉ span_ℝ {Y_j}`. Let `C` be the cone of `r`-tuples `Z = {Z_i}` for which there exist
`{K_j}` satisfying `∑ i, X_i ⊗ Z_i + ∑ j, Y_j ⊗ K_j ≥ 0`.

This formalization characterizes the exact condition `{X̃_iᵀ} ∈ C` in terms of:
1. completely positive maps `Ψ : M_n(ℂ) → M_n(ℂ)` with `V_ℂ^⊥ ⊆ ker Ψ` and `Ψ|_{U_ℂ} = id`,
2. dual completely positive maps `E : M_n(ℂ) → V_ℂ` preserving Hilbert-Schmidt inner
   products with `U_ℂ = span_ℂ {X̃_i}`,
3. finite Kraus representations `Ψ(A) = ∑ t, B_t A B_t*`,
4. the exact `C*`-subalgebra characterization in the `d = 0` case (`{X̃_iᵀ} ∈ C ↔ V_ℂ` is a
   unital `*-subalgebra` of `M_n(ℂ)`), and
5. sufficiency of an intermediate unital `*-subalgebra` `U_ℂ ≤ A ≤ V_ℂ` for general `d`,
   strict non-necessity of such an intermediate `*-subalgebra` for `d > 0`, and existence
   of failure instances with `d > 0`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace OMA.S_mo_112368

/-- A finite-dimensional Hermitian subspace `V ⊆ M_n(ℂ)` containing `1`, equipped with a
split basis `{X_i, Y_j}` and its Hilbert-Schmidt dual basis `{X̃_i, Ỹ_j}` in `V`, such that
`1 ∉ span_ℝ {Y_j}`. -/
structure OperatorSystemSetup (n r d : ℕ) where
  X : Fin r → Matrix (Fin n) (Fin n) ℂ
  Y : Fin d → Matrix (Fin n) (Fin n) ℂ
  Xtilde : Fin r → Matrix (Fin n) (Fin n) ℂ
  Ytilde : Fin d → Matrix (Fin n) (Fin n) ℂ
  X_herm : ∀ i, (X i).IsHermitian
  Y_herm : ∀ j, (Y j).IsHermitian
  Xtilde_herm : ∀ i, (Xtilde i).IsHermitian
  Ytilde_herm : ∀ j, (Ytilde j).IsHermitian
  one_mem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈
    Submodule.span ℝ (Set.range X ∪ Set.range Y)
  Xtilde_mem : ∀ i, Xtilde i ∈ Submodule.span ℝ (Set.range X ∪ Set.range Y)
  Ytilde_mem : ∀ j, Ytilde j ∈ Submodule.span ℝ (Set.range X ∪ Set.range Y)
  trace_XX : ∀ i i', (X i * Xtilde i').trace = if i = i' then 1 else 0
  trace_YY : ∀ j j', (Y j * Ytilde j').trace = if j = j' then 1 else 0
  trace_XY : ∀ i j, (X i * Ytilde j).trace = 0
  trace_YX : ∀ j i, (Y j * Xtilde i).trace = 0
  one_not_mem_Y : (1 : Matrix (Fin n) (Fin n) ℂ) ∉ Submodule.span ℝ (Set.range Y)

/-- The complexified operator system `V_ℂ = span_ℂ {X_i, Y_j} ⊆ M_n(ℂ)`. -/
def VComplex {n r d : ℕ} (S : OperatorSystemSetup n r d) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Submodule.span ℂ (Set.range S.X ∪ Set.range S.Y)

/-- The complexified dual subspace `U_ℂ = span_ℂ {X̃_i} = W_ℂ^⊥ ∩ V_ℂ ⊆ M_n(ℂ)`. -/
def UComplex {n r d : ℕ} (S : OperatorSystemSetup n r d) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Submodule.span ℂ (Set.range S.Xtilde)

/-- Hilbert-Schmidt orthogonality of a matrix `A` to a complex subspace `W ⊆ M_n(ℂ)`. -/
def HSOrth {n : ℕ} (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ B ∈ W, (B.conjTranspose * A).trace = 0

/-- Containment of an `r`-tuple `Z` in the cone `C` defined by
`∃ K, ∑ i, X_i ⊗ Z_i + ∑ j, Y_j ⊗ K_j ≥ 0`. -/
def InCone {n r d : ℕ}
    (X : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (Y : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (Z : Fin r → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ K : Fin d → Matrix (Fin n) (Fin n) ℂ,
    (∑ i : Fin r, Matrix.kroneckerMap (· * ·) (X i) (Z i) +
      ∑ j : Fin d, Matrix.kroneckerMap (· * ·) (Y j) (K j)).PosSemidef

/-- Standard definition of complete positivity for a complex linear map
`Φ : M_n(ℂ) → M_n(ℂ)`: every matrix amplification `id_{M_k} ⊗ Φ` preserves
positive semidefiniteness. -/
def IsCompletelyPositive {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ),
    M.PosSemidef →
    (Matrix.of fun p q : Fin k × Fin n =>
      Φ (Matrix.of fun a b => M (p.1, a) (q.1, b)) p.2 q.2).PosSemidef

/-- A complex subspace `W ⊆ M_n(ℂ)` is a unital `*-subalgebra` if it contains `1` and is
closed under conjugate transpose and matrix multiplication. -/
def IsStarSubalgebra {n : ℕ} (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  (1 : Matrix (Fin n) (Fin n) ℂ) ∈ W ∧
  (∀ A ∈ W, A.conjTranspose ∈ W) ∧
  (∀ A ∈ W, ∀ B ∈ W, A * B ∈ W)

/-- Complete characterization of when `{X̃_iᵀ} ∈ C` in MathOverflow 112368:
1. Exact CP-map criterion: `∃` CP `Ψ` with `V_ℂ^⊥ ⊆ ker Ψ` and `Ψ|_{U_ℂ} = id`.
2. Exact dual CP-retraction criterion: `∃` CP `E : M_n(ℂ) → V_ℂ` with `P_{U_ℂ} ∘ E = P_{U_ℂ}`.
3. Exact Kraus-operator criterion.
4. Exact `d = 0` algebraic characterization: `{X̃_iᵀ} ∈ C ↔ V_ℂ` is a unital `*-subalgebra`.
5. General-`d` algebraic comparison: an intermediate unital `*-subalgebra` `U_ℂ ≤ A ≤ V_ℂ`
   is always sufficient, is NOT necessary when `d > 0`, and failure instances exist for
   `d > 0` as well. -/
theorem main :
    (∀ (n r d : ℕ) (S : OperatorSystemSetup n r d),
      InCone S.X S.Y (fun i => (S.Xtilde i).transpose) ↔
        ∃ Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
          IsCompletelyPositive Ψ ∧
          (∀ A, HSOrth (VComplex S) A → Ψ A = 0) ∧
          (∀ u ∈ UComplex S, Ψ u = u)) ∧
    (∀ (n r d : ℕ) (S : OperatorSystemSetup n r d),
      InCone S.X S.Y (fun i => (S.Xtilde i).transpose) ↔
        ∃ E : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
          IsCompletelyPositive E ∧
          (∀ A, E A ∈ VComplex S) ∧
          (∀ A, ∀ u ∈ UComplex S,
            (u.conjTranspose * E A).trace = (u.conjTranspose * A).trace)) ∧
    (∀ (n r d : ℕ) (S : OperatorSystemSetup n r d),
      InCone S.X S.Y (fun i => (S.Xtilde i).transpose) ↔
        ∃ (m : ℕ) (B : Fin m → Matrix (Fin n) (Fin n) ℂ),
          (∀ A, HSOrth (VComplex S) A →
            ∑ t : Fin m, B t * A * (B t).conjTranspose = 0) ∧
          (∀ u ∈ UComplex S,
            ∑ t : Fin m, B t * u * (B t).conjTranspose = u)) ∧
    (∀ (n r : ℕ) (S : OperatorSystemSetup n r 0),
      InCone S.X S.Y (fun i => (S.Xtilde i).transpose) ↔
        IsStarSubalgebra (VComplex S)) ∧
    (∀ (n r d : ℕ) (S : OperatorSystemSetup n r d),
      (∃ A : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
        IsStarSubalgebra A ∧ UComplex S ≤ A ∧ A ≤ VComplex S) →
      InCone S.X S.Y (fun i => (S.Xtilde i).transpose)) ∧
    (∃ (n r d : ℕ) (S : OperatorSystemSetup n r d),
      0 < d ∧
      InCone S.X S.Y (fun i => (S.Xtilde i).transpose) ∧
      ¬ ∃ A : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
        IsStarSubalgebra A ∧ UComplex S ≤ A ∧ A ≤ VComplex S) ∧
    (∃ (n r d : ℕ) (S : OperatorSystemSetup n r d),
      0 < d ∧
      ¬ InCone S.X S.Y (fun i => (S.Xtilde i).transpose)) := by
  sorry

end OMA.S_mo_112368
