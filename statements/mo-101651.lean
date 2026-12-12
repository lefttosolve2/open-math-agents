import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Choosing a principal deletion for a singular irreducible M-matrix
Source: https://mathoverflow.net/questions/101651
Credit: @siddsg7

Use the standard positive-null-vector characterization of a singular
irreducible M-matrix. The off-diagonal entries are nonpositive and
every nonempty proper set has a negative edge leaving it. A positive
right null vector exists, but the score needs no such vector as input.

A solution after deletion of row and column i is written with a zero
inserted at i. Only equations j ≠ i are imposed, exactly as in the
reduced system. Allow all solvable right-hand sides, including zero.

Let A be M plus the all-ones matrix. One factorization suffices for
all indices. Form v = A⁻¹b and u = A⁻¹1. The eligible indices are
exactly the global minimizers of v_i/u_i, including all ties.
-/

namespace OMA.S_mo_101651
open Matrix Finset
variable {n : ℕ}

def SingularIrreducibleM (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i ≠ j → M i j ≤ 0) ∧
  (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
    ∃ i ∈ S, ∃ j ∉ S, M i j < 0) ∧
  ∃ z : Fin n → ℝ, (∀ i, 0 < z i) ∧ M *ᵥ z = 0

def eligible (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) : Prop :=
  ∃ x : Fin n → ℝ, x i = 0 ∧ (∀ j, j ≠ i → (M *ᵥ x) j = b j) ∧ ∀ j, 0 ≤ x j

def updated (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M + Matrix.of fun _ _ => 1

noncomputable def score (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((updated M)⁻¹ *ᵥ b) i / ((updated M)⁻¹ *ᵥ (fun _ => 1)) i

def Claim : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
    SingularIrreducibleM M → (∃ x, M *ᵥ x = b) →
    (updated M).det ≠ 0 ∧
    (∀ i, 0 < ((updated M)⁻¹ *ᵥ (fun _ => 1)) i) ∧
    (∃ i, eligible M b i) ∧
    ∀ i, eligible M b i ↔ ∀ j, score M b i ≤ score M b j

theorem main : Claim := by
  sorry

end OMA.S_mo_101651
