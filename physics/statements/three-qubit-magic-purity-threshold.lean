import Mathlib

/-!
Formal statement of the physics problem three-qubit-magic-purity-threshold:
Sharp Purity Threshold for Three-Qubit Stabilizer States
https://lefttosolve.com/physics/p/three-qubit-magic-purity-threshold

Source statement: let `H = (ℂ^2)⊗(ℂ^2)⊗(ℂ^2) ≅ ℂ^8`. Let `S_3` denote the finite set of
rank-one projectors onto pure three-qubit stabilizer states, where a pure stabilizer
state is the unique simultaneous `+1` eigenstate of three independent commuting
Hermitian Pauli operators whose generated group does not contain `-I`, and define
the stabilizer polytope `STAB_3 = conv(S_3)`. The claim: every density matrix
`ρ : M_8(ℂ)` (Hermitian, positive semidefinite, trace one) with `Tr(ρ^2) ≤ 2/15`
belongs to `STAB_3`.
-/

namespace OMA.Physics.three_qubit_magic_purity_threshold

open Matrix
open scoped Kronecker

/-- A complex matrix is positive semidefinite when it is Hermitian and every
quadratic form value `x* M x` has nonnegative real part. -/
def IsPSD (M : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  M.IsHermitian ∧ ∀ x : Fin 8 → ℂ, 0 ≤ (dotProduct (star x) (M.mulVec x)).re

/-- The one-qubit Pauli matrices, indexed by `0 = I`, `1 = X`, `2 = Y`, `3 = Z`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The identification `(Fin 2 × Fin 2) × Fin 2 ≃ Fin 8` of the tensor factors with `ℂ^8`. -/
def idx : (Fin 2 × Fin 2) × Fin 2 ≃ Fin 8 :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 2))).trans finProdFinEquiv

/-- A three-qubit Pauli operator: a tensor product of one-qubit Paulis, as a matrix
on `ℂ^8`. -/
def pauliOp (v : Fin 3 → Fin 4) : Matrix (Fin 8) (Fin 8) ℂ :=
  reindex idx idx ((pauli (v 0) ⊗ₖ pauli (v 1)) ⊗ₖ pauli (v 2))

/-- The elements of the three-qubit Pauli group up to phase: tensor products of
one-qubit Paulis, with either sign. -/
def IsPauli (M : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  ∃ v : Fin 3 → Fin 4, M = pauliOp v ∨ M = -pauliOp v

/-- Rank-one projectors onto pure three-qubit stabilizer states: the unique
simultaneous `+1` eigenstate of three independent commuting Hermitian Pauli
operators whose generated group does not contain `-I`. -/
def IsStabilizerProjector (P : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  ∃ Ps : Fin 3 → Matrix (Fin 8) (Fin 8) ℂ,
    (∀ i, IsPauli (Ps i)) ∧
      (∀ i, (Ps i).IsHermitian) ∧
      (∀ i j, Ps i * Ps j = Ps j * Ps i) ∧
      (∀ e : Fin 3 → Fin 2, ((Ps 0) ^ (e 0).val * (Ps 1) ^ (e 1).val * (Ps 2) ^ (e 2).val) = 1 → ∀ i, e i = 0) ∧
      (∀ e : Fin 3 → Fin 2, ((Ps 0) ^ (e 0).val * (Ps 1) ^ (e 1).val * (Ps 2) ^ (e 2).val) ≠ -1) ∧
      IsPSD P ∧ P * P = P ∧ P.trace = 1 ∧
      (∀ i, Ps i * P = P) ∧
      (∀ Q, IsPSD Q → Q * Q = Q → Q.trace = 1 → (∀ i, Ps i * Q = Q) → Q = P)

/-- The stabilizer polytope: the convex hull of the rank-one projectors onto pure
three-qubit stabilizer states. -/
def STAB3 : Set (Matrix (Fin 8) (Fin 8) ℂ) :=
  convexHull ℝ {P | IsStabilizerProjector P}

/-- Every three-qubit density matrix (Hermitian, positive semidefinite, trace one)
with purity `Tr(ρ^2) ≤ 2/15` belongs to the stabilizer polytope. The problem asks to
prove or disprove this. -/
def main : Prop :=
  ∀ ρ : Matrix (Fin 8) (Fin 8) ℂ,
    ρ.IsHermitian → IsPSD ρ → ρ.trace = 1 → ((ρ * ρ).trace).re ≤ 2 / 15 → ρ ∈ STAB3

end OMA.Physics.three_qubit_magic_purity_threshold
