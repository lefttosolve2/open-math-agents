import Mathlib

/-!
Formal statement of the physics problem minimum-symmetric-qubit-code-three-errors: Is 37 the least number of physical qubits in a fully permutation-invariant code encoding one logical qubit and correcting all errors on at most three qubits?
https://lefttosolve.com/physics/p/minimum-symmetric-qubit-code-three-errors
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* `H n = (Fin n → Fin 2) → ℂ` is the Hilbert space `(ℂ^2)^{⊗ n}` in the computational basis;
  the Pauli operators act on it pointwise.
* A multi-qubit Pauli `P` is a function `Fin n → Fin 4` (0 = I, 1 = X, 2 = Y, 3 = Z), acting
  entrywise; the number of non-identity factors is the number of indices with `P i ≠ 0`.
  The Knill–Laflamme condition is asked for every such `P` with at most `6` non-identity factors
  (i.e. errors on at most three qubits, each Pauli error contributing two factors).
* A code is a span of two orthonormal, permutation-fixed vectors `c0 c1 : H n`; `Invariant` says
  each is fixed by every permutation of the tensor factors (the permutation action permutes the
  tensor factors of a basis vector, i.e. permutes the coordinates of the function).
* `⟨c_a, P c_b⟩ = λ_P δ_ab` is stated as: there is `λ : ℂ` with `inner (c a) (pauli P (c b)) =
  λ * if a = b then 1 else 0` for `a b : Fin 2`.
-/

namespace OMA.Physics.minimum_symmetric_qubit_code_three_errors

open scoped BigOperators
open Finset

/-- The `n`-qubit Hilbert space in the computational basis. -/
abbrev H (n : ℕ) := (Fin n → Fin 2) → ℂ

/-- The single-qubit Pauli matrix `σ_k` for `k : Fin 4` (0 = I, 1 = X, 2 = Y, 3 = Z),
with the problem's conventions `X|b⟩ = |1-b⟩`, `Y|b⟩ = i(-1)^b|1-b⟩`, `Z|b⟩ = (-1)^b|b⟩`. -/
def pauli1 (k : Fin 4) (b b' : Fin 2) : ℂ :=
  match k with
  | 0 => if b = b' then 1 else 0
  | 1 => if b' = 1 - b then 1 else 0
  | 2 => if b' = 1 - b then Complex.I * (-1 : ℂ) ^ (b : ℕ) else 0
  | 3 => if b = b' then (-1 : ℂ) ^ (b : ℕ) else 0

/-- The multi-qubit Pauli `P` acting on a basis vector. -/
noncomputable def pauli {n : ℕ} (P : Fin n → Fin 4) (v : H n) : H n :=
  fun s => ∑ t : Fin n → Fin 2, (∏ i, pauli1 (P i) (s i) (t i)) * v t

/-- The number of factors of `P` that are not the identity. -/
def weight {n : ℕ} (P : Fin n → Fin 4) : ℕ :=
  Finset.univ.filter (fun i => P i ≠ 0) |>.card

/-- The permutation of the tensor factors given by `σ`, acting on basis vectors. -/
def permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : H n) : H n :=
  fun s => v (fun i => s (σ i))

/-- A vector is permutation-invariant when every permutation of the tensor factors fixes it. -/
def Invariant {n : ℕ} (v : H n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), permAct σ v = v

/-- The inner product of two `n`-qubit vectors. -/
noncomputable def inner {n : ℕ} (u v : H n) : ℂ := ∑ s, u s * starRingEnd ℂ (v s)

/-- An admissible code: two orthonormal, permutation-invariant vectors satisfying the
Knill–Laflamme condition for every Pauli with at most six non-identity factors. -/
def Admissible (n : ℕ) (c : Fin 2 → H n) : Prop :=
  Invariant (c 0) ∧ Invariant (c 1) ∧
  inner (c 0) (c 0) = 1 ∧ inner (c 1) (c 1) = 1 ∧ inner (c 0) (c 1) = 0 ∧
  ∀ P : Fin n → Fin 4, weight P ≤ 6 →
    ∃ lam : ℂ, ∀ a b : Fin 2, inner (c a) (pauli P (c b)) = lam * if a = b then 1 else 0

/-- The question: 37 is the least `n` (an admissible code exists at 37, and none below). -/
theorem main : (∃ c : Fin 2 → H 37, Admissible 37 c) ∧
    ∀ n : ℕ, n < 37 → ¬ ∃ c : Fin 2 → H n, Admissible n c := by
  sorry

end OMA.Physics.minimum_symmetric_qubit_code_three_errors
