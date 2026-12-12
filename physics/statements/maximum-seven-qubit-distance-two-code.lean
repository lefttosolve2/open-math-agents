import Mathlib

/-!
Formal statement of the physics problem maximum-seven-qubit-distance-two-code: What is the maximum rank of P on (C^2)^{⊗ 7} with P* = P = P^2 and P A_j P = c_{j,A} P for all j and A ∈ {X,Y,Z}?
https://lefttosolve.com/physics/p/maximum-seven-qubit-distance-two-code
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* The state space is `Matrix Basis Basis ℂ` with `Basis = Fin 7 → Fin 2`
  (`H = (C^2)^{⊗ 7}` in the computational basis).
* The single-qubit matrices are the problem's `X = !![0,1,1,0]`, `Y = !![0,-i,i,0]`,
  `Z = !![1,0,0,-1]` on `Fin 2`; `A_j` is `⨂` with `A` on qubit `j` and the identity elsewhere
  (`singleOp j A`).
* `P` is an orthogonal projector: `Pᴴ = P`, `P * P = P`.
* A code detects every error on at most one qubit if for each `j` and `A ∈ {X,Y,Z}` there is
  `c : ℂ` with `P * A_j * P = c • P` (`DetectsOneQubit P`).
* The question: the maximum rank of such `P` (an integer in `{24, 25, 26}` by the known bounds).
-/

namespace OMA.Physics.maximum_seven_qubit_distance_two_code

open scoped BigOperators ComplexOrder
open Matrix

/-- The computational basis of the seven-qubit Hilbert space. -/
abbrev Basis := Fin 7 → Fin 2

/-- The single-qubit Pauli matrices `X, Y, Z` (as `Fin 3 → Matrix (Fin 2) (Fin 2) ℂ`). -/
def pauli (A : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match A with
  | 0 => Matrix.of fun i j => if i = j then 0 else 1
  | 1 => Matrix.of fun i j => if i = j then 0 else if i = 0 then -Complex.I else Complex.I
  | _ => Matrix.of fun i j => if i = j then if i = 0 then 1 else -1 else 0

/-- The operator `A_j`: `A` on qubit `j`, the identity on the other six qubits. -/
noncomputable def singleOp (j : Fin 7) (A : Fin 3) : Matrix Basis Basis ℂ :=
  fun s t => pauli A (s j) (t j) * ∏ i ∈ (Finset.univ : Finset (Fin 7)).erase j,
    (if s i = t i then (1 : ℂ) else 0)

/-- `P` is an orthogonal projector. -/
def IsProjector (P : Matrix Basis Basis ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P

/-- The code detects every error acting on at most one qubit. -/
def DetectsOneQubit (P : Matrix Basis Basis ℂ) : Prop :=
  ∀ (j : Fin 7) (A : Fin 3), ∃ c : ℂ, P * singleOp j A * P = c • P

/-- The maximum rank of a code projector (as a natural number). -/
noncomputable def maxRank : ℕ :=
  sSup {r : ℕ | ∃ P : Matrix Basis Basis ℂ, IsProjector P ∧ DetectsOneQubit P ∧ P.rank = r}

/-- The question: is the maximum rank 24, 25 or 26? -/
theorem main : maxRank = 24 ∨ maxRank = 25 ∨ maxRank = 26 := by
  sorry

end OMA.Physics.maximum_seven_qubit_distance_two_code
