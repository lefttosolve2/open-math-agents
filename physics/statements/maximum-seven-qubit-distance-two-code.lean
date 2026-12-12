import Mathlib

/-!
Formal statement of the physics problem maximum-seven-qubit-distance-two-code:
Maximum dimension of a seven-qubit distance-two code
https://lefttosolve.com/physics/p/maximum-seven-qubit-distance-two-code

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim formalised here is the existence half at the top of the known range: there is an orthogonal
projector `P` on `(ℂ²)^{⊗7}` of rank 26 satisfying all 21 scalar compression equations
`P A_j P = c_{j,A} P`, `A ∈ {X,Y,Z}`, `j = 1..7`. The problem's known bounds leave 24, 25 and 26 possible;
a proof of `main` settles the maximum at 26, and a refutation bounds it below.

Conventions (from the problem's statement): `X = [[0,1],[1,0]]`, `Y = [[0,-i],[i,0]]`, `Z = [[1,0],[0,-1]]`;
`A_j` acts as `A` on qubit `j` and as the identity on the other six qubits; `P* = P = P²`; the scalars
`c_{j,A} ∈ ℂ` are unrestricted.
-/

namespace OMA.Physics.maximum_seven_qubit_distance_two_code

open scoped BigOperators Matrix
open Complex

/-- The computational product basis of `(ℂ²)^{⊗7}`. -/
abbrev Q7 := Fin 7 → Bool

/-- Operators on `(ℂ²)^{⊗7}`. -/
abbrev Op := Matrix Q7 Q7 ℂ

/-- The three non-identity Pauli matrices, indexed by `0,1,2` for `X,Y,Z`. -/
noncomputable def pauli3 : Fin 3 → Matrix Bool Bool ℂ
  | 0 => fun i j => if i = !j then 1 else 0
  | 1 => fun i j => if i = !j then (if i then -I else I) else 0
  | 2 => fun i j => if i = j then (if i then -1 else 1) else 0

/-- `A_j`: the operator acting as the Pauli `A` on qubit `j` and as the identity on the other six qubits. -/
noncomputable def Aj (j : Fin 7) (A : Fin 3) : Op :=
  fun i i' =>
    ∏ k : Fin 7, if k = j then pauli3 A (i k) (i' k) else (if i k = i' k then 1 else 0)

/-- `P` is an orthogonal projector: `P* = P = P²`. -/
def IsProjector (P : Op) : Prop := P.IsHermitian ∧ P * P = P

/-- **The problem.** There is an orthogonal projector on `(ℂ²)^{⊗7}` of rank 26 all of whose 21 scalar
compressions `P A_j P` are proportional to `P`. -/
theorem main :
    ∃ P : Op, IsProjector P ∧ P.rank = 26 ∧
      ∀ (j : Fin 7) (A : Fin 3), ∃ c : ℂ, P * Aj j A * P = c • P := by
  sorry

end OMA.Physics.maximum_seven_qubit_distance_two_code
