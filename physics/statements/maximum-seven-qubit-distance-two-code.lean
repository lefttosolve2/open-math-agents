import Mathlib

/-!
Formal statement of the physics problem maximum-seven-qubit-distance-two-code:
Maximum dimension of a seven-qubit distance-two code
https://lefttosolve.com/physics/p/maximum-seven-qubit-distance-two-code

Work on $H = (\mathbb{C}^2)^{\otimes 7}$ with its standard inner product. For
$j \in \{1, \ldots, 7\}$ and $A \in \{X, Y, Z\}$, let $A_j$ act as $A$ on qubit $j$
and as the identity on the other six qubits. A code is the image of an orthogonal
projector $P$ on $H$ ($P^* = P = P^2$). It detects every error acting on at most
one qubit if for each $j$ and $A$ there is a scalar $c_{j,A} \in \mathbb{C}$ such
that $P A_j P = c_{j,A} P$.

What is the maximum rank of $P$ subject to these conditions? The known bounds leave
$24$, $25$, and $26$ as the possible values.

Written by @tarnhold.
-/

namespace OMA.Physics.maximum_seven_qubit_distance_two_code

open scoped Matrix

/-- The three non-identity single-qubit Pauli operators $X, Y, Z$. -/
inductive NonIdPauli : Type
  | X | Y | Z
  deriving DecidableEq

/-- Standard $2 \times 2$ complex matrices for $X, Y, Z$. -/
def pauliMatrix : NonIdPauli → Matrix (Fin 2) (Fin 2) ℂ
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

/-- The $k$-th binary digit of a computational-basis label `x : Fin (2 ^ 7)`. -/
def bit (x : Fin (2 ^ 7)) (k : Fin 7) : Fin 2 :=
  ⟨(x.val / 2 ^ k.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The single-qubit operator $A_j$ on $(\mathbb{C}^2)^{\otimes 7}$ acting as `A`
on qubit `j` and as the identity on the other six qubits. -/
def singleQubitPauli (j : Fin 7) (A : NonIdPauli) :
    Matrix (Fin (2 ^ 7)) (Fin (2 ^ 7)) ℂ :=
  Matrix.of fun x y =>
    ∏ k : Fin 7,
      if k = j then
        pauliMatrix A (bit x k) (bit y k)
      else
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (bit x k) (bit y k)

/-- An orthogonal projector $P$ on $(\mathbb{C}^2)^{\otimes 7}$ satisfies $P^* = P = P^2$. -/
def IsOrthogonalProjector (P : Matrix (Fin (2 ^ 7)) (Fin (2 ^ 7)) ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P

/-- Knill-Laflamme distance-two error-detection condition for all single-qubit
Pauli errors: for every qubit $j$ and $A \in \{X, Y, Z\}$, there exists
$c_{j,A} \in \mathbb{C}$ such that $P A_j P = c_{j,A} P$. -/
def DetectsSingleQubitErrors (P : Matrix (Fin (2 ^ 7)) (Fin (2 ^ 7)) ℂ) : Prop :=
  ∀ (j : Fin 7) (A : NonIdPauli), ∃ c : ℂ,
    P * singleQubitPauli j A * P = c • P

/-- A seven-qubit distance-two quantum code, represented by its orthogonal projector $P$. -/
def IsSevenQubitDistanceTwoCode (P : Matrix (Fin (2 ^ 7)) (Fin (2 ^ 7)) ℂ) : Prop :=
  IsOrthogonalProjector P ∧ DetectsSingleQubitErrors P

/-- The set of all ranks achievable by seven-qubit distance-two quantum codes. -/
def achievableRanks : Set ℕ :=
  {k : ℕ | ∃ P : Matrix (Fin (2 ^ 7)) (Fin (2 ^ 7)) ℂ,
    IsSevenQubitDistanceTwoCode P ∧ P.rank = k}

/-- The maximum rank of a seven-qubit distance-two quantum code.
A complete proof replaces `sorry` with the claimed exact natural number
(known to lie in $\{24, 25, 26\}$). -/
def main.answer : ℕ := sorry

/-- `main.answer` is the maximum rank of an orthogonal projector on
$(\mathbb{C}^2)^{\otimes 7}$ detecting every single-qubit error. -/
theorem main : IsGreatest achievableRanks main.answer := by
  sorry

end OMA.Physics.maximum_seven_qubit_distance_two_code
