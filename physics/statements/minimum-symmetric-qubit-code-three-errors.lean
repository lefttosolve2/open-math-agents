import Mathlib

/-!
Formal statement of the physics problem minimum-symmetric-qubit-code-three-errors:
Minimum length of a permutation-invariant qubit code correcting three errors
https://lefttosolve.com/physics/p/minimum-symmetric-qubit-code-three-errors

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The question: is 37 the least number `n` of physical qubits in a fully permutation-invariant code
encoding one logical qubit and correcting all errors on at most three qubits?

Conventions (from the problem's statement):
* `H_n = (ℂ²)^{⊗n}` with computational basis, indexed by binary strings `Fin n → Bool`.
* Single-qubit Paulis act by `X|b⟩ = |1-b⟩`, `Y|b⟩ = i(-1)^b |1-b⟩`, `Z|b⟩ = (-1)^b |b⟩`, `I|b⟩ = |b⟩`.
* An admissible code is the span of two orthonormal vectors `c 0, c 1`, each fixed by every permutation
  of the tensor factors.
* For every Pauli string `P` with at most six factors other than `I` (the Knill–Laflamme condition for
  correcting arbitrary errors on up to three qubits) there is `λ_P : ℂ` with
  `⟨c a, P c b⟩ = λ_P δ_{ab}`.
* The target: an admissible code exists at `n = 37`, and every admissible code has `n ≥ 37`.
-/

namespace OMA.Physics.minimum_symmetric_qubit_code_three_errors

open scoped BigOperators

/-- The `n`-qubit computational basis, indexed by binary strings. -/
abbrev Qubit (n : ℕ) := Fin n → Bool

/-- The `n`-qubit Hilbert space `(ℂ²)^{⊗n}`, as amplitudes on the computational basis. -/
abbrev State (n : ℕ) := Qubit n → ℂ

/-- The four single-qubit Pauli symbols. -/
inductive Pauli where
  | I
  | X
  | Y
  | Z
  deriving DecidableEq

/-- The basis vector that a single-qubit Pauli sends `|b⟩` to. Each is an involution. -/
def pauliOut : Pauli → Bool → Bool
  | .I, b => b
  | .X, b => !b
  | .Y, b => !b
  | .Z, b => b

/-- The scalar factor in `P|b⟩ = c |b'⟩` for a single-qubit Pauli. -/
noncomputable def pauliAmp : Pauli → Bool → ℂ
  | .I, _ => 1
  | .X, _ => 1
  | .Y, b => Complex.I * (if b then -1 else 1)
  | .Z, b => (if b then -1 else 1)

/-- A Pauli string is a choice of Pauli on each tensor factor. -/
abbrev PauliString (n : ℕ) := Fin n → Pauli

/-- The basis vector reached from `x` by the Pauli string `P`. -/
def outStr {n : ℕ} (P : PauliString n) (x : Qubit n) : Qubit n := fun i => pauliOut (P i) (x i)

/-- The scalar factor accumulated along the way, for input basis vector `x`. -/
noncomputable def ampStr {n : ℕ} (P : PauliString n) (x : Qubit n) : ℂ :=
  ∏ i, pauliAmp (P i) (x i)

/-- `outStr P` is an involution on the computational basis. -/
theorem outStr_involutive {n : ℕ} (P : PauliString n) (y : Qubit n) : outStr P (outStr P y) = y := by
  funext i
  cases h : P i with
  | I => simp only [outStr, pauliOut, h]
  | X => simp only [outStr, pauliOut, h, Bool.not_not]
  | Y => simp only [outStr, pauliOut, h, Bool.not_not]
  | Z => simp only [outStr, pauliOut, h]

/-- The action of a Pauli string on a state. Since `outStr P` permutes the basis, the image of `x`
is the unique preimage of `outStr P x`. -/
noncomputable def pauliOp {n : ℕ} (P : PauliString n) (ψ : State n) : State n :=
  fun y => ampStr P (outStr P y) * ψ (outStr P y)

/-- The weight: the number of tensor factors where `P` is not the identity. -/
def weight {n : ℕ} (P : PauliString n) : ℕ := Fintype.card { i : Fin n // P i ≠ .I }

/-- The Hermitian inner product on `H_n`. -/
noncomputable def inner {n : ℕ} (φ ψ : State n) : ℂ := ∑ x, starRingEnd ℂ (φ x) * ψ x

/-- Relabelling the tensor factors by a permutation of `Fin n`. -/
def permState {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : State n) : State n := fun x => ψ fun i => x (σ i)

/-- A code is admissible of length `n` when it is spanned by two orthonormal states, each invariant under
every permutation of the tensor factors, and it satisfies the Knill–Laflamme condition for every Pauli
string of weight at most six. -/
noncomputable def Admissible (n : ℕ) : Prop :=
  ∃ c : Fin 2 → State n,
    (∀ a σ, permState σ (c a) = c a) ∧
    (∀ a b, inner (c a) (c b) = if a = b then 1 else 0) ∧
    (∀ P : PauliString n, weight P ≤ 6 →
      ∃ lam : ℂ, ∀ a b, inner (c a) (pauliOp P (c b)) = lam * (if a = b then 1 else 0))

/-- **The problem.** `37` is the least number of physical qubits admitting a fully permutation-invariant
code that encodes one logical qubit and corrects all errors on at most three qubits: such a code exists
at `n = 37`, and every admissible code has `n ≥ 37`. -/
theorem main : Admissible 37 ∧ ∀ n : ℕ, Admissible n → 37 ≤ n := by
  sorry

end OMA.Physics.minimum_symmetric_qubit_code_three_errors
