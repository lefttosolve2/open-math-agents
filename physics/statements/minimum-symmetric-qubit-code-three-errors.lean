import Mathlib

/-!
Formal statement of the physics problem minimum-symmetric-qubit-code-three-errors: Minimum length of a permutation-invariant qubit code correcting three errors
https://lefttosolve.com/physics/p/minimum-symmetric-qubit-code-three-errors
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @theopavlove.

The source (Bond, Minář, Ozols, Safavi-Naini, Visnevskyi, Conjecture 3.1, its `t = 3` case) asks whether
`37` is the least number `n` of physical qubits in a fully permutation-invariant code that encodes one
logical qubit and corrects all errors on at most three qubits.

`H_n = (ℂ^2)^{⊗ n}` is written in the computational basis: a vector is a complex amplitude function on bit
strings `Fin n → Bool`. An admissible code is an orthonormal pair `c 0, c 1`, each fixed by every
permutation of the tensor factors, satisfying the Knill–Laflamme condition
`⟨c a, P c b⟩ = λ_P δ_{a b}` for every Pauli string `P` with at most six factors other than the identity,
i.e. for every operator supported on at most three qubits (a `Y` counts twice, as the product `X Z`).
-/

namespace OMA.Physics.minimum_symmetric_qubit_code_three_errors

/-- The state space `(ℂ^2)^{⊗ n}` of `n` qubits, in the computational basis: vectors are complex
amplitude functions on the bit strings of length `n`. -/
abbrev State (n : ℕ) := (Fin n → Bool) → ℂ

/-- The standard inner product on `n`-qubit states, conjugate-linear in the first argument. -/
def ip {n : ℕ} (ψ φ : State n) : ℂ := ∑ x, star (ψ x) * φ x

/-- The four single-qubit Pauli matrices `I`, `X`, `Y`, `Z`, as the four symbols. -/
inductive Pauli
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- The single-qubit matrix element `⟨b| P |x⟩` of a Pauli matrix:
`X|b⟩ = |1-b⟩`, `Y|b⟩ = i(-1)^b|1-b⟩` and `Z|b⟩ = (-1)^b|b⟩` for `b ∈ {0,1}`. -/
def pauliEntry : Pauli → Bool → Bool → ℂ
  | .I, false, false => 1
  | .I, true, true => 1
  | .I, _, _ => 0
  | .X, false, true => 1
  | .X, true, false => 1
  | .X, _, _ => 0
  | .Y, false, true => -Complex.I
  | .Y, true, false => Complex.I
  | .Y, _, _ => 0
  | .Z, false, false => 1
  | .Z, true, true => -1
  | .Z, _, _ => 0

/-- A Pauli operator on `n` qubits: one Pauli matrix per tensor factor. -/
abbrev PauliString (n : ℕ) := Fin n → Pauli

/-- The action of a Pauli string `P = P 0 ⊗ ⋯ ⊗ P (n-1)` on an `n`-qubit state. -/
def pauliOp {n : ℕ} (P : PauliString n) (ψ : State n) : State n :=
  fun b => ∑ x, (∏ i, pauliEntry (P i) (b i) (x i)) * ψ x

/-- The Pauli weight of a Pauli string: the number of factors other than the identity. -/
def weight {n : ℕ} (P : PauliString n) : ℕ :=
  (Finset.univ.filter (fun i => P i ≠ Pauli.I)).card

/-- Relabelling the tensor factors of an `n`-qubit state along a permutation of the qubits. -/
def permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : State n) : State n :=
  fun b => ψ (b ∘ σ)

/-- An admissible code on `n` physical qubits: an orthonormal pair of codewords, each fixed by every
permutation of the tensor factors, whose Pauli compressions are scalar on the codespace for every Pauli
operator of weight at most six, i.e. supported on at most three qubits. This is the Knill–Laflamme
condition for correcting arbitrary errors on at most three qubits. -/
def IsAdmissible {n : ℕ} (c : Fin 2 → State n) : Prop :=
  (∀ a b : Fin 2, ip (c a) (c b) = if a = b then 1 else 0) ∧
    (∀ (σ : Equiv.Perm (Fin n)) (a : Fin 2), permute σ (c a) = c a) ∧
      ∀ P : PauliString n, weight P ≤ 6 → ∃ lam : ℂ,
        ∀ a b : Fin 2, ip (c a) (pauliOp P (c b)) = lam * (if a = b then 1 else 0)

/-- Is `37` the least number `n` of physical qubits in a fully permutation-invariant code that encodes
one logical qubit and corrects all errors on at most three qubits: an admissible code exists on `37`
qubits, and every admissible code uses at least `37` qubits. -/
theorem main :
    (∃ c : Fin 2 → State 37, IsAdmissible c) ∧
      ∀ n : ℕ, (∃ c : Fin 2 → State n, IsAdmissible c) → 37 ≤ n := by
  sorry

end OMA.Physics.minimum_symmetric_qubit_code_three_errors
