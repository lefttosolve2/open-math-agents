import Mathlib

/-!
# Physics problem `minimum-symmetric-qubit-code-three-errors`

Is $37$ the least number $n$ of physical qubits in a fully permutation-invariant code encoding one
logical qubit and correcting all errors on at most three qubits?

https://lefttosolve.com/physics/p/minimum-symmetric-qubit-code-three-errors

## The objects

The Hilbert space is `H_n = (C^2)^{⊗n}`, realised as functions `Fin n → Fin 2 → C` on the
computational basis, i.e. as amplitude functions `Fin n → Fin 2 → ℂ` indexed by binary strings.

* A single-qubit Pauli is `pauli s` for a symbol `s : Fin 4`, the symbols being `0 = I`, `1 = X`,
  `2 = Y`, `3 = Z` with `X |b⟩ = |1 - b⟩`, `Y |b⟩ = i (-1)^b |1 - b⟩`, `Z |b⟩ = (-1)^b |b⟩` on the
  computational basis `b : Fin 2`.
* A Pauli operator on `n` qubits is `pauliOp P` for a string `P : Fin n → Fin 4`, with matrix
  entries `∏ i, pauli (P i) (b i) (b' i)`, that is `P_1 ⊗ ⋯ ⊗ P_n`.
* Its weight `weight P` is the number of factors other than the identity; "at most six factors
  other than `I`" is `weight P ≤ 6`.
* `ip φ ψ = ∑ b, star (φ b) * ψ b` is the inner product of `H_n`.
* `PermInvariant φ` says that permuting the tensor factors does not change `φ`, that is
  `φ (b ∘ σ) = φ b` for every `σ : Equiv.Perm (Fin n)` and every binary string `b`.
* `Admissible n` says that there are orthonormal permutation-invariant vectors `c₀, c₁` whose Pauli
  compressions are scalar: for every `P` of weight at most six there is `λ : ℂ` with
  `⟨c_a, P c_b⟩ = λ δ_{ab}` for `a, b : Fin 2`, the Knill–Laflamme condition for correcting
  arbitrary errors on up to three qubits.

## The statement

`main` is `IsLeast {n | Admissible n} 37`: an admissible code exists at `n = 37`, and every `n`
admitting one satisfies `37 ≤ n`. The codewords are quantified over all complex amplitudes.

The six-factor convention is the one the problem statement fixes: the Knill–Laflamme condition is
imposed for every Pauli string with at most six factors other than the identity, and `λ` may depend
on that string. Nothing is assumed about the amplitudes of `c₀` and `c₁` beyond the conditions
listed, and no bound on `n` is built into the definition.
-/

noncomputable section

open Matrix

namespace OMA.Physics.minimum_symmetric_qubit_code_three_errors

/-- The computational basis of `(C^2)^{⊗n}`: binary strings of length `n`. -/
abbrev Basis (n : ℕ) : Type := Fin n → Fin 2

/-- The single-qubit Pauli matrices, indexed by `0 = I`, `1 = X`, `2 = Y`, `3 = Z`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- The `n`-qubit Pauli operator `P_1 ⊗ ⋯ ⊗ P_n`, by its matrix entries on binary strings. -/
def pauliOp {n : ℕ} (P : Fin n → Fin 4) : Matrix (Basis n) (Basis n) ℂ :=
  fun b b' => ∏ i, pauli (P i) (b i) (b' i)

/-- The weight of a Pauli string: the number of factors other than the identity. -/
def weight {n : ℕ} (P : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter (fun i => P i ≠ 0)).card

/-- The inner product `⟨φ, ψ⟩ = ∑ b, conj (φ b) * ψ b` of `H_n`. -/
def ip {n : ℕ} (φ ψ : Basis n → ℂ) : ℂ :=
  ∑ b, star (φ b) * ψ b

/-- `φ` is fixed by every permutation of the tensor factors of `(C^2)^{⊗n}`. -/
def PermInvariant {n : ℕ} (φ : Basis n → ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ b : Basis n, φ (b ∘ σ) = φ b

/-- The codeword `c_a`, `a : Fin 2`. -/
def codeVec {n : ℕ} (c₀ c₁ : Basis n → ℂ) (a : Fin 2) : Basis n → ℂ :=
  if a = 0 then c₀ else c₁

/-- `n` admits a fully permutation-invariant code encoding one logical qubit and correcting all
errors on at most three qubits: an orthonormal pair of permutation-invariant codewords whose Pauli
compressions are scalar for every Pauli of weight at most six (Knill–Laflamme). -/
def Admissible (n : ℕ) : Prop :=
  ∃ c₀ c₁ : Basis n → ℂ,
    PermInvariant c₀ ∧ PermInvariant c₁ ∧
      ip c₀ c₀ = 1 ∧ ip c₁ c₁ = 1 ∧ ip c₀ c₁ = 0 ∧
        ∀ P : Fin n → Fin 4, weight P ≤ 6 →
          ∃ lam : ℂ, ∀ a b : Fin 2, ip (codeVec c₀ c₁ a) ((pauliOp P).mulVec (codeVec c₀ c₁ b)) =
            lam * (if a = b then 1 else 0)

/-- `37` is the least `n` admitting such a code. -/
theorem main : IsLeast {n : ℕ | Admissible n} 37 := by
  sorry

end OMA.Physics.minimum_symmetric_qubit_code_three_errors
