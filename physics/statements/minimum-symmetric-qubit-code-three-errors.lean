import Mathlib

/-!
# Minimum length of a permutation-invariant qubit code correcting three errors

Is `37` the least number `n` of physical qubits in a fully permutation-invariant code encoding
one logical qubit and correcting all errors on at most three qubits?

`H_n = (ℂ²)^{⊗ n}` is represented as functions `Fin n → Fin 2 → ℂ` on computational-basis bit
strings.  An admissible code is the span of two orthonormal vectors `c₀, c₁`, each fixed by every
permutation of the tensor factors, and satisfying the Knill–Laflamme condition

`⟨c_a, P c_b⟩ = λ_P δ_{ab}`

for every Pauli string `P = P₁ ⊗ ⋯ ⊗ Pₙ` with `Pᵢ ∈ {I,X,Y,Z}` and at most six factors other
than `I` (i.e. correcting arbitrary errors on at most three qubits).

Pauli strings are encoded as `Fin n → Fin 4` with `0 = I`, `1 = X`, `2 = Y`, `3 = Z`, acting on
basis strings by `X|b⟩ = |1-b⟩`, `Y|b⟩ = i(-1)^b|1-b⟩`, `Z|b⟩ = (-1)^b|b⟩`.

The target asks whether an admissible code exists at `n = 37` and whether every admissible code
has `n ≥ 37`.
-/

namespace OMA.Physics.minimum_symmetric_qubit_code_three_errors

open Finset

/-- The bit flip of a qubit index: `0 ↦ 1`, `1 ↦ 0`. -/
def bitFlip (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

/-- The action of a Pauli string `P : Fin m → Fin 4` on a computational-basis vector. -/
def pauliFlip {m : ℕ} (P : Fin m → Fin 4) (x : Fin m → Fin 2) : Fin m → Fin 2 :=
  fun i => if P i = 1 ∨ P i = 2 then bitFlip (x i) else x i

/-- The phase `⟨flip x| P |x⟩` of a Pauli string: `1` for `I`, `(-1)^{x_i}` for `Z`,
`i (-1)^{x_i}` for `Y`. -/
def pauliPhase {m : ℕ} (P : Fin m → Fin 4) (x : Fin m → Fin 2) : ℂ :=
  ∏ i : Fin m,
    (if P i = 2 then Complex.I * (-1 : ℂ) ^ (x i : ℕ)
     else if P i = 3 then (-1 : ℂ) ^ (x i : ℕ) else 1)

/-- `P |v⟩`, the Pauli string `P` applied to the state `v`. -/
def pauliApply {m : ℕ} (P : Fin m → Fin 4) (v : (Fin m → Fin 2) → ℂ) : (Fin m → Fin 2) → ℂ :=
  fun x => pauliPhase P (pauliFlip P x) * v (pauliFlip P x)

/-- The number of non-identity factors of a Pauli string. -/
def weight {m : ℕ} (P : Fin m → Fin 4) : ℕ := (univ.filter (fun i => P i ≠ 0)).card

/-- The Hermitian inner product on the Hilbert space, conjugate-linear in the first argument. -/
def inner {n : ℕ} (v w : (Fin n → Fin 2) → ℂ) : ℂ := ∑ x, star (v x) * w x

/-- A state is fully permutation-invariant when it is fixed by every permutation of the tensor
factors. -/
def Symmetric {n : ℕ} (v : (Fin n → Fin 2) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2), v x = v (x ∘ σ)

/-- The two codewords are orthonormal. -/
def Orthonormal {n : ℕ} (c : Fin 2 → ((Fin n → Fin 2) → ℂ)) : Prop :=
  ∀ a b, inner (c a) (c b) = if a = b then 1 else 0

/-- The Knill–Laflamme condition for correcting errors on at most three qubits: for every Pauli
string of weight at most six there is `λ_P` with `⟨c_a, P c_b⟩ = λ_P δ_{ab}`. -/
def KnillLaflamme {n : ℕ} (c : Fin 2 → ((Fin n → Fin 2) → ℂ)) : Prop :=
  ∀ P : Fin n → Fin 4, weight P ≤ 6 →
    ∃ lam : ℂ, ∀ a b : Fin 2, inner (c a) (pauliApply P (c b)) = if a = b then lam else 0

/-- There is a fully permutation-invariant two-dimensional code on `n` qubits correcting errors
on at most three qubits. -/
def Admissible (n : ℕ) : Prop :=
  ∃ c : Fin 2 → ((Fin n → Fin 2) → ℂ), Orthonormal c ∧ (∀ a, Symmetric (c a)) ∧ KnillLaflamme c

/-- `37` is the least number of physical qubits admitting an admissible code. -/
def main : Prop := Admissible 37 ∧ ∀ n : ℕ, Admissible n → 37 ≤ n
