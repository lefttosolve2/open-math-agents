import Mathlib

/-!
# Minimum length of a permutation-invariant qubit code correcting three errors

Source: https://lefttosolve.com/physics/p/minimum-symmetric-qubit-code-three-errors
Credit: @OceanCoombs

Is 37 the least number $n$ of physical qubits in a fully permutation-invariant code encoding
one logical qubit and correcting all errors on at most three qubits?

Let $H_n = (\mathbb{C}^2)^{\otimes n}$ with computational basis indexed by $v : \text{Fin } n \to \text{Fin } 2$.
An admissible code is the span of two orthonormal vectors $c_0, c_1 \in H_n$, each fixed by
every permutation of the tensor factors.

For every Pauli string $P = P_1 \otimes \cdots \otimes P_n$ ($P_i \in \{I, X, Y, Z\}$) with at most
six factors other than $I$, require the Knill-Laflamme condition:
$$\langle c_a, P c_b \rangle = \lambda_P \delta_{ab} \qquad (a, b \in \{0, 1\})$$
for some $\lambda_P \in \mathbb{C}$.

The target asks whether an admissible code exists at $n = 37$ and whether every admissible code has $n \ge 37$.
-/

namespace OMA.Physics.minimum_symmetric_qubit_code_three_errors

open scoped BigOperators

/-- Single-qubit Pauli matrices $I, X, Y, Z$ acting on computational basis $\text{Fin } 2$. -/
def pauli (a : Fin 4) (x y : Fin 2) : ℂ :=
  match a.val with
  | 0 => if x = y then 1 else 0
  | 1 => if x ≠ y then 1 else 0
  | 2 => if x = 1 ∧ y = 0 then Complex.I else if x = 0 ∧ y = 1 then -Complex.I else 0
  | _ => if x = y then (if x = 0 then 1 else -1) else 0

/-- Matrix element of an $n$-qubit tensor product Pauli operator $P = P_1 \otimes \cdots \otimes P_n$. -/
def pauliTensor {n : ℕ} (P : Fin n → Fin 4) (w v : Fin n → Fin 2) : ℂ :=
  ∏ i : Fin n, pauli (P i) (w i) (v i)

/-- Action of an $n$-qubit Pauli operator $P$ on a state vector $c \in (\mathbb{C}^2)^{\otimes n}$. -/
def applyPauli {n : ℕ} (P : Fin n → Fin 4) (c : (Fin n → Fin 2) → ℂ) : (Fin n → Fin 2) → ℂ :=
  fun w => ∑ v : Fin n → Fin 2, pauliTensor P w v * c v

/-- Inner product of two vectors in $(\mathbb{C}^2)^{\otimes n}$. -/
def innerProduct {n : ℕ} (c d : (Fin n → Fin 2) → ℂ) : ℂ :=
  ∑ v : Fin n → Fin 2, starRingEnd ℂ (c v) * d v

/-- Matrix element $\langle c, P d \rangle$. -/
def pauliMatrixElement {n : ℕ} (c : (Fin n → Fin 2) → ℂ) (P : Fin n → Fin 4) (d : (Fin n → Fin 2) → ℂ) : ℂ :=
  innerProduct c (applyPauli P d)

/-- A state vector is permutation-invariant if it is invariant under all permutations of qubits. -/
def IsPermutationInvariant {n : ℕ} (c : (Fin n → Fin 2) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → Fin 2), c (v ∘ σ) = c v

/-- The Pauli weight: number of non-identity factors in $P$. -/
def pauliWeight {n : ℕ} (P : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter (fun i => P i ≠ 0)).card

/-- The Knill-Laflamme condition for correcting up to 3 errors (Pauli weight $\le 6$). -/
def SatisfiesKnillLaflamme {n : ℕ} (c0 c1 : (Fin n → Fin 2) → ℂ) : Prop :=
  ∀ P : Fin n → Fin 4, pauliWeight P ≤ 6 →
    ∃ lam : ℂ, pauliMatrixElement c0 P c0 = lam ∧
               pauliMatrixElement c1 P c1 = lam ∧
               pauliMatrixElement c0 P c1 = 0 ∧
               pauliMatrixElement c1 P c0 = 0

/-- An admissible permutation-invariant code encoding 1 logical qubit into $n$ physical qubits
correcting up to 3 errors. -/
def IsAdmissibleCode (n : ℕ) : Prop :=
  ∃ (c0 c1 : (Fin n → Fin 2) → ℂ),
    innerProduct c0 c0 = 1 ∧
    innerProduct c1 c1 = 1 ∧
    innerProduct c0 c1 = 0 ∧
    IsPermutationInvariant c0 ∧
    IsPermutationInvariant c1 ∧
    SatisfiesKnillLaflamme c0 c1

/-- Main theorem: $n = 37$ is the minimum length of a permutation-invariant qubit code correcting 3 errors. -/
theorem main : IsAdmissibleCode 37 ∧ ∀ n < 37, ¬ IsAdmissibleCode n := by
  sorry

end OMA.Physics.minimum_symmetric_qubit_code_three_errors
