import Mathlib

/-!
Formal statement of the physics problem stabilizer-renyi-entropy-schmidt-rank-seven:
Computational-Basis Optimality of Stabilizer Rényi Entropy at Schmidt Rank Seven
https://lefttosolve.com/physics/p/stabilizer-renyi-entropy-schmidt-rank-seven

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim (Schmidt rank-seven case of Conjecture 1): for every admissible Schmidt spectrum
`μ_0 ≥ … ≥ μ_6 > 0` with `Σ μ_j² = 1`, every pair of subsystem sizes `n_A, n_B ≥ 3`, and all local
unitaries `U_A, U_B`, the stabilizer purity of the computational-basis representative does not increase:

    F₂((U_A ⊗ U_B) ψ_CB) ≤ F₂(ψ_CB),

where `N = n_A + n_B`, `ψ_CB = Σ_{j=0}^{6} μ_j |j⟩_A ⊗ |j⟩_B`, and
`F₂(ψ) = 2^{-N} Σ_{P ∈ {I,X,Y,Z}^{⊗N}} |⟨ψ|P|ψ⟩|⁴`.
-/

namespace OMA.Physics.stabilizer_renyi_entropy_schmidt_rank_seven

open scoped BigOperators Matrix
open Complex

/-- The four single-qubit Pauli symbols. -/
inductive Pauli where
  | I
  | X
  | Y
  | Z

/-- The four symbols are distinct. -/
instance : DecidableEq Pauli := fun a b => by
  cases a <;> cases b <;> (first | exact isTrue rfl | exact isFalse (by simp))

/-- `Pauli` is a four-element type, listed by hand: `deriving Fintype` yields a malformed `enumList`
in this Mathlib build. -/
instance : Fintype Pauli where
  elems := {Pauli.I, Pauli.X, Pauli.Y, Pauli.Z}
  complete := by
    intro p
    cases p <;> simp

/-- A Pauli string on `N` qubits. -/
abbrev PauliString (N : ℕ) := Fin N → Pauli

/-- The `A` basis: bit strings of length `n_A`, i.e. `ℂ^{2^{n_A}}` in the computational basis. -/
abbrev BasisA (nA : ℕ) := Fin nA → Bool

/-- The `B` basis: bit strings of length `n_B`. -/
abbrev BasisB (nB : ℕ) := Fin nB → Bool

/-- The binary encoding of `j : Fin 7` as a bit string of length `n`. -/
def encode {n : ℕ} (_hn : 7 ≤ 2 ^ n) (j : Fin 7) : Fin n → Bool :=
  fun k => Nat.testBit j.val k.val

/-- The computational-basis representative `ψ_CB = Σ_{j=0}^{6} μ_j |j⟩_A ⊗ |j⟩_B`. -/
noncomputable def psiCB (nA nB : ℕ) (hA : 7 ≤ 2 ^ nA) (hB : 7 ≤ 2 ^ nB) (mu : Fin 7 → ℝ) :
    BasisA nA → BasisB nB → ℂ :=
  fun i j => ∑ k : Fin 7, if i = encode hA k ∧ j = encode hB k then (mu k : ℂ) else 0

/-- The single-qubit Pauli phase, as a function of the input bit. -/
noncomputable def pauliPhase : Pauli → Bool → ℂ
  | .I, _ => 1
  | .X, _ => 1
  | .Y, b => I * (if b then -1 else 1)
  | .Z, b => (if b then -1 else 1)

/-- The basis bit that a single-qubit Pauli maps to. -/
def pauliFlip : Pauli → Bool → Bool
  | .I, b => b
  | .X, b => !b
  | .Y, b => !b
  | .Z, b => b

/-- Flip a basis string by a Pauli string. -/
def flipStr {n : ℕ} (P : Fin n → Pauli) (x : Fin n → Bool) : Fin n → Bool :=
  fun k => pauliFlip (P k) (x k)

/-- The accumulated phase of a Pauli string on a basis string. -/
noncomputable def phaseStr {n : ℕ} (P : Fin n → Pauli) (x : Fin n → Bool) : ℂ :=
  ∏ k, pauliPhase (P k) (x k)

/-- The matrix element `⟨ψ|P|ψ⟩` for a Pauli string on the joint system, where the first `n_A` factors
act on the `A` register and the remaining `n_B` on the `B` register. -/
noncomputable def overlap (nA nB : ℕ) (psi : BasisA nA → BasisB nB → ℂ)
    (P : PauliString (nA + nB)) : ℂ :=
  ∑ i : BasisA nA, ∑ j : BasisB nB,
    starRingEnd ℂ (psi i j) *
      (phaseStr (fun k : Fin nA => P (Fin.castAdd nB k)) (flipStr (fun k : Fin nA => P (Fin.castAdd nB k)) i) *
       phaseStr (fun k : Fin nB => P (Fin.natAdd nA k)) (flipStr (fun k : Fin nB => P (Fin.natAdd nA k)) j)) *
      psi (flipStr (fun k : Fin nA => P (Fin.castAdd nB k)) i)
          (flipStr (fun k : Fin nB => P (Fin.natAdd nA k)) j)

/-- The stabilizer purity `F₂(ψ) = 2^{-N} Σ_P |⟨ψ|P|ψ⟩|⁴`, with `|z|⁴ = (normSq z)²`. -/
noncomputable def purity (nA nB : ℕ) (psi : BasisA nA → BasisB nB → ℂ) : ℝ :=
  (1 / (2 : ℝ) ^ (nA + nB)) *
    ∑ P : PauliString (nA + nB), (Complex.normSq (overlap nA nB psi P)) ^ 2

/-- A matrix is unitary: `Uᴴ U = 1`. -/
def IsUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  U.conjTranspose * U = 1

/-- Apply a local unitary on the `A` register. -/
noncomputable def applyA {nA nB : ℕ} (UA : Matrix (BasisA nA) (BasisA nA) ℂ)
    (psi : BasisA nA → BasisB nB → ℂ) : BasisA nA → BasisB nB → ℂ :=
  fun i j => ∑ i', UA i i' * psi i' j

/-- Apply a local unitary on the `B` register. -/
noncomputable def applyB {nA nB : ℕ} (UB : Matrix (BasisB nB) (BasisB nB) ℂ)
    (psi : BasisA nA → BasisB nB → ℂ) : BasisA nA → BasisB nB → ℂ :=
  fun i j => ∑ j', UB j j' * psi i j'

/-- **The problem.** For every admissible Schmidt spectrum, every pair of subsystem sizes `n_A, n_B ≥ 3`
and all local unitaries, the statistical-basis representative minimises the stabilizer purity. -/
theorem main :
    ∀ (nA nB : ℕ) (_ : 3 ≤ nA) (_ : 3 ≤ nB) (hA : 7 ≤ 2 ^ nA) (hB : 7 ≤ 2 ^ nB)
      (mu : Fin 7 → ℝ),
      (∀ k, 0 < mu k) → (∑ k : Fin 7, (mu k) ^ 2 = 1) →
      ∀ (UA : Matrix (BasisA nA) (BasisA nA) ℂ) (UB : Matrix (BasisB nB) (BasisB nB) ℂ),
        IsUnitary UA → IsUnitary UB →
        purity nA nB (applyA UA (applyB UB (psiCB nA nB hA hB mu)))
          ≤ purity nA nB (psiCB nA nB hA hB mu) := by
  sorry

end OMA.Physics.stabilizer_renyi_entropy_schmidt_rank_seven
