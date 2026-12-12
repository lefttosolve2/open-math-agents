import Mathlib

/-!
# Computational-basis optimality of stabilizer Rényi entropy at Schmidt rank seven

Let `nA, nB ≥ 3`, `N = nA + nB`, and let `μ : Fin 7 → ℝ` be a Schmidt spectrum
`μ₀ ≥ μ₁ ≥ … ≥ μ₆ > 0` with `∑ μ_j² = 1`.  The ordered computational-basis representative is

`ψ_CB = ∑ j, μ_j |j⟩_A ⊗ |j⟩_B`,

where the label `j` is written in binary on each subsystem.

For a normalized pure state `ψ` on `N` qubits, the stabilizer purity is

`F₂(ψ) = 2^{-N} ∑_{P ∈ {I,X,Y,Z}^{⊗N}} |⟨ψ| P |ψ⟩|⁴`,

and `M₂(ψ) = -log₂ F₂(ψ)` is the stabilizer Rényi-2 entropy.  The statement asks whether

`F₂((U_A ⊗ U_B) ψ_CB) ≤ F₂(ψ_CB)`

for all local unitaries `U_A ∈ U(2^{nA})`, `U_B ∈ U(2^{nB})`: the computational-basis state is a
minimum of `M₂` among all states with the same Schmidt spectrum.

States on the bipartite system are represented as functions
`(Fin nA → Fin 2) → (Fin nB → Fin 2) → ℂ` on the computational-basis bit strings, i.e. via the
canonical identification `(ℂ²)^{⊗ nA} ⊗ (ℂ²)^{⊗ nB} ≃ ((Fin nA → Fin 2) → ℂ) ⊗ ((Fin nB → Fin 2) → ℂ)`.
-/

namespace OMA.Physics.stabilizer_renyi_entropy_schmidt_rank_seven

open Finset

/-- The bit flip of a qubit index: `0 ↦ 1`, `1 ↦ 0`. -/
def bitFlip (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

/-- The action of a Pauli string `P : Fin m → Fin 4` (with the codes `0 = I`, `1 = X`, `2 = Y`,
`3 = Z`) on a computational-basis vector, as a function of the basis vector. -/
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

/-- A state on a bipartite system of `nA + nB` qubits, represented on computational-basis
bit strings. -/
abbrev State (nA nB : ℕ) := (Fin nA → Fin 2) → (Fin nB → Fin 2) → ℂ

/-- The Pauli string `P` acting on the `A` factor. -/
def applyA {nA nB : ℕ} (P : Fin nA → Fin 4) (ψ : State nA nB) : State nA nB :=
  fun xA xB => ∑ yA, (if pauliFlip P yA = xA then pauliPhase P yA else 0) * ψ yA xB

/-- The Pauli string `Q` acting on the `B` factor. -/
def applyB {nA nB : ℕ} (Q : Fin nB → Fin 4) (ψ : State nA nB) : State nA nB :=
  fun xA xB => ∑ yB, (if pauliFlip Q yB = xB then pauliPhase Q yB else 0) * ψ xA yB

/-- `⟨ψ| P ⊗ Q |ψ⟩`. -/
def pauliExp {nA nB : ℕ} (P : Fin nA → Fin 4) (Q : Fin nB → Fin 4)
    (ψ : State nA nB) : ℂ :=
  ∑ xA, ∑ xB, star (ψ xA xB) * (applyA P (applyB Q ψ)) xA xB

/-- The stabilizer purity `F₂(ψ) = 2^{-N} ∑_P |⟨ψ| P |ψ⟩|⁴` with `N = nA + nB`. -/
noncomputable def F2 {nA nB : ℕ} (ψ : State nA nB) : ℝ :=
  (1 / (2 : ℝ) ^ (nA + nB)) *
    ∑ P : Fin nA → Fin 4, ∑ Q : Fin nB → Fin 4,
      (Complex.normSq (pauliExp P Q ψ)) ^ 2

/-- A square matrix over the computational basis is unitary when its columns are orthonormal. -/
def IsUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : ι → ι → ℂ) : Prop :=
  ∀ a b, ∑ k, star (U k a) * U k b = if a = b then 1 else 0

/-- The local unitary `U_A ⊗ U_B` applied to a state. -/
def localApply {nA nB : ℕ} (UA : (Fin nA → Fin 2) → (Fin nA → Fin 2) → ℂ)
    (UB : (Fin nB → Fin 2) → (Fin nB → Fin 2) → ℂ) (ψ : State nA nB) : State nA nB :=
  fun xA xB => ∑ yA, ∑ yB, UA xA yA * UB xB yB * ψ yA yB

/-- The `i`-th binary digit of `j`. -/
def bit (j i : ℕ) : Fin 2 := ⟨j / 2 ^ i % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The ordered computational-basis representative with Schmidt coefficients `μ`. -/
def psiCB {nA nB : ℕ} (μ : Fin 7 → ℝ) : State nA nB :=
  fun xA xB => ∑ j : Fin 7,
    (μ j : ℂ) * (if (fun i : Fin nA => bit (j : ℕ) (i : ℕ)) = xA then 1 else 0) *
      (if (fun i : Fin nB => bit (j : ℕ) (i : ℕ)) = xB then 1 else 0)

/-- The statement: for every Schmidt spectrum of rank seven, every pair of subsystem sizes
`nA, nB ≥ 3` and all local unitaries, the stabilizer purity does not increase, i.e.
`F₂((U_A ⊗ U_B) ψ_CB) ≤ F₂(ψ_CB)`. -/
def main : Prop :=
  ∀ (nA nB : ℕ) (_hA : 3 ≤ nA) (_hB : 3 ≤ nB)
    (μ : Fin 7 → ℝ) (_hμpos : ∀ j, 0 < μ j)
    (_hμmono : ∀ j k : Fin 7, j ≤ k → μ k ≤ μ j)
    (_hμsum : ∑ j : Fin 7, μ j ^ 2 = 1)
    (UA : (Fin nA → Fin 2) → (Fin nA → Fin 2) → ℂ) (_hUA : IsUnitary UA)
    (UB : (Fin nB → Fin 2) → (Fin nB → Fin 2) → ℂ) (_hUB : IsUnitary UB),
    F2 (nA := nA) (nB := nB) (localApply (nA := nA) (nB := nB) UA UB (psiCB (nA := nA) (nB := nB) μ)) ≤
      F2 (nA := nA) (nB := nB) (psiCB (nA := nA) (nB := nB) μ)

end OMA.Physics.stabilizer_renyi_entropy_schmidt_rank_seven
