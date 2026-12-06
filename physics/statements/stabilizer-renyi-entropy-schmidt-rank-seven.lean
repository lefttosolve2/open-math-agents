import Mathlib

/-!
Formal statement of the physics problem stabilizer-renyi-entropy-schmidt-rank-seven:
Computational-Basis Optimality of Stabilizer Renyi Entropy at Schmidt Rank Seven
https://lefttosolve.com/physics/p/stabilizer-renyi-entropy-schmidt-rank-seven

Let $n_A, n_B \ge 3$ be integers and $N = n_A + n_B$. For real Schmidt coefficients
$\mu_0 \ge \mu_1 \ge \cdots \ge \mu_6 > 0$ with $\sum_{j=0}^{6} \mu_j^2 = 1$, define
$|\psi_{\mathrm{CB}}\rangle = \sum_{j=0}^{6} \mu_j |j\rangle_A \otimes |j\rangle_B$
on $\mathbb{C}^{2^{n_A}} \otimes \mathbb{C}^{2^{n_B}}$, where each computational-basis
label is represented in binary on its respective subsystem.

For phase-free Pauli strings $P \in \mathcal{P}_N = \{I, X, Y, Z\}^{\otimes N}$,
the stabilizer purity is
$$F_2(\psi) = 2^{-N} \sum_{P \in \mathcal{P}_N} |\langle \psi | P | \psi \rangle|^4.$$
The conjecture asks whether $F_2((U_A \otimes U_B)\psi_{\mathrm{CB}}) \le F_2(\psi_{\mathrm{CB}})$
for every admissible rank-seven Schmidt spectrum, all $n_A, n_B \ge 3$, and all local
unitaries $U_A \in U(2^{n_A})$, $U_B \in U(2^{n_B})$.

Written by @tarnhold.
-/

namespace OMA.Physics.stabilizer_renyi_entropy_schmidt_rank_seven

open scoped Matrix Kronecker

/-- The four single-qubit phase-free Pauli operators $I, X, Y, Z$. -/
inductive Pauli : Type
  | I | X | Y | Z
  deriving DecidableEq

instance : Fintype Pauli where
  elems := {.I, .X, .Y, .Z}
  complete := by
    intro p
    cases p <;> simp

/-- Standard $2 \times 2$ complex matrices for the Pauli operators $I, X, Y, Z$. -/
def pauliMatrix : Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => !![1, 0; 0, 1]
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

/-- The `k`-th binary digit of a computational-basis label `x : Fin (2 ^ n)`. -/
def bit {n : ℕ} (x : Fin (2 ^ n)) (k : Fin n) : Fin 2 :=
  ⟨(x.val / 2 ^ k.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The $2^n \times 2^n$ matrix of a phase-free $n$-qubit Pauli string
$P \in \{I, X, Y, Z\}^{\otimes n}$ in the computational basis indexed in binary. -/
def pauliStringMatrix {n : ℕ} (p : Fin n → Pauli) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun x y =>
    ∏ k : Fin n, pauliMatrix (p k) (bit x k) (bit y k)

/-- Expectation value $\langle \psi | M | \psi \rangle$. -/
def expectationValue {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ :=
  dotProduct (star ψ) (M.mulVec ψ)

/-- The stabilizer purity
$F_2(\psi) = 2^{-(n_A + n_B)} \sum_{P \in \mathcal{P}_{n_A + n_B}} |\langle \psi | P | \psi \rangle|^4$
of a bipartite pure state on $n_A + n_B$ qubits. -/
noncomputable def stabilizerPurity {nA nB : ℕ}
    (ψ : Fin (2 ^ nA) × Fin (2 ^ nB) → ℂ) : ℝ :=
  ((2 : ℝ) ^ (nA + nB))⁻¹ *
    ∑ pA : Fin nA → Pauli, ∑ pB : Fin nB → Pauli,
      ‖expectationValue (pauliStringMatrix pA ⊗ₖ pauliStringMatrix pB) ψ‖ ^ 4

/-- The ordered computational-basis representative
$|\psi_{\mathrm{CB}}\rangle = \sum_{j=0}^{6} \mu_j |j\rangle_A \otimes |j\rangle_B$,
with each computational-basis label represented in binary on its respective subsystem. -/
def psiCB (nA nB : ℕ) (μ : Fin 7 → ℝ) :
    Fin (2 ^ nA) × Fin (2 ^ nB) → ℂ :=
  fun ⟨a, b⟩ =>
    if h : a.val = b.val ∧ a.val < 7 then
      (μ ⟨a.val, h.2⟩ : ℂ)
    else
      0

/-- Computational-basis optimality of the stabilizer Rényi-2 entropy at Schmidt rank seven:
for all $n_A, n_B \ge 3$, every ordered positive normalized rank-seven Schmidt spectrum $\mu$,
and all local unitaries $U_A \in U(2^{n_A})$, $U_B \in U(2^{n_B})$,
$F_2((U_A \otimes U_B)\psi_{\mathrm{CB}}) \le F_2(\psi_{\mathrm{CB}})$. -/
theorem main (nA nB : ℕ) (hnA : 3 ≤ nA) (hnB : 3 ≤ nB)
    (μ : Fin 7 → ℝ) (hμ_anti : Antitone μ) (hμ_pos : ∀ j : Fin 7, 0 < μ j)
    (hμ_norm : ∑ j : Fin 7, (μ j) ^ 2 = 1)
    (UA : Matrix.unitaryGroup (Fin (2 ^ nA)) ℂ)
    (UB : Matrix.unitaryGroup (Fin (2 ^ nB)) ℂ) :
    stabilizerPurity ((UA.1 ⊗ₖ UB.1).mulVec (psiCB nA nB μ)) ≤
      stabilizerPurity (psiCB nA nB μ) := by
  sorry

end OMA.Physics.stabilizer_renyi_entropy_schmidt_rank_seven
