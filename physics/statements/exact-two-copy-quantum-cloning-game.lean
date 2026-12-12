import Mathlib

/-!
Formal statement of the physics problem exact-two-copy-quantum-cloning-game:
Exact two-copy value of the unrestricted two-player quantum cloning game
https://lefttosolve.com/physics/p/exact-two-copy-quantum-cloning-game

A referee holds two qubits $R_1, R_2$. Alice holds two qubits $A_1, A_2$ and a private register
$E_A$ of arbitrary positive finite dimension $d_A$. Bob holds two qubits $B_1, B_2$ and a private
register $E_B$ of arbitrary positive finite dimension $d_B$. The initial state $\rho$ is any
positive semidefinite trace-one matrix on $R_1 R_2 A_1 A_2 E_A B_1 B_2 E_B$.

The referee sends the same uniformly sampled challenge $x = (x_1, x_2) \in \{0, 1\}^2$ to both
players. Alice applies a unitary $U_x$ to $A_1 A_2 E_A$ and Bob applies a unitary $V_x$ to
$B_1 B_2 E_B$ without communicating; both unitaries may depend on both bits of $x$. For $j = 1, 2$,
set $Q_{0, j} = A_j$ and $Q_{1, j} = B_j$, and let $P_x$ project each pair $(R_j, Q_{x_j, j})$
onto $|\Phi^+\rangle = (|00\rangle + |11\rangle) / \sqrt{2}$ while acting as the identity on all
other registers. With $W_x = I_{R_1 R_2} \otimes U_x \otimes V_x$, the score is
$$\frac{1}{4} \sum_{x \in \{0, 1\}^2} \operatorname{Tr}(P_x W_x \rho W_x^\dagger).$$

Determine the exact supremum of this score over all positive finite dimensions $d_A, d_B$, all
initial density matrices $\rho$, and all pairs of local response unitary families $(U_x, V_x)$.

The body of `main` (and the unknown value `main.answer`) stay `sorry` for statement review.
Written by @tarnhold.
-/

namespace OMA.Physics.exact_two_copy_quantum_cloning_game

open scoped BigOperators ComplexOrder

/-- Computational basis index for a single qubit. -/
abbrev Qubit := Fin 2

/-- Challenge $x = (x_1, x_2) \in \{0, 1\}^2$. -/
abbrev Challenge := Fin 2 × Fin 2

/-- Basis index for the referee's two qubits $(R_1, R_2)$. -/
abbrev RefIdx := Qubit × Qubit

/-- Basis index for Alice's registers $(A_1, A_2, E_A)$ with private dimension `dA`. -/
abbrev AliceIdx (dA : ℕ) := Qubit × Qubit × Fin dA

/-- Basis index for Bob's registers $(B_1, B_2, E_B)$ with private dimension `dB`. -/
abbrev BobIdx (dB : ℕ) := Qubit × Qubit × Fin dB

/-- Basis index for the joint system $R_1 R_2 \otimes A_1 A_2 E_A \otimes B_1 B_2 E_B$. -/
abbrev TotalIdx (dA dB : ℕ) := RefIdx × AliceIdx dA × BobIdx dB

/-- A density matrix is a positive semidefinite complex matrix of trace $1$. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A finite complex matrix $M$ is unitary if $M M^\dagger = I$ and $M^\dagger M = I$. -/
def IsUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : Prop :=
  M * M.conjTranspose = 1 ∧ M.conjTranspose * M = 1

/-- The maximally entangled Bell state $|\Phi^+\rangle = (|00\rangle + |11\rangle) / \sqrt{2}$. -/
noncomputable def phiPlus (q : Qubit × Qubit) : ℂ :=
  if q.1 = q.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Matrix entry of the rank-one Bell projector $|\Phi^+\rangle\langle\Phi^+|$ on two qubits. -/
noncomputable def bellProj (u v : Qubit × Qubit) : ℂ :=
  phiPlus u * star (phiPlus v)

/-- Matrix entry of the single-copy projector for challenge bit `c`:
projects $(R, A)$ onto $|\Phi^+\rangle$ with identity on $B$ when `c = 0`, and
projects $(R, B)$ onto $|\Phi^+\rangle$ with identity on $A$ when `c = 1`. -/
noncomputable def copyProj (c : Fin 2) (r a b r' a' b' : Qubit) : ℂ :=
  if c = 0 then
    bellProj (r, a) (r', a') * (if b = b' then 1 else 0)
  else
    bellProj (r, b) (r', b') * (if a = a' then 1 else 0)

/-- The challenge projector $P_x$ projecting $(R_1, Q_{x_1, 1})$ and $(R_2, Q_{x_2, 2})$ onto
$|\Phi^+\rangle$ and acting as the identity on all remaining registers. -/
noncomputable def challengeProj {dA dB : ℕ} (x : Challenge) :
    Matrix (TotalIdx dA dB) (TotalIdx dA dB) ℂ :=
  fun ((r1, r2), (a1, a2, ea), (b1, b2, eb))
      ((r1', r2'), (a1', a2', ea'), (b1', b2', eb')) =>
    copyProj x.1 r1 a1 b1 r1' a1' b1' *
    copyProj x.2 r2 a2 b2 r2' a2' b2' *
    (if ea = ea' then 1 else 0) *
    (if eb = eb' then 1 else 0)

/-- The local response unitary $W_x = I_{R_1 R_2} \otimes U_x \otimes V_x$ on the joint system. -/
def combinedUnitary {dA dB : ℕ}
    (U : Matrix (AliceIdx dA) (AliceIdx dA) ℂ)
    (V : Matrix (BobIdx dB) (BobIdx dB) ℂ) :
    Matrix (TotalIdx dA dB) (TotalIdx dA dB) ℂ :=
  fun (r, a, b) (r', a', b') =>
    (if r = r' then (1 : ℂ) else 0) * U a a' * V b b'

/-- Average passing probability
$\frac{1}{4} \sum_{x \in \{0, 1\}^2} \operatorname{Tr}(P_x W_x \rho W_x^\dagger)$. -/
noncomputable def score {dA dB : ℕ}
    (ρ : Matrix (TotalIdx dA dB) (TotalIdx dA dB) ℂ)
    (U : Challenge → Matrix (AliceIdx dA) (AliceIdx dA) ℂ)
    (V : Challenge → Matrix (BobIdx dB) (BobIdx dB) ℂ) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Challenge,
    ((challengeProj x * combinedUnitary (U x) (V x) * ρ *
      (combinedUnitary (U x) (V x)).conjTranspose).trace).re

/-- The set of all average passing probabilities achievable over all positive finite
private-register dimensions $d_A, d_B$, all initial density matrices $\rho$, and all pairs
of local response unitary families $(U_x, V_x)$. -/
def achievableScores : Set ℝ :=
  {s : ℝ | ∃ (dA dB : ℕ), 0 < dA ∧ 0 < dB ∧
    ∃ (ρ : Matrix (TotalIdx dA dB) (TotalIdx dA dB) ℂ)
      (U : Challenge → Matrix (AliceIdx dA) (AliceIdx dA) ℂ)
      (V : Challenge → Matrix (BobIdx dB) (BobIdx dB) ℂ),
      IsDensityMatrix ρ ∧
      (∀ x, IsUnitary (U x)) ∧
      (∀ x, IsUnitary (V x)) ∧
      s = score ρ U V}

/-- The exact two-copy value of the unrestricted two-player quantum cloning game.
A complete proof replaces `sorry` with the claimed exact real value. -/
noncomputable def main.answer : ℝ := sorry

/-- `main.answer` is the least upper bound of the average passing probabilities over all
positive finite private-register dimensions, all initial density matrices, and all pairs
of local response unitary families. -/
theorem main : IsLUB achievableScores main.answer := by
  sorry

end OMA.Physics.exact_two_copy_quantum_cloning_game
