import Mathlib

/-!
Formal statement of the physics problem exact-two-copy-quantum-cloning-game:
Exact two-copy value of the unrestricted two-player quantum cloning game
https://lefttosolve.com/physics/p/exact-two-copy-quantum-cloning-game

A referee holds two qubits $R_1, R_2$. Alice holds two qubits $A_1, A_2$ and a private register
$E_A$ of arbitrary positive finite dimension. Bob holds two qubits $B_1, B_2$ and a private
register $E_B$ of arbitrary positive finite dimension. The initial state $\rho$ is any positive
semidefinite trace-one matrix on these registers.

The referee sends the same uniformly sampled $x = (x_1, x_2) \in \{0, 1\}^2$ to both players.
Alice applies a unitary $U_x$ to $A_1 A_2 E_A$ and Bob applies a unitary $V_x$ to $B_1 B_2 E_B$
without communicating. For $j = 1, 2$, set $Q_{0,j} = A_j$ and $Q_{1,j} = B_j$. Let $P_x$ project
the two pairs $(R_j, Q_{x_j, j})$ onto $|\Phi^+\rangle = (|00\rangle + |11\rangle)/\sqrt{2}$ in
each pair and act as the identity on the other registers. With
$W_x = I_{R_1 R_2} \otimes U_x \otimes V_x$, the winning probability is
$\frac{1}{4} \sum_x \operatorname{Tr}(P_x W_x \rho W_x^\dagger)$.

Determine the exact supremum of this winning probability over all such finite dimensions, states,
and response unitaries. Written by @mrkengos.
-/

namespace OMA.Physics.exact_two_copy_quantum_cloning_game

open scoped ComplexOrder
noncomputable section

/-- Index type for the referee's two qubits $(R_1, R_2)$. -/
abbrev RefIdx := Fin 2 × Fin 2

/-- Index type for Alice's registers $(A_1, A_2, E_A)$. -/
abbrev AliceIdx (dA : ℕ) := Fin 2 × Fin 2 × Fin dA

/-- Index type for Bob's registers $(B_1, B_2, E_B)$. -/
abbrev BobIdx (dB : ℕ) := Fin 2 × Fin 2 × Fin dB

/-- Index type for the full joint system $R_1 R_2 A_1 A_2 E_A B_1 B_2 E_B$. -/
abbrev FullIdx (dA dB : ℕ) := RefIdx × AliceIdx dA × BobIdx dB

/-- A density matrix on a finite index type `ι` is positive semidefinite with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The joint response unitary $W_x = I_{R_1 R_2} \otimes U_x \otimes V_x$. -/
def jointUnitary {dA dB : ℕ}
    (U : Matrix (AliceIdx dA) (AliceIdx dA) ℂ)
    (V : Matrix (BobIdx dB) (BobIdx dB) ℂ) :
    Matrix (FullIdx dA dB) (FullIdx dA dB) ℂ :=
  fun p q => (if p.1 = q.1 then (1 : ℂ) else 0) * U p.2.1 q.2.1 * V p.2.2 q.2.2

/-- Single-copy Bell-pair projection factor on $(R_j, A_j, B_j)$ for challenge bit $b \in \{0, 1\}$:
projects $(R_j, A_j)$ onto $|\Phi^+\rangle\langle\Phi^+|$ and acts as $I$ on $B_j$ if $b = 0$,
or projects $(R_j, B_j)$ onto $|\Phi^+\rangle\langle\Phi^+|$ and acts as $I$ on $A_j$ if $b = 1$. -/
def bellFactor (b : Fin 2) (r a bq r' a' bq' : Fin 2) : ℂ :=
  if b = 0 then
    (if r = a ∧ r' = a' then (1 / 2 : ℂ) else 0) * (if bq = bq' then 1 else 0)
  else
    (if r = bq ∧ r' = bq' then (1 / 2 : ℂ) else 0) * (if a = a' then 1 else 0)

/-- The projector $P_x$ for challenge $x = (x_1, x_2) \in \{0, 1\}^2$, projecting both pairs
$(R_1, Q_{x_1, 1})$ and $(R_2, Q_{x_2, 2})$ onto $|\Phi^+\rangle\langle\Phi^+|$ and acting as the
identity on the remaining registers. -/
def bellProjector {dA dB : ℕ} (x : Fin 2 × Fin 2) :
    Matrix (FullIdx dA dB) (FullIdx dA dB) ℂ :=
  fun p q =>
    bellFactor x.1 p.1.1 p.2.1.1 p.2.2.1 q.1.1 q.2.1.1 q.2.2.1 *
    bellFactor x.2 p.1.2 p.2.1.2.1 p.2.2.2.1 q.1.2 q.2.1.2.1 q.2.2.2.1 *
    (if p.2.1.2.2 = q.2.1.2.2 then 1 else 0) *
    (if p.2.2.2.2 = q.2.2.2.2 then 1 else 0)

/-- Winning probability of a strategy $(d_A, d_B, \rho, U, V)$ averaged over all four challenges
$x \in \{0, 1\}^2$. -/
def winningProb {dA dB : ℕ}
    (ρ : Matrix (FullIdx dA dB) (FullIdx dA dB) ℂ)
    (U : Fin 2 × Fin 2 → Matrix (AliceIdx dA) (AliceIdx dA) ℂ)
    (V : Fin 2 × Fin 2 → Matrix (BobIdx dB) (BobIdx dB) ℂ) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Fin 2 × Fin 2,
    ((bellProjector x * jointUnitary (U x) (V x) * ρ *
      (jointUnitary (U x) (V x)).conjTranspose).trace).re

/-- The set of all winning probabilities achievable by finite-dimensional strategies. -/
def achievableScores : Set ℝ :=
  {s : ℝ | ∃ (dA dB : ℕ), 0 < dA ∧ 0 < dB ∧
    ∃ (ρ : Matrix (FullIdx dA dB) (FullIdx dA dB) ℂ)
      (U : Fin 2 × Fin 2 → Matrix (AliceIdx dA) (AliceIdx dA) ℂ)
      (V : Fin 2 × Fin 2 → Matrix (BobIdx dB) (BobIdx dB) ℂ),
      IsDensityMatrix ρ ∧
      (∀ x, U x ∈ Matrix.unitaryGroup (AliceIdx dA) ℂ) ∧
      (∀ x, V x ∈ Matrix.unitaryGroup (BobIdx dB) ℂ) ∧
      s = winningProb ρ U V}

/-- Placeholder for the exact two-copy value of the unrestricted two-player quantum cloning game. -/
noncomputable def answer : ℝ := sorry

/-- The exact two-copy value `answer` is the least upper bound of `achievableScores`. -/
theorem main : IsLUB achievableScores answer := by
  sorry

end

end OMA.Physics.exact_two_copy_quantum_cloning_game
