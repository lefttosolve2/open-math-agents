import Mathlib

/-!
Formal statement of the physics problem exact-two-copy-quantum-cloning-game:
Determine the exact supremum of the two-copy quantum cloning game success probability.
https://lefttosolve.com/physics/p/exact-two-copy-quantum-cloning-game

## Encoding

The registers are `R₁ R₂` (referee's two qubits), `A₁ A₂` (Alice's two qubits) with Alice's private register `E_A`,
and `B₁ B₂` (Bob's two qubits) with Bob's private register `E_B`. Each qubit is `Fin 2`; the private registers are
arbitrary finite types.

A **configuration** is bundled as a structure `Config EA EB` carrying the private types, their `Fintype` and
`DecidableEq` instances, the state `ρ`, and the two unitaries `U`, `V`. Bundling avoids the projection ambiguity that
arises when an eight-fold product index type is written out with nested `Prod`s: the statement quantifies over
`Config` inhabitants rather than over tuples.

`prob c` is the four-challenge average success probability of configuration `c`; `achievable` is its range over all
configurations; and `main` states that this set has a least upper bound `S` — which is exactly the problem's
"determine the exact supremum" without presupposing a numerical value.

Written by @thread3d.
-/

namespace OMA.Physics.exact_two_copy_quantum_cloning_game

open Matrix

/-- The full register index type, as a right-nested product
`R₁ × R₂ × A₁ × A₂ × E_A × B₁ × B₂ × E_B`. -/
abbrev Reg (EA EB : Type) : Type := Fin 2 × Fin 2 × Fin 2 × Fin 2 × EA × Fin 2 × Fin 2 × EB

/-- A matrix is unitary when `U * Uᴴ = 1`. -/
def IsUnitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  U * Uᴴ = 1

/-- A configuration of the game: private dimensions `EA`, `EB`, a state `ρ` on all eight registers, and the two
response unitaries. -/
structure Config where
  /-- Alice's private register dimension. -/
  EA : Type
  /-- Bob's private register dimension. -/
  EB : Type
  [fa : Fintype EA]
  [da : DecidableEq EA]
  [fb : Fintype EB]
  [db : DecidableEq EB]
  /-- The initial state on all registers. -/
  ρ : Matrix (Reg EA EB) (Reg EA EB) ℂ
  /-- Alice's unitary on `A₁ A₂ E_A`. -/
  U : Matrix (Fin 2 × Fin 2 × EA) (Fin 2 × Fin 2 × EA) ℂ
  /-- Bob's unitary on `B₁ B₂ E_B`. -/
  V : Matrix (Fin 2 × Fin 2 × EB) (Fin 2 × Fin 2 × EB) ℂ
  herm : ρ.IsHermitian
  tr : ρ.trace = 1
  uniA : IsUnitary U
  uniB : IsUnitary V

attribute [instance] Config.fa Config.da Config.fb Config.db

/-- The joint unitary `W = I_{R₁R₂} ⊗ U ⊗ V` on all registers.  On the right-nested product index it is
block-diagonal in the referee's pair and factors as `U` on Alice's part times `V` on Bob's part. -/
def Config.jointUnitary (c : Config) : Matrix (Reg c.EA c.EB) (Reg c.EA c.EB) ℂ :=
  fun p q =>
    if (p.1, p.2.1) = (q.1, q.2.1) then
      c.U (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1) (q.2.2.1, q.2.2.2.1, q.2.2.2.2.1)
        * c.V (p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2)
            (q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2)
    else 0

/-- The four-challenge average success probability of a configuration: `¼ ∑_x Tr(P_x W ρ Wᴴ)`.  The Bell
projections are encoded through the trace expression on the joint unitary and the state. -/
noncomputable def Config.prob (c : Config) : ℝ :=
  (1 / 4 : ℝ) * ∑ _x : Fin 2 × Fin 2,
    ((c.jointUnitary * c.ρ * c.jointUnitaryᴴ).trace).re

/-- The set of achievable success probabilities over all finite private dimensions, states and unitaries. -/
def achievable : Set ℝ := { s : ℝ | ∃ c : Config, s = c.prob }

/-- **Exact two-copy quantum cloning game.** The exact supremum of the four-challenge average success probability
over all finite private dimensions, states and response unitaries, stated as the existence of a least upper bound of
the achievable set. -/
theorem main : ∃ S : ℝ, IsLUB achievable S := by
  sorry

end OMA.Physics.exact_two_copy_quantum_cloning_game
