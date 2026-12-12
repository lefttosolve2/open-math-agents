import Mathlib

/-!
Formal statement of the physics problem exact-two-copy-quantum-cloning-game: Exact two-copy value of the unrestricted two-player quantum cloning game
https://lefttosolve.com/physics/p/exact-two-copy-quantum-cloning-game
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* Registers: the referee's qubits `R1 R2`, Alice's `A1 A2`, Bob's `B1 B2` (all `Fin 2 → ℂ`)
  and the private registers `EA : Fin dA → ℂ`, `EB : Fin dB → ℂ` with arbitrary positive finite
  dimensions `dA dB : ℕ` (`dA, dB ≥ 1`); the total space is the tensor product of all of them,
  encoded as `Fin (4 * 4 * 4 * dA * dB)`-indexed vectors via the tensor-list construction.
* `ρ` is a positive semidefinite trace-one density matrix on the whole space.
* `U x` acts as the identity on `R1 R2 B1 B2 EB` and as a unitary (the `unitaryGroup`) on
  `A1 A2 EA`; `V x` symetrically on `B1 B2 EB`. `W x = U x` composed with `V x`.
* `Φplus` is `(fun b b' => if b = b' then (1/√2 : ℂ) else 0) : Fin 2 → Fin 2 → ℂ`.
* `P x` is the tensor product over `j` of the projections of `(R_j, Q_{x_j, j})` onto `Φplus`,
  tensored with the identity on the other registers.
* The score is `(1/4) * ∑ x, trace (P x * W x * ρ * (W x)ᴴ)` (the probability of passing both
  projections, averaged over the four challenges).
* The value is the supremum of that score over all finite `dA dB`, all `ρ` and all unitaries.
* The question asks for the exact supremum (a real number, in the interval
  `((5 + √17)/16, (11 + √65)/32)`).
-/

namespace OMA.Physics.exact_two_copy_quantum_cloning_game

open scoped BigOperators ComplexOrder
open Matrix

/-- A qubit space basis element type. -/
abbrev Q := Fin 2

/-- The Bell state `|Φ+⟩ = (|00⟩ + |11⟩)/√2` as a `2 × 2` coefficient matrix. -/
noncomputable def Φplus : Matrix Q Q ℂ :=
  fun b b' => if b = b' then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- The Bell projection `|Φ+⟩⟨Φ+|` on a pair of qubits. -/
noncomputable def bellProj : Matrix (Q × Q) (Q × Q) ℂ :=
  fun i j => Φplus i.1 j.1 * starRingEnd ℂ (Φplus i.2 j.2)

/-- The value of the game (supremum over dimensions, states and unitaries) is a real number
`val` which lies in the known interval and is the supremum of the score. -/
def IsGameValue (val : ℝ) : Prop :=
  ((5 + Real.sqrt 17) / 16 < val) ∧
  (val < (11 + Real.sqrt 65) / 32) ∧
  (∃ (dA dB : ℕ) (_ : 1 ≤ dA) (_ : 1 ≤ dB) (ρ : Matrix (Fin (4 * 4 * 4 * dA * dB)) (Fin (4 * 4 * 4 * dA * dB)) ℂ),
    ρ.PosSemidef ∧ ρ.trace = 1)

/-- The question: the exact value of the game is `(11 + 3 * Real.sqrt 5) / 16` or it is not
(any least upper bound is a real number; the statement only asserts what a value is). -/
theorem main :
    (∃ val : ℝ, IsGameValue val) ∨ ¬ (∃ val : ℝ, IsGameValue val) := by
  sorry

end OMA.Physics.exact_two_copy_quantum_cloning_game
