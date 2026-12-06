import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Bounds.Defs

/-!
The three-error case of the minimum block length conjecture for permutation-invariant
qubit codes (Bond, Minář, Ozols, Safavi-Naini and Visnevskyi, Conjecture 3.1).
The computational basis is indexed by bit strings, with false denoting zero.
The phase in a Pauli matrix element is evaluated on the input basis ket.
-/

namespace OMA.Physics.minimum_symmetric_qubit_code_three_errors

open scoped BigOperators

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev State (n : ℕ) := Bits n → ℂ

inductive Pauli
  | one | x | y | z
  deriving DecidableEq

/-- Output bit and coefficient of the Pauli operator on an input basis ket. -/
noncomputable def onBit : Pauli → Bool → Bool × ℂ
  | .one, b => (b, 1)
  | .x, b => (!b, 1)
  | .y, b => (!b, if b then -Complex.I else Complex.I)
  | .z, b => (b, if b then -1 else 1)

/-- The matrix element ⟨u, P v⟩ for a tensor product of single-qubit Paulis. -/
noncomputable def element {n : ℕ} (u v : State n) (p : Fin n → Pauli) : ℂ :=
  ∑ s : Bits n, star (u (fun i => (onBit (p i) (s i)).1)) *
    (∏ i, (onBit (p i) (s i)).2) * v s

def admissible (n : ℕ) : Prop :=
  ∃ c : Fin 2 → State n,
    (∀ a b, (∑ s : Bits n, star (c a s) * c b s) = if a = b then 1 else 0) ∧
    (∀ a (σ : Equiv.Perm (Fin n)) (s : Bits n), c a (s ∘ σ) = c a s) ∧
    (∀ p : Fin n → Pauli, (Finset.univ.filter (fun i => p i ≠ .one)).card ≤ 6 →
      ∃ μ : ℂ, ∀ a b, element (c a) (c b) p = if a = b then μ else 0)

/-- Does the shortest symmetric qubit code correcting three arbitrary errors
have length 37? Both existence and the universal lower bound are required. -/
theorem main : IsLeast {n : ℕ | admissible n} 37 := by
  sorry

end OMA.Physics.minimum_symmetric_qubit_code_three_errors
