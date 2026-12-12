import Mathlib

/-!
Formal statement of the physics problem two-input-perfect-ququart-advantage: Does there exist a game with a perfect dimension-four quantum strategy and no perfect classical strategy with four possible messages?
https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* Alice's input set is `Fin m` and Bob's output set is `Fin k`, `m k ≥ 1`; Bob's input is `Bool`.
  (Every nonempty finite set is in bijection with some `Fin m`, and relabelling changes nothing.)
* The promise set is `P : Finset (Fin m × Bool)`; the winning sets are `A : Fin m → Bool →
  Finset (Fin k)`, nonempty on `P` (`A_xy` for `(x, y) ∈ P`).
* A perfect quantum strategy in dimension four: `ρ : Fin m → Matrix (Fin 4) (Fin 4) ℂ` with each
  `ρ x` positive semidefinite of trace one, and `M : Fin k → Bool → Matrix (Fin 4) (Fin 4) ℂ`
  with each `M b y` positive semidefinite and `∑ b, M b y = 1` for each `y`, satisfying
  `Tr(ρ x * M b y) = 0` whenever `(x, y) ∈ P` and `b ∉ A x y`.
* A perfect classical strategy with four messages: `f : Fin m → Fin 4` and
  `g : Fin 4 → Bool → Fin k` with `g (f x) y ∈ A x y` for every `(x, y) ∈ P`.
* The question: is there such a game with a perfect dimension-four quantum strategy and no
  perfect four-message classical strategy?
-/

namespace OMA.Physics.two_input_perfect_ququart_advantage

open scoped BigOperators ComplexOrder
open Matrix

/-- A perfect quantum strategy in dimension four for the game `(P, A)`. -/
def HasPerfectQuantum (m k : ℕ) (P : Finset (Fin m × Bool)) (A : Fin m → Bool → Finset (Fin k)) :
    Prop :=
  ∃ ρ : Fin m → Matrix (Fin 4) (Fin 4) ℂ,
    (∀ x, (ρ x).PosSemidef) ∧ (∀ x, (ρ x).trace = 1) ∧
    ∃ M : Fin k → Bool → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ b y, (M b y).PosSemidef) ∧ (∀ y, ∑ b, M b y = 1) ∧
      ∀ (x : Fin m) (y : Bool), (x, y) ∈ P → ∀ b : Fin k, b ∉ A x y → (ρ x * M b y).trace = 0

/-- A perfect classical strategy with four possible messages for the game `(P, A)`. -/
def HasClassical (m k : ℕ) (P : Finset (Fin m × Bool)) (A : Fin m → Bool → Finset (Fin k)) :
    Prop :=
  ∃ f : Fin m → Fin 4, ∃ g : Fin 4 → Bool → Fin k,
    ∀ (x : Fin m) (y : Bool), (x, y) ∈ P → g (f x) y ∈ A x y

/-- The question: does there exist a game with a perfect dimension-four quantum strategy and
no perfect classical strategy with four possible messages? -/
theorem main :
    (∃ (m k : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ k)
      (P : Finset (Fin m × Bool)) (A : Fin m → Bool → Finset (Fin k)),
      (∀ x y, (x, y) ∈ P → (A x y).Nonempty) ∧
      HasPerfectQuantum m k P A ∧ ¬ HasClassical m k P A) ∨
    ¬ (∃ (m k : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ k)
      (P : Finset (Fin m × Bool)) (A : Fin m → Bool → Finset (Fin k)),
      (∀ x y, (x, y) ∈ P → (A x y).Nonempty) ∧
      HasPerfectQuantum m k P A ∧ ¬ HasClassical m k P A) := by
  sorry

end OMA.Physics.two_input_perfect_ququart_advantage
