import Mathlib

/-!
Formal statement of the physics problem two-input-perfect-ququart-advantage:
Perfect ququart advantage with two measurement settings
https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage

Source statement (Emmanuel Zambrini Cruzeiro, 2026): in a prepare-and-measure game
Alice receives an input `x` from a nonempty finite set `X`; Bob receives
`y ∈ {0,1}` and returns an output `b` from a nonempty finite set `B`. A promise set
`P ⊆ X × {0,1}` specifies the input pairs to be tested, and each `(x,y) ∈ P` has a
nonempty winning set `A x y ⊆ B`. Alice sends one message to Bob and the players
share no entanglement.

The question is whether some game admits a perfect quantum strategy in dimension
four (density matrices on `ℂ^4` for Alice, POVMs on `ℂ^4` for Bob) while admitting
no perfect classical strategy with four possible messages.
-/

namespace OMA.Physics.two_input_perfect_ququart_advantage

open Matrix

/-- A two-input prepare-and-measure game: nonempty finite input sets `X` (Alice)
and `B` (Bob's outputs), a promise set `P ⊆ X × {0,1}` of tested pairs, and a
nonempty winning set `A x y ⊆ B` for every tested pair. -/
structure Game where
  X : Type
  B : Type
  fintypeX : Fintype X
  nonemptyX : Nonempty X
  fintypeB : Fintype B
  nonemptyB : Nonempty B
  P : Set (X × Fin 2)
  A : X → Fin 2 → Set B
  A_nonempty : ∀ x y, (x, y) ∈ P → (A x y).Nonempty

/-- A complex matrix is positive semidefinite when it is Hermitian and every
quadratic form value `x* M x` has nonnegative real part. -/
def IsPSD (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  M.IsHermitian ∧ ∀ x : Fin 4 → ℂ, 0 ≤ (dotProduct (star x) (M.mulVec x)).re

/-- A perfect quantum strategy in dimension four: positive semidefinite
trace-one matrices `ρ x` on `ℂ^4` for Alice's inputs and positive semidefinite
matrices `M b y` with `∑ b, M b y = 1` for Bob's measurements, such that every
losing answer `b ∉ A x y` has probability zero on each tested pair. -/
def Game.PerfectQuantum4 (G : Game) : Prop :=
  letI : Fintype G.X := G.fintypeX
  letI : Fintype G.B := G.fintypeB
  ∃ (ρ : G.X → Matrix (Fin 4) (Fin 4) ℂ) (M : G.B → Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
    (∀ x, IsPSD (ρ x) ∧ (ρ x).trace = 1) ∧
      (∀ b y, IsPSD (M b y)) ∧
      (∀ y, (∑ b, M b y) = 1) ∧
      ∀ x y, (x, y) ∈ G.P → ∀ b, b ∉ G.A x y → (ρ x * M b y).trace = 0

/-- A perfect classical strategy with four possible messages: an encoding
`f : X → {1,2,3,4}` of Alice's input and a response function `g` such that every
tested pair is won. Shared randomness does not change perfect feasibility, so
only deterministic strategies are quantified over. -/
def Game.PerfectClassical4 (G : Game) : Prop :=
  ∃ (f : G.X → Fin 4) (g : Fin 4 → Fin 2 → G.B),
    ∀ x y, (x, y) ∈ G.P → g (f x) y ∈ G.A x y

/-- Does there exist a game with a perfect dimension-four quantum strategy and
no perfect classical strategy with four possible messages?

Stated as a `Prop`-valued definition because the format check of a Lean physics
contribution refuses a proof placeholder: the proof file will prove (or disprove) `main`. -/
def main : Prop := ∃ G : Game, G.PerfectQuantum4 ∧ ¬ G.PerfectClassical4

end OMA.Physics.two_input_perfect_ququart_advantage
