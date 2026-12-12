import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- Statement of the negative answer by MoistGavin using Codex, 2026-12-12. Apache-2.0.
-- The five targeted imports replace the original import of Mathlib.
-- Game and its strategy predicates are unchanged. The target states the negative direction.
-- Statement formalization by PetrouilFan in https://github.com/lefttosolve2/open-math-agents/pull/222810
-- Original Lean source at commit e0a89ae4b3d76673485835a18f353a1b06fd3ea6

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

/-- Negative answer. In every game, perfect quantum play entails perfect
classical play with four possible messages. This is equivalent to negating
the existence of a game that separates the two models.
The complete proof is available for review at
https://gist.github.com/MoistGavin/99a89901dcf534b4862f64a7c32e551e
as the theorem classical_of_quantum. -/
theorem main (G : Game) : G.PerfectQuantum4 → G.PerfectClassical4 := by
  sorry

end OMA.Physics.two_input_perfect_ququart_advantage
