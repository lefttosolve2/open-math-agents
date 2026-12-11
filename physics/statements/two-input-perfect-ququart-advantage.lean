import Mathlib

/-!
Formal statement of the physics problem two-input-perfect-ququart-advantage: Perfect ququart
advantage with two measurement settings. https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage

A game is a prepare-and-measure game in the sense of the problem: Alice gets an input `x` from a
nonempty finite set `G.X`, Bob gets `y ∈ {0,1} = Fin 2` and answers `b` from a nonempty finite set
`G.B`; `G.P : Finset (G.X × Fin 2)` is the promise set of tested pairs and `G.win x y` is the
nonempty winning set `A_{xy} ⊆ G.B` (nonempty for every `(x,y) ∈ G.P`). Alice sends one message to
Bob and the players share no entanglement, which is exactly the model below: a message is a state
`ρ x` on `ℂ^4` and Bob's decoding is a four-outcome-per-setting family of POVMs `M b y`.

* `PSD4` is Hermitian positive semidefiniteness on `Matrix (Fin 4) (Fin 4) ℂ` (Mathlib's
  `Matrix.PosSemidef` needs a `PartialOrder` on the scalars, which `ℂ` does not have, so the
  quadratic-form definition is spelled out).
* `Game.HasPerfectQuantum` : density matrices `ρ x` (PSD, trace one) on `ℂ^4` and POVMs
  `M b y` (PSD, `∑ b, M b y = 1`) with `Tr (ρ x * M b y) = 0` whenever `(x,y) ∈ G.P` and
  `b ∉ G.win x y`.
* `Game.HasPerfectClassical` : functions `f : G.X → Fin 4` and `g : Fin 4 → Fin 2 → G.B` with
  `g (f x) y ∈ G.win x y` for every `(x,y) ∈ G.P` (four possible messages; shared randomness is
  allowed in the problem but, as the problem notes, it leaves perfect classical feasibility
  unchanged, so the deterministic functions are the right witness).

The statement asks the question: is there a game with a perfect dimension-four quantum strategy and
no perfect classical strategy with four possible messages? It is stated as that existential
proposition; a proof of `main` is an affirmative answer (one explicit game, exact zero probabilities
and a proof that no four-message classical strategy exists) and a proof of `¬ main` is the negative
answer.
-/

noncomputable section

namespace OMA.Physics.two_input_perfect_ququart_advantage

open Matrix

/-- A prepare-and-measure game with two possible inputs for Bob. -/
structure Game where
  /-- Alice's input set. -/
  X : Type
  /-- Bob's output set. -/
  B : Type
  [fintypeX : Fintype X]
  [fintypeB : Fintype B]
  [decEqX : DecidableEq X]
  [decEqB : DecidableEq B]
  [nonemptyX : Nonempty X]
  [nonemptyB : Nonempty B]
  /-- The promise set of input pairs that are tested. -/
  P : Finset (X × Fin 2)
  /-- The winning output set `A_{xy}`. -/
  win : X → Fin 2 → Finset B
  /-- Every tested pair has a nonempty winning set. -/
  win_nonempty : ∀ x y, (x, y) ∈ P → (win x y).Nonempty

attribute [instance] Game.fintypeX Game.fintypeB Game.decEqX Game.decEqB Game.nonemptyX Game.nonemptyB

/-- Hermitian positive semidefinite complex `4 × 4` matrices. -/
def PSD4 (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  M.IsHermitian ∧ ∀ z : Fin 4 → ℂ, 0 ≤ Complex.re (star z ⬝ᵥ (M *ᵥ z))

/-- A perfect quantum strategy in dimension four: prepare `ρ x` on `ℂ^4`, decode with the POVMs
`M · y`, and every tested non-winning output has probability exactly zero. -/
def Game.HasPerfectQuantum (G : Game) : Prop :=
  ∃ (ρ : G.X → Matrix (Fin 4) (Fin 4) ℂ) (M : G.B → Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
    (∀ x, PSD4 (ρ x) ∧ (ρ x).trace = 1) ∧
    (∀ b y, PSD4 (M b y)) ∧
    (∀ y, ∑ b, M b y = 1) ∧
    (∀ x y b, (x, y) ∈ G.P → b ∉ G.win x y → (ρ x * M b y).trace = 0)

/-- A perfect classical strategy with four possible messages: an encoding `f` into `{1,2,3,4}` and
a decoding `g` that never produces a non-winning output on a tested pair. -/
def Game.HasPerfectClassical (G : Game) : Prop :=
  ∃ (f : G.X → Fin 4) (g : Fin 4 → Fin 2 → G.B),
    ∀ x y, (x, y) ∈ G.P → g (f x) y ∈ G.win x y

/-- There is a game with a perfect dimension-four quantum strategy and no perfect classical
strategy with four possible messages. -/
theorem main : ∃ G : Game, G.HasPerfectQuantum ∧ ¬ G.HasPerfectClassical := by
  sorry

end OMA.Physics.two_input_perfect_ququart_advantage
