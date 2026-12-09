import Mathlib

/-!
Formal statement of the physics problem two-input-perfect-ququart-advantage:
Perfect ququart advantage with two measurement settings
https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim: there **is** a prepare-and-measure game with a perfect dimension-four quantum strategy and no
perfect classical strategy with four possible messages.

Conventions (from the problem's statement): Alice gets `x ∈ X` and sends one message; Bob gets `y ∈ {0,1}`
and outputs `b ∈ B`; the promise set `P ⊆ X × {0,1}` lists tested pairs, each with a nonempty winning set
`A_{xy} ⊆ B`. A perfect dimension-four quantum strategy is `ρ_x` positive semidefinite of trace one on `ℂ⁴`
and `M_{b|y}` positive semidefinite with `Σ_b M_{b|y} = I₄`, such that `Tr(ρ_x M_{b|y}) = 0` whenever
`(x,y) ∈ P` and `b ∉ A_{xy}`. A perfect classical strategy with four messages is `f : X → {1,2,3,4}` and
`g : {1,2,3,4} × {0,1} → B` with `g(f(x), y) ∈ A_{xy}` for every `(x,y) ∈ P`.
-/

namespace OMA.Physics.two_input_perfect_ququart_advantage

open scoped BigOperators Matrix
open Complex

/-- Operators on `ℂ⁴`. -/
abbrev Op := Matrix (Fin 4) (Fin 4) ℂ

/-- Positive semidefiniteness, stated directly as a quadratic form. -/
noncomputable def PosSemi (M : Op) : Prop :=
  M.IsHermitian ∧ ∀ x : Fin 4 → ℂ, 0 ≤ Complex.re (∑ i, starRingEnd ℂ (x i) * (∑ j, M i j * x j))

/-- A perfect dimension-four quantum strategy for the game `(P, A)`. -/
noncomputable def HasPerfectQuantum {X B : Type*} [Fintype X] [Fintype B]
    (P : Finset (X × Bool)) (A : X → Bool → Finset B) : Prop :=
  ∃ (rho : X → Op) (M : Bool → B → Op),
    (∀ x, PosSemi (rho x)) ∧
    (∀ x, (rho x).trace = 1) ∧
    (∀ y b, PosSemi (M y b)) ∧
    (∀ y, (∑ b, M y b) = 1) ∧
    (∀ (x : X) (y : Bool), (x, y) ∈ P → ∀ b : B, b ∉ A x y → ((rho x) * (M y b)).trace = 0)

/-- A perfect classical strategy with four possible messages. -/
noncomputable def HasPerfectClassical {X B : Type*} [Fintype B]
    (P : Finset (X × Bool)) (A : X → Bool → Finset B) : Prop :=
  ∃ (f : X → Fin 4) (g : Fin 4 → Bool → B),
    ∀ (x : X) (y : Bool), (x, y) ∈ P → g (f x) y ∈ A x y

/-- The winning sets are nonempty on the promise. -/
def PromiseNonempty {X B : Type*} (P : Finset (X × Bool)) (A : X → Bool → Finset B) : Prop :=
  ∀ (x : X) (y : Bool), (x, y) ∈ P → (A x y).Nonempty

/-- **The problem.** There is a game with a perfect dimension-four quantum strategy and no perfect classical
strategy with four possible messages. -/
theorem main :
    ∃ (X B : Type) (_ : Fintype X) (_ : Nonempty X) (_ : Fintype B) (_ : Nonempty B)
      (P : Finset (X × Bool)) (A : X → Bool → Finset B),
      PromiseNonempty P A ∧ HasPerfectQuantum P A ∧ ¬ HasPerfectClassical P A := by
  sorry

end OMA.Physics.two_input_perfect_ququart_advantage
