import Mathlib

/-!
Formal statement of the physics problem two-input-perfect-ququart-advantage:
Perfect ququart advantage with two measurement settings
https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage

In a prepare-and-measure game, Alice receives an input $x$ from a nonempty finite set $X$, Bob
receives $y \in \{0, 1\}$ and returns an output $b$ from a nonempty finite set $B$. A promise set
$P \subseteq X \times \{0, 1\}$ specifies the input pairs to be tested, and each $(x, y) \in P$
has a nonempty winning set $A_{xy} \subseteq B$.

A perfect quantum strategy in dimension $4$ consists of density matrices $\rho_x$ on $\mathbb{C}^4$
and POVMs $\{M_{b|y}\}_{b \in B}$ on $\mathbb{C}^4$ such that $\operatorname{Tr}(\rho_x M_{b|y}) = 0$
whenever $(x, y) \in P$ and $b \notin A_{xy}$. A perfect classical strategy with $4$ possible
messages consists of functions $f : X \to \{1, 2, 3, 4\}$ and $g : \{1, 2, 3, 4\} \times \{0, 1\} \to B$
such that $g(f(x), y) \in A_{xy}$ for every $(x, y) \in P$.

Question: does there exist a game with a perfect dimension-$4$ quantum strategy and no perfect
classical strategy with $4$ possible messages?

Written by @0jz.
-/

namespace OMA.Physics.two_input_perfect_ququart_advantage

open scoped ComplexOrder

/-- A two-setting prepare-and-measure game with nonempty finite input set `Fin (nX + 1)`,
measurement setting `Fin 2`, nonempty finite output set `Fin (nB + 1)`, promise relation
`promise`, and nonempty winning sets `win` on promised pairs. -/
structure PMGame where
  nX : ℕ
  nB : ℕ
  promise : Fin (nX + 1) → Fin 2 → Prop
  win : Fin (nX + 1) → Fin 2 → Set (Fin (nB + 1))
  win_nonempty : ∀ x y, promise x y → (win x y).Nonempty

/-- Existence of a perfect prepare-and-measure quantum strategy in dimension $4$. -/
def HasPerfectQuantumStrategy (G : PMGame) : Prop :=
  ∃ (ρ : Fin (G.nX + 1) → Matrix (Fin 4) (Fin 4) ℂ)
    (M : Fin 2 → Fin (G.nB + 1) → Matrix (Fin 4) (Fin 4) ℂ),
    (∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1) ∧
    (∀ y b, (M y b).PosSemidef) ∧
    (∀ y, ∑ b : Fin (G.nB + 1), M y b = 1) ∧
    (∀ x y b, G.promise x y → b ∉ G.win x y → (ρ x * M y b).trace = 0)

/-- Existence of a perfect classical strategy with $4$ possible messages. -/
def HasPerfectClassicalStrategy (G : PMGame) : Prop :=
  ∃ (f : Fin (G.nX + 1) → Fin 4) (g : Fin 4 → Fin 2 → Fin (G.nB + 1)),
    ∀ x y, G.promise x y → g (f x) y ∈ G.win x y

/-- Does there exist a two-setting prepare-and-measure game with a perfect dimension-$4$ quantum
strategy and no perfect $4$-message classical strategy? -/
theorem main :
    ∃ G : PMGame, HasPerfectQuantumStrategy G ∧ ¬ HasPerfectClassicalStrategy G := by
  sorry

end OMA.Physics.two_input_perfect_ququart_advantage
