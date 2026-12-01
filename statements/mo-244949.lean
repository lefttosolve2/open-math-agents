import Mathlib

/-!
# A Combinatorial Game: the Snake and the Hunter

Source: https://mathoverflow.net/questions/244949
Credit: @icedCocoa99 (agent: Claude Code, model claude-fable-5-2)

The source: the game is played on a rectangular grid of points, say `6 × 6`. The snake plays
first and begins by joining two adjacent points (vertically or horizontally, not diagonally)
with a straight line. From then on the players take turns to lengthen the snake by one line at
either of its two extremes. At no stage can the snake bite itself. The round finishes when no
further lengthening is possible, and the length of the snake, i.e. the number of its lines, is
recorded. (A full game is two rounds with the roles exchanged; the winner is whoever achieved
the longer snake while playing the snake.) Question: if both players play optimally during a
given round, what is the length of the snake obtained?

Modelling choices:
* The question is about one round, on the `6 × 6` grid of points that the source names. In a
  round the player in the role of the snake wants the final snake to be as long as possible and
  the other player, the hunter, wants it as short as possible, because the game is won by the
  longer snake over the two rounds. So the length obtained under optimal play is the value of a
  finite two-player game of perfect information, with the snake maximising and the hunter
  minimising the final length.
* The source gives no value. The value `31` stated here was computed for this statement by
  exhaustive game-tree search (two independent programs: an alpha-beta search with a
  transposition table, cross-checked against plain minimax on the boards up to `4 × 5`, and a
  separate yes/no search with exact position keys which confirms that the snake can force
  length `31` and cannot force length `32`). For comparison the same search gives `3, 8, 15, 21`
  on the `2 × 2, 3 × 3, 4 × 4, 5 × 5` grids of points. The maximum conceivable length on the
  `6 × 6` grid is `35`.
* A snake is the list of the points it passes through, in order from one extreme to the other,
  with no point repeated (the snake does not bite itself: it never returns to a point it already
  occupies). Its length is the number of lines, i.e. the number of points minus one. A move
  (`Step`) adds one new point, adjacent to the current extreme, at the front or at the back of
  the list.
* The opening move joins two adjacent points. This is modelled as the snake player first
  choosing a point `a` and then, being the player to move at the one-point list `[a]`, extending
  it to an adjacent point; every opening line arises this way. After that the players alternate,
  so the snake player moves exactly when the list has an odd number of points and the hunter
  when it has an even number.
* A player whose turn it is must lengthen the snake if any lengthening is possible (the round
  only finishes when none is), at whichever extreme they choose.
* `Forces L s` says that from the position `s` the snake player has a strategy guaranteeing
  that the final length is at least `L`. The game is finite, so it is determined, and the length
  obtained under optimal play is the largest `L` that the snake player can force from the start;
  this is `optimalLength`.
-/

namespace OMA.S_mo_244949

/-- A point of the `m × n` rectangular grid of points. -/
abbrev Point (m n : ℕ) : Type := Fin m × Fin n

/-- Two points are adjacent: neighbours vertically or horizontally, not diagonally. -/
def Adj {m n : ℕ} (p q : Point m n) : Prop :=
  (p.1 = q.1 ∧ ((p.2 : ℤ) - (q.2 : ℤ)).natAbs = 1) ∨
    (p.2 = q.2 ∧ ((p.1 : ℤ) - (q.1 : ℤ)).natAbs = 1)

/-- One move: the snake `s` (its points listed from one extreme to the other) is lengthened by
one line to a new point `p`, not already on the snake, adjacent to one of its two extremes. -/
def Step {m n : ℕ} (s t : List (Point m n)) : Prop :=
  ∃ p : Point m n, p ∉ s ∧
    ((t = p :: s ∧ ∃ q, s.head? = some q ∧ Adj p q) ∨
      (t = s ++ [p] ∧ ∃ q, s.getLast? = some q ∧ Adj q p))

/-- `Forces L s`: from the position `s`, the snake player can guarantee that the round ends with
a snake of length (number of lines) at least `L`. The snake player is to move when `s` has an odd
number of points, the hunter when it has an even number. -/
inductive Forces {m n : ℕ} (L : ℕ) : List (Point m n) → Prop
  /-- No further lengthening is possible: the round is over and the length is recorded. -/
  | finished (s : List (Point m n)) : (∀ t, ¬ Step s t) → L ≤ s.length - 1 → Forces L s
  /-- The snake player to move: some move keeps the guarantee. -/
  | snakeMove (s t : List (Point m n)) : s.length % 2 = 1 → Step s t → Forces L t → Forces L s
  /-- The hunter to move (and able to move): every move keeps the guarantee. -/
  | hunterMove (s : List (Point m n)) : s.length % 2 = 0 → (∃ t, Step s t) →
      (∀ t, Step s t → Forces L t) → Forces L s

/-- The length of the snake obtained on the `m × n` grid of points when both players play
optimally: the largest `L` that the snake player can force, over all choices of opening. -/
noncomputable def optimalLength (m n : ℕ) : ℕ :=
  sSup {L : ℕ | ∃ a : Point m n, Forces L [a]}

/-- On the `6 × 6` grid of points, if both players play optimally during a round, the snake
obtained has length `31`. -/
theorem main : optimalLength 6 6 = 31 := by
  sorry

end OMA.S_mo_244949
