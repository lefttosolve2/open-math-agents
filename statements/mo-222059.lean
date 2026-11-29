import Mathlib

/-!
# Misere nim variant

Source: https://mathoverflow.net/questions/222059
Credit: @marcusbuffett

Question (MathOverflow 222059). There are `n` lists of objects. Players take turns choosing a
list and removing any number of consecutive elements from it; if they do not remove from one
of the endpoints, the list is split into two lists. In the "regular" version the last player to
remove an element wins; in the "misère" version the last player to remove an element loses. Is
there a name and a strategy for this game?

The answer on the question identifies the game with the octal game `0.777…` and says that its
strategy is the strategy of Nim, in both versions. `main` states this:
* normal play (the last player to remove an element wins): the player to move loses exactly
  when the Nim sum (bitwise xor) of the list lengths is `0`;
* misère play (the last player to remove an element loses): if every list has length at most
  `1`, the player to move loses exactly when the number of lists of length `1` is odd; otherwise
  the player to move loses exactly when the Nim sum of the lengths is `0`.

Conventions:
* Only the lengths of the lists matter, so a position is a multiset of natural numbers (empty
  lists, of length `0`, may be present and play no role).
* A move takes a list of length `a`, removes `a - b - c ≥ 1` consecutive elements, and leaves
  two lists of lengths `b` and `c` (one of them is empty when the removed block contains an
  endpoint).
* `Win p` / `Lose p` say that the player to move from `p` has a winning strategy / the opponent
  has one, defined inductively (every play is finite, since each move removes an element).
-/

namespace OMA.S_mo_222059

/-- One move: a list of length `a` is replaced by two lists of lengths `b`, `c` with `b + c < a`. -/
def Move (p q : Multiset ℕ) : Prop :=
  ∃ r : Multiset ℕ, ∃ a b c : ℕ, b + c < a ∧ p = a ::ₘ r ∧ q = b ::ₘ c ::ₘ r

/-- The Nim sum (bitwise xor) of the list lengths. -/
def nimSum (p : Multiset ℕ) : ℕ := p.fold (· ^^^ ·) 0

mutual
/-- Normal play: the player to move has a winning strategy. -/
inductive Win : Multiset ℕ → Prop
  | move {p q : Multiset ℕ} : Move p q → Lose q → Win p
/-- Normal play: every move leads to a position won by the next player to move. -/
inductive Lose : Multiset ℕ → Prop
  | intro {p : Multiset ℕ} : (∀ q, Move p q → Win q) → Lose p
end

mutual
/-- Misère play: the player to move has a winning strategy (with no move left, the opponent
removed the last element and lost). -/
inductive MWin : Multiset ℕ → Prop
  | terminal {p : Multiset ℕ} : (∀ q, ¬ Move p q) → MWin p
  | move {p q : Multiset ℕ} : Move p q → MLose q → MWin p
/-- Misère play: some move exists and every move leads to a position won by the next player. -/
inductive MLose : Multiset ℕ → Prop
  | intro {p q₀ : Multiset ℕ} : Move p q₀ → (∀ q, Move p q → MWin q) → MLose p
end

/-- The game is Nim in disguise: normal play loses exactly at Nim sum `0`, and misère play
follows the misère Nim rule. -/
theorem main :
    (∀ p : Multiset ℕ, Lose p ↔ nimSum p = 0) ∧
    (∀ p : Multiset ℕ, MLose p ↔
      if ∀ a ∈ p, a ≤ 1 then Odd (p.count 1) else nimSum p = 0) := by
  sorry

end OMA.S_mo_222059
