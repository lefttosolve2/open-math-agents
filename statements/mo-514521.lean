import Mathlib

/-!
# Does optimal play in the finger game "1 + 1" (modulo 5) terminate?

Source: https://mathoverflow.net/questions/514521

Two players each have two hands, holding values in `ℤ/5ℤ`; initially every hand holds `1`.
On a turn the player to move does one of the following.

* Attack: pick one of their own hands with value `x ≠ 0` and one of the opponent's hands with
  value `y ≠ 0`; the opponent's hand becomes `y + x` (mod 5). A hand with value `0` is dead.
* Special move: replace their own pair `(a₁, a₂)` by any pair `(a₁', a₂')` in `ℤ/5ℤ` with
  `a₁' + a₂' = a₁ + a₂` and `{a₁', a₂'} ≠ {a₁, a₂}`. After using it, the same player may not use
  the special move on their next turn.

A player both of whose hands are `0` loses. The question asks whether, under optimal play from
the initial position, the game terminates after finitely many moves, or whether it cycles.

Conventions:
* A position records the hands of the player to move (`me`), those of the opponent (`you`), and
  whether each of them used the special move on their most recent turn. After a move the roles
  swap.
* The special move may revive a dead hand; the rules only forbid using it twice in a row.
* `Forced true s` means the player to move in `s` can force a win, and `Forced false s` means the
  opponent can force a win. Optimal play terminates exactly when one of the players can force a
  win, so `main` states that the game terminates; an infinite (cycling) game under optimal play
  corresponds to `¬ main`.
* The source also asks about the literature and about general moduli; these parts are not
  formalised.
-/

namespace OMA.S_mo_514521

/-- A position of the game, from the point of view of the player to move. -/
structure Pos where
  /-- The two hands of the player to move. -/
  me : ZMod 5 × ZMod 5
  /-- The two hands of the opponent. -/
  you : ZMod 5 × ZMod 5
  /-- Whether the player to move used the special move on their previous turn. -/
  meSpecial : Bool
  /-- Whether the opponent used the special move on their previous turn. -/
  youSpecial : Bool

/-- Hand number `i` of a pair of hands. -/
def hand (h : ZMod 5 × ZMod 5) (i : Fin 2) : ZMod 5 :=
  if i = 0 then h.1 else h.2

/-- Add `x` to hand number `j` of a pair of hands. -/
def bump (h : ZMod 5 × ZMod 5) (j : Fin 2) (x : ZMod 5) : ZMod 5 × ZMod 5 :=
  if j = 0 then (h.1 + x, h.2) else (h.1, h.2 + x)

/-- `Step s t`: the player to move in `s` has a legal move leading to `t` (where it is then the
opponent's turn). No move is possible once some player has lost. -/
inductive Step : Pos → Pos → Prop
  | attack (s : Pos) (i j : Fin 2) : s.me ≠ (0, 0) → s.you ≠ (0, 0) →
      hand s.me i ≠ 0 → hand s.you j ≠ 0 →
      Step s ⟨bump s.you j (hand s.me i), s.me, s.youSpecial, false⟩
  | special (s : Pos) (c d : ZMod 5) : s.me ≠ (0, 0) → s.you ≠ (0, 0) →
      s.meSpecial = false → c + d = s.me.1 + s.me.2 → ¬ ((c, d) = s.me ∨ (d, c) = s.me) →
      Step s ⟨s.you, (c, d), s.youSpecial, true⟩

/-- `Forced true s`: the player to move can force a win from `s`;
`Forced false s`: the opponent can force a win from `s`. -/
inductive Forced : Bool → Pos → Prop
  | oppDead (s : Pos) : s.you = (0, 0) → s.me ≠ (0, 0) → Forced true s
  | move (s t : Pos) : Step s t → Forced false t → Forced true s
  | dead (s : Pos) : s.me = (0, 0) → Forced false s
  | allMoves (s : Pos) : s.me ≠ (0, 0) → s.you ≠ (0, 0) →
      (∀ t, Step s t → Forced true t) → Forced false s

/-- The initial position: all four hands hold `1`, and no special move has been used. -/
def start : Pos := ⟨(1, 1), (1, 1), false, false⟩

/-- Under optimal play the game terminates: one of the two players can force a win. -/
theorem main : Forced true start ∨ Forced false start := by
  sorry

end OMA.S_mo_514521
