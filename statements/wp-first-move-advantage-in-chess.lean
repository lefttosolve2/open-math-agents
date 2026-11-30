import Mathlib

/-!
# Outcome of perfectly played chess

Source: https://en.wikipedia.org/wiki/first-move_advantage_in_chess
Credit: @dhillonv10

The source: "The game of chess is not solved, meaning it has not been determined with certainty
whether a perfectly played game would end in a win for White, a draw, or even a win for Black."
It also records the consensus, held since Steinitz (1889), that White's first-move advantage is
"not one large enough to win with perfect play", i.e. that perfect play leads to a draw.
Following the brief (state the conjectured answer when the source gives one), `main` states that
chess is a draw: neither White nor Black can force checkmate from the initial position.

## Rules

The rules are the FIDE Laws of Chess (basic rules of play, Articles 1-5 and 9):
moves of the pieces, castling, en passant, promotion, check; the game ends with checkmate
(Art. 5.1.1), stalemate (5.2.1), a dead position (5.2.2), threefold repetition (9.2) or the
fifty-move rule (9.3), with fivefold repetition and the seventy-five-move rule (9.6) as special
cases of the last two.

Modelling choices, each of which does not change whether a side can force a win:
* Threefold repetition and the fifty-move rule are claims (Art. 9.2, 9.3), but each may be claimed
  both by the player about to make the move that completes it (by announcing that move) and by the
  opponent, who then has the move. So the defending side can always claim, the attacking side never
  wants to, and a side can force a win under the claim rules iff it can force a win when these
  draws are automatic. We make them automatic. Checkmate takes precedence (Art. 5.1.1, 9.6).
* Positions are the same for repetition (Art. 9.2.2) when the same player has the move, the same
  pieces occupy the same squares, the castling rights agree and the same en passant captures are
  legal.
* Draw by agreement, resignation and the clock are not part of perfect play and are omitted.

Squares are pairs (file, rank) with `0` the a-file and rank `0` White's first rank.
Validation: the move rules below were checked by evaluating these very definitions in Lean
against an independent move generator: the standard perft test positions (castling, en passant,
promotion, pins) and 390 random game positions agree exactly. The repetition, fifty-move and
same-position rules were tested on hand-made games.

A side *forces a win* when it has a strategy that checkmates the opponent against every
defence (the least fixed point below, so the win is reached in finitely many moves).
-/

namespace OMA.S_wp_first_move_advantage_in_chess

inductive Color where
  | white
  | black
  deriving DecidableEq

inductive PieceType where
  | pawn
  | knight
  | bishop
  | rook
  | queen
  | king
  deriving DecidableEq

inductive Side where
  | kingside
  | queenside
  deriving DecidableEq

/-- The other colour. -/
def Color.opp : Color → Color
  | white => black
  | black => white

/-- The direction in which a pawn of this colour moves (in ranks). -/
def Color.forward : Color → ℤ
  | white => 1
  | black => -1

/-- The rank on which the pawns of this colour start. -/
def Color.pawnRank : Color → Fin 8
  | white => 1
  | black => 6

/-- The rank a pawn of this colour passes over when it advances two squares. -/
def Color.passRank : Color → Fin 8
  | white => 2
  | black => 5

/-- The rank on which the pieces of this colour start (and the pawns of the other colour promote). -/
def Color.backRank : Color → Fin 8
  | white => 0
  | black => 7

/-- The rank on which the pawns of this colour promote. -/
def Color.lastRank (c : Color) : Fin 8 := c.opp.backRank

/-- The file of the king after castling. -/
def Side.kingTo : Side → Fin 8
  | kingside => 6
  | queenside => 2

/-- The file of the castling rook before castling. -/
def Side.rookFrom : Side → Fin 8
  | kingside => 7
  | queenside => 0

/-- The file of the castling rook after castling. -/
def Side.rookTo : Side → Fin 8
  | kingside => 5
  | queenside => 3

abbrev Piece := Color × PieceType

/-- A square: (file, rank). -/
abbrev Square := Fin 8 × Fin 8

abbrev Board := Square → Option Piece

/-- File difference from `s` to `t`. -/
def fileDiff (s t : Square) : ℤ := (t.1 : ℤ) - (s.1 : ℤ)

/-- Rank difference from `s` to `t`. -/
def rankDiff (s t : Square) : ℤ := (t.2 : ℤ) - (s.2 : ℤ)

/-- `u` lies strictly between `s` and `t` on the rank, file or diagonal joining them. -/
def StrictlyBetween (s t u : Square) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (k : ℤ) < max |fileDiff s t| |rankDiff s t| ∧
    fileDiff s u = k * Int.sign (fileDiff s t) ∧ rankDiff s u = k * Int.sign (rankDiff s t)

/-- Every square strictly between `s` and `t` is empty. -/
def PathClear (b : Board) (s t : Square) : Prop :=
  ∀ u, StrictlyBetween s t u → b u = none

def RookLine (s t : Square) : Prop :=
  s ≠ t ∧ (fileDiff s t = 0 ∨ rankDiff s t = 0)

def BishopLine (s t : Square) : Prop :=
  s ≠ t ∧ |fileDiff s t| = |rankDiff s t|

def KnightJump (s t : Square) : Prop :=
  (|fileDiff s t| = 1 ∧ |rankDiff s t| = 2) ∨ (|fileDiff s t| = 2 ∧ |rankDiff s t| = 1)

def KingStep (s t : Square) : Prop :=
  s ≠ t ∧ |fileDiff s t| ≤ 1 ∧ |rankDiff s t| ≤ 1

/-- The piece `p`, standing on `s`, attacks the square `t` (Art. 3.1-3.7, 3.9). -/
def Attacks (b : Board) (p : Piece) (s t : Square) : Prop :=
  match p.2 with
  | .pawn => rankDiff s t = p.1.forward ∧ |fileDiff s t| = 1
  | .knight => KnightJump s t
  | .bishop => BishopLine s t ∧ PathClear b s t
  | .rook => RookLine s t ∧ PathClear b s t
  | .queen => (RookLine s t ∨ BishopLine s t) ∧ PathClear b s t
  | .king => KingStep s t

/-- The square `t` is attacked by a piece of colour `c`. -/
def Attacked (b : Board) (t : Square) (c : Color) : Prop :=
  ∃ s p, b s = some p ∧ p.1 = c ∧ Attacks b p s t

/-- The king of colour `c` is in check (Art. 3.9). -/
def InCheck (b : Board) (c : Color) : Prop :=
  ∃ s, b s = some (c, .king) ∧ Attacked b s c.opp

structure Position where
  board : Board
  /-- The player having the move. -/
  turn : Color
  /-- Castling rights: neither the king nor that rook has moved (nor has the rook been captured). -/
  castle : Color → Side → Bool
  /-- The square just passed over by a pawn advancing two squares on the previous move. -/
  ep : Option Square
  /-- Moves (by either player) since the last capture or pawn move. -/
  clock : ℕ

/-- A move: from `src` to `dst`, with the piece chosen on promotion. Castling is the king's
move of two squares. -/
structure Move where
  src : Square
  dst : Square
  promo : Option PieceType

/-- The moving player may castle on side `σ` with move `m` (Art. 3.8.2). -/
def CastleOK (p : Position) (σ : Side) (m : Move) : Prop :=
  m.src = (4, p.turn.backRank) ∧ m.dst = (σ.kingTo, p.turn.backRank) ∧
  p.castle p.turn σ = true ∧
  p.board (4, p.turn.backRank) = some (p.turn, .king) ∧
  p.board (σ.rookFrom, p.turn.backRank) = some (p.turn, .rook) ∧
  (∀ f : Fin 8, min 4 σ.rookFrom < f → f < max 4 σ.rookFrom →
    p.board (f, p.turn.backRank) = none) ∧
  ¬ InCheck p.board p.turn ∧
  -- the square the king crosses; the square it lands on is covered by `Legal`
  ¬ Attacked p.board (σ.rookTo, p.turn.backRank) p.turn.opp

/-- A pawn move of the moving player (Art. 3.7). -/
def PawnMove (p : Position) (m : Move) : Prop :=
  (fileDiff m.src m.dst = 0 ∧ rankDiff m.src m.dst = p.turn.forward ∧ p.board m.dst = none) ∨
  (fileDiff m.src m.dst = 0 ∧ rankDiff m.src m.dst = 2 * p.turn.forward ∧
    m.src.2 = p.turn.pawnRank ∧ p.board m.dst = none ∧ PathClear p.board m.src m.dst) ∨
  (rankDiff m.src m.dst = p.turn.forward ∧ |fileDiff m.src m.dst| = 1 ∧
    ((∃ q, p.board m.dst = some q ∧ q.1 = p.turn.opp) ∨ p.ep = some m.dst))

/-- `m` obeys the rules of movement for the player having the move, ignoring whether it leaves
that player's own king in check. -/
def PseudoLegal (p : Position) (m : Move) : Prop :=
  ∃ k, p.board m.src = some (p.turn, k) ∧
    (∀ q, p.board m.dst = some q → q.1 ≠ p.turn) ∧
    (if k = .pawn ∧ m.dst.2 = p.turn.lastRank then
      ∃ k', m.promo = some k' ∧ k' ≠ .pawn ∧ k' ≠ .king
     else m.promo = none) ∧
    match k with
    | .pawn => PawnMove p m
    | .king => KingStep m.src m.dst ∨ ∃ σ, CastleOK p σ m
    | k => Attacks p.board (p.turn, k) m.src m.dst

/-- The position after playing `m`. -/
def Position.play (p : Position) (m : Move) : Position :=
  let c := p.turn
  let mover := p.board m.src
  let isPawn := mover = some (c, .pawn)
  let isCastle := mover = some (c, .king) ∧ |fileDiff m.src m.dst| = 2
  let σ : Side := if m.dst.1 = 6 then .kingside else .queenside
  let isEP := isPawn ∧ fileDiff m.src m.dst ≠ 0 ∧ p.board m.dst = none
  let placed : Option Piece :=
    match m.promo with
    | some k => some (c, k)
    | none => mover
  { board := fun s =>
      if s = m.dst then placed
      else if s = m.src then none
      else if isEP ∧ s = (m.dst.1, m.src.2) then none
      else if isCastle ∧ s = (σ.rookTo, c.backRank) then some (c, .rook)
      else if isCastle ∧ s = (σ.rookFrom, c.backRank) then none
      else p.board s
    turn := c.opp
    castle := fun c' τ =>
      p.castle c' τ &&
        !(decide (m.src = (4, c'.backRank)) || decide (m.dst = (4, c'.backRank)) ||
          decide (m.src = (τ.rookFrom, c'.backRank)) || decide (m.dst = (τ.rookFrom, c'.backRank)))
    ep := if isPawn ∧ |rankDiff m.src m.dst| = 2 then
        some (m.src.1, c.passRank)
      else none
    clock := if isPawn ∨ p.board m.dst ≠ none then 0 else p.clock + 1 }

/-- A legal move: it obeys the rules of movement and does not leave the mover's king in check
(Art. 3.9, 3.10). -/
def Legal (p : Position) (m : Move) : Prop :=
  PseudoLegal p m ∧ ¬ InCheck (p.play m).board p.turn

/-- The player having the move is checkmated (Art. 1.4.1). -/
def IsCheckmate (p : Position) : Prop :=
  InCheck p.board p.turn ∧ ∀ m, ¬ Legal p m

/-- The player having the move is stalemated (Art. 5.2.1). -/
def IsStalemate (p : Position) : Prop :=
  ¬ InCheck p.board p.turn ∧ ∀ m, ¬ Legal p m

/-- One legal move leads from `p` to `q`. -/
def Step (p q : Position) : Prop :=
  ∃ m, Legal p m ∧ q = p.play m

/-- A dead position: no series of legal moves leads to checkmate (Art. 5.2.2). -/
def IsDead (p : Position) : Prop :=
  ¬ ∃ q, Relation.ReflTransGen Step p q ∧ IsCheckmate q

/-- An en passant capture onto `s` is legal in `p`. -/
def EnPassantAvailable (p : Position) (s : Square) : Prop :=
  p.ep = some s ∧ ∃ m, m.dst = s ∧ fileDiff m.src m.dst ≠ 0 ∧
    p.board m.src = some (p.turn, .pawn) ∧ Legal p m

/-- The same position, for repetition (Art. 9.2.2). -/
def SamePosition (p q : Position) : Prop :=
  p.board = q.board ∧ p.turn = q.turn ∧ p.castle = q.castle ∧
    ∀ s, EnPassantAvailable p s ↔ EnPassantAvailable q s

structure GameState where
  pos : Position
  /-- Every position of the game so far, the current one first. -/
  history : List Position

def GameState.next (g : GameState) (m : Move) : GameState :=
  ⟨g.pos.play m, g.pos.play m :: g.history⟩

/-- The current position has appeared at least three times (Art. 9.2, 9.6.1). -/
def GameState.Threefold (g : GameState) : Prop :=
  ∃ l : List Position, l.Sublist g.history ∧ l.length = 3 ∧ ∀ q ∈ l, SamePosition q g.pos

/-- The game is drawn in the current position (checkmate takes precedence). -/
def GameState.Drawn (g : GameState) : Prop :=
  ¬ IsCheckmate g.pos ∧
    (IsStalemate g.pos ∨ IsDead g.pos ∨ g.Threefold ∨ 100 ≤ g.pos.clock)

/-- The game goes on: the player having the move must move. -/
def GameState.Ongoing (g : GameState) : Prop :=
  ¬ IsCheckmate g.pos ∧ ¬ g.Drawn

/-- The pieces on the first rank, from the a-file to the h-file. -/
def initialRank : Fin 8 → PieceType :=
  ![.rook, .knight, .bishop, .queen, .king, .bishop, .knight, .rook]

def initialBoard : Board := fun s =>
  if s.2 = 0 then some (.white, initialRank s.1)
  else if s.2 = 1 then some (.white, .pawn)
  else if s.2 = 6 then some (.black, .pawn)
  else if s.2 = 7 then some (.black, initialRank s.1)
  else none

def initialPosition : Position :=
  ⟨initialBoard, .white, fun _ _ => true, none, 0⟩

def initialState : GameState :=
  ⟨initialPosition, [initialPosition]⟩

/-- Player `c` can force a win from `g`: whatever the opponent does, `c` checkmates them. -/
inductive ForcesWin (c : Color) : GameState → Prop where
  | checkmate (g : GameState) (hturn : g.pos.turn = c.opp) (hmate : IsCheckmate g.pos) :
      ForcesWin c g
  | move (g : GameState) (hon : g.Ongoing) (hturn : g.pos.turn = c) (m : Move)
      (hm : Legal g.pos m) (hwin : ForcesWin c (g.next m)) : ForcesWin c g
  | reply (g : GameState) (hon : g.Ongoing) (hturn : g.pos.turn = c.opp)
      (hwin : ∀ m, Legal g.pos m → ForcesWin c (g.next m)) : ForcesWin c g

/-- Chess is a draw: with perfect play neither White nor Black can force a win. -/
theorem main : ¬ ForcesWin .white initialState ∧ ¬ ForcesWin .black initialState := by
  sorry

end OMA.S_wp_first_move_advantage_in_chess
