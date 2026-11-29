import OMAStatements.S_mo_514521
import Mathlib

/-!
The statement is false: from the initial position neither player can force a win, so optimal
play does not terminate.

The proof is a certificate. Retrograde analysis of the 2500 positions gives the set `W` of
positions where the player to move can force a win (536 positions), and the set `L` where the
opponent can (164 positions). They are encoded as bit masks `WM`, `LM` indexed by `idx`. Finite
checks (`decide`) show that `(W, L)` is closed under the four rules defining `Forced`:
* `P1`: if the opponent is dead and the mover is alive, the position is in `W`;
* `P2a`, `P2s`: a position with a move (an attack or a special move) into `L` is in `W`;
* `P3`: a dead mover is in `L`;
* `P4`: a position with both players alive and not in `L` has a move to a position outside `W`.
By induction on the derivation, `Forced true s → s ∈ W` and `Forced false s → s ∈ L`. The initial
position is in neither set (it is one of the 1800 drawn positions).
-/

namespace OMA.P514521

open OMA.S_mo_514521

/-- Index of a position in `0, …, 2499`. -/
def idx (s : Pos) : ℕ :=
  ((((s.me.1.val * 5 + s.me.2.val) * 5 + s.you.1.val) * 5 + s.you.2.val) * 2 +
    (if s.meSpecial then 1 else 0)) * 2 + (if s.youSpecial then 1 else 0)

/-- Bit mask of the positions won by the player to move. -/
def WM : ℕ :=
  3584230023724346459655695491878265813936666110703501098940112242917116415316435562306681559264549747441273193123208638962486439523335331090566769139030172955742607390349598597155415369972981350062459535799443660852521372841909624431382317961518153536145226554463122566219847652801586666091101131228225920429737126319239080637225341817568350103447329165344029170447421337257863034306019891936742107344385820265410829340372703068917334228615831033554563506479938569828157461971887353055910641884695183997875940154684905649807662250827268540066043313315361982783519129443119095755042029162543486038089382590547594567597410825292225251275518035625464109051753533535441992367316270808636882073129823827493430635658553979790256050694313252397214339170304

/-- Bit mask of the positions lost by the player to move. -/
def LM : ℕ :=
  389318955630601501841004651536437443638186863555887867976480546129856251593243917970193780988019952384355521842884336495915939603202728564273519264515960931609931487936977473247746970943204837615711732989378083393826159660793478186680951569167770367476851951420376207975261518685962117219486674606585269170447038202989513009103954648618430418909260410572495065319850721731674628344904587269298693538479279398659878613077857610312332856546213948913159557249458595338612716995881236735113010441197702726304768990601713249355152549671695604514377875892531758200445272731362476069677240543142853435995727971747690509762559

/-- The player to move can force a win. -/
def inW (s : Pos) : Bool := Nat.testBit WM (idx s)

/-- The opponent can force a win. -/
def inL (s : Pos) : Bool := Nat.testBit LM (idx s)

/-- Result of an attack. -/
def attackPos (s : Pos) (i j : Fin 2) : Pos :=
  ⟨bump s.you j (hand s.me i), s.me, s.youSpecial, false⟩

/-- Result of a special move. -/
def specialPos (s : Pos) (c d : ZMod 5) : Pos := ⟨s.you, (c, d), s.youSpecial, true⟩

lemma P1 : ∀ s : Pos, s.you = (0, 0) → s.me ≠ (0, 0) → inW s = true := by
  intro s
  rcases s with ⟨⟨a, b⟩, ⟨c, d⟩, ms, ys⟩
  revert a b c d ms ys
  decide +kernel

lemma P3 : ∀ s : Pos, s.me = (0, 0) → inL s = true := by
  intro s
  rcases s with ⟨⟨a, b⟩, ⟨c, d⟩, ms, ys⟩
  revert a b c d ms ys
  decide +kernel

lemma P2a : ∀ (s : Pos) (i j : Fin 2), s.me ≠ (0, 0) → s.you ≠ (0, 0) → hand s.me i ≠ 0 →
    hand s.you j ≠ 0 → inL (attackPos s i j) = true → inW s = true := by
  intro s
  rcases s with ⟨⟨a, b⟩, ⟨c, d⟩, ms, ys⟩
  revert a b c d ms ys
  decide +kernel

lemma P2s : ∀ (s : Pos) (c d : ZMod 5), s.me ≠ (0, 0) → s.you ≠ (0, 0) → s.meSpecial = false →
    c + d = s.me.1 + s.me.2 → ¬ ((c, d) = s.me ∨ (d, c) = s.me) →
    inL (specialPos s c d) = true → inW s = true := by
  intro s
  rcases s with ⟨⟨a, b⟩, ⟨c, d⟩, ms, ys⟩
  revert a b c d ms ys
  decide +kernel

lemma P4 : ∀ s : Pos, s.me ≠ (0, 0) → s.you ≠ (0, 0) → inL s = false →
    (∃ i j : Fin 2, hand s.me i ≠ 0 ∧ hand s.you j ≠ 0 ∧ inW (attackPos s i j) = false) ∨
    (∃ c d : ZMod 5, s.meSpecial = false ∧ c + d = s.me.1 + s.me.2 ∧
      ¬ ((c, d) = s.me ∨ (d, c) = s.me) ∧ inW (specialPos s c d) = false) := by
  intro s
  rcases s with ⟨⟨a, b⟩, ⟨c, d⟩, ms, ys⟩
  revert a b c d ms ys
  decide +kernel

lemma start_draw : inW start = false ∧ inL start = false := by decide +kernel

/-- The labels predicted by the certificate. -/
def lab : Bool → Pos → Prop
  | true, s => inW s = true
  | false, s => inL s = true

lemma sound {b : Bool} {s : Pos} (h : Forced b s) : lab b s := by
  induction h with
  | oppDead s hy hm => exact P1 s hy hm
  | move s t hst _ ih =>
    have ih' : inL t = true := ih
    show inW s = true
    cases hst with
    | attack i j h1 h2 h3 h4 => exact P2a s i j h1 h2 h3 h4 ih'
    | special c d h1 h2 h3 h4 h5 => exact P2s s c d h1 h2 h3 h4 h5 ih'
  | dead s h => exact P3 s h
  | allMoves s h1 h2 _ ih =>
    show inL s = true
    by_contra hL
    rcases P4 s h1 h2 (by simpa using hL) with ⟨i, j, hi, hj, hw⟩ | ⟨c, d, h3, h4, h5, hw⟩
    · have hw' : inW (attackPos s i j) = true := ih _ (Step.attack s i j h1 h2 hi hj)
      rw [hw] at hw'
      exact Bool.false_ne_true hw'
    · have hw' : inW (specialPos s c d) = true := ih _ (Step.special s c d h1 h2 h3 h4 h5)
      rw [hw] at hw'
      exact Bool.false_ne_true hw'

end OMA.P514521

open OMA.P514521 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514521.main) := by
  rintro (h | h)
  · have h1 : inW OMA.S_mo_514521.start = true := sound h
    rw [start_draw.1] at h1
    exact Bool.false_ne_true h1
  · have h1 : inL OMA.S_mo_514521.start = true := sound h
    rw [start_draw.2] at h1
    exact Bool.false_ne_true h1
