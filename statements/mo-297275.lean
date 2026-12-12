import Mathlib

/-!
# Recovering a wiring diagram from braid colorings

Source: https://mathoverflow.net/questions/297275 (Joseph O'Rourke)
Credit: @asternberg

Label the wires by their starting positions. Each event has its own
number, for instance by encoding the two wire names and the ordinal
of this crossing within the pair. Record a default choice of upper
wire a(e) and lower wire b(e). A wiring diagram gives a list of the
events in sweep order. Changes of sweep only interchange disjoint events.

Color with Z/8. An upper wire of color x sends an underpassing color y
to 2x-y. In lane coordinates the positive crossing is (2x-y,x).
These are braid operations. In wire coordinates the colors follow their
labels, so an event changes just the lower coordinate.

Independently reverse the over/under choice on up to two named events.
For distinct pairs with a common wire, a mixed difference of the four
responses, read on a wire exclusive to the second pair, recovers their
order. For the same wire pair the ordinal is already part of the label.
This recovers all orders along individual wires for every crossing bound
s. In fact the decoder works even for event schedules without the
geometric adjacency requirement. A single braid resolution can lose
the information through a braid relation, as Adam notes in the comments.
-/

namespace OMA.S_mo_297275
abbrev R := ZMod 8
abbrev Colors := ℕ → R
abbrev Triple := R × R × R

def gen (x : R × R) : R × R := (2*x.1-x.2,x.1)
def undo (x : R × R) : R × R := (x.2,2*x.2-x.1)
def leftB (x : Triple) : Triple := ((gen (x.1,x.2.1)).1,(gen (x.1,x.2.1)).2,x.2.2)
def rightB (x : Triple) : Triple := (x.1,gen x.2)

def touch (a b : ℕ → ℕ) (e r : ℕ) : Prop := r=a e ∨ r=b e

def pass (i j : ℕ) (x : Colors) : Colors :=
  fun r => if r=j then 2*x i-x j else x r

def run (a b : ℕ → ℕ) (S : Finset ℕ) : List ℕ → Colors → Colors
  | [], x => x
  | e :: w, x => run a b S w
    (if e ∈ S then pass (b e) (a e) x else pass (a e) (b e) x)

def earlier (e f : ℕ) (w : List ℕ) : Prop :=
  ∃ u v z : List ℕ, w = u ++ e :: (v ++ f :: z)

def probe (a b : ℕ → ℕ) (w : List ℕ) (e f k : ℕ) : R :=
  let x := fun r => if r=a e then (1:R) else 0
  run a b {e,f} w x k - run a b {e} w x k - (run a b {f} w x k - run a b ∅ w x k)

theorem main :
    ((∀ p, undo (gen p) = p ∧ gen (undo p) = p) ∧
      (∀ p, leftB (rightB (leftB p)) = rightB (leftB (rightB p))) ∧
      gen (gen (1,0)) ≠ (1,0)) ∧
    ∀ a b : ℕ → ℕ, (∀ e, a e ≠ b e) →
    (∀ S u v x e f, (∀ r, touch a b e r → ¬touch a b f r) →
      run a b S (u ++ e :: f :: v) x = run a b S (u ++ f :: e :: v) x) ∧
    (∀ w : List ℕ, w.Nodup → ∀ e ∈ w, ∀ f ∈ w, ∀ k,
      (∃ r, touch a b e r ∧ touch a b f r) →
      touch a b f k → ¬touch a b e k →
      (earlier e f w → probe a b w e f k = 4) ∧
      (¬earlier e f w → probe a b w e f k = 0) ∧
      (probe a b w e f k = 4 ↔ earlier e f w)) := by
  sorry

end OMA.S_mo_297275
