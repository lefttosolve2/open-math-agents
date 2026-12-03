import Mathlib

/-!
# OEIS A384193: spatial periodicity in the rule-210 triangular automaton

Sources:
* https://lefttosolve.com/p/oeis-a384193
* https://oeis.org/A384193

The OEIS comment does not specify the width of the periodic region or how
frequently it occurs. We give an explicit finite-band predicate and one
nonvacuous interpretation of the conjecture. This is not temporal periodicity.

Credit: statement supplied by the problem owner.
-/

namespace OMA.S_oeis_a384193

/-- An upward triangle `(x,y)` shares edges with the downward triangles at
`(x,y), (x-1,y), (x,y-1)`; the reverse incidences determine the other cases. -/
inductive Orientation where
  | up | down
  deriving DecidableEq

private def bit (b : Bool) : Nat := if b then 1 else 0

/-- Rule 210 flips a cell exactly when one of its three neighbors is on. -/
def rule210 (self a b c : Bool) : Bool :=
  if bit a + bit b + bit c = 1 then !self else self

/-- Initial condition: just the upward triangle at the origin is on. -/
def cell : Nat → Orientation → Int → Int → Bool
  | 0, .up, x, y => (x == 0) && (y == 0)
  | 0, .down, _, _ => false
  | t + 1, .up, x, y =>
    rule210 (cell t .up x y) (cell t .down x y)
      (cell t .down (x - 1) y) (cell t .down x (y - 1))
  | t + 1, .down, x, y =>
    rule210 (cell t .down x y) (cell t .up x y)
      (cell t .up (x + 1) y) (cell t .up x (y + 1))

/-- One ray parallel to a side of the origin triangle. Offset zero is the
origin and gives the least significant bit of the OEIS integer. -/
def sliceBit (t i : Nat) : Bool :=
  cell t (if i % 2 = 0 then .up else .down) (Int.ofNat (i / 2)) 0

/-- Encode the first `t+1` cells. Each update can propagate at most one edge. -/
def a (t : Nat) : Nat :=
  (List.range (t + 1)).foldl
    (fun acc i => if sliceBit t i then acc + 2 ^ i else acc) 0

/-- The band consists of `copies` whole blocks of length `period`, all
identical. The first block contains both bit values, excluding trivial
constant bands. All indices must lie inside the time-`t` slice. -/
def repeatedBand (t start period copies : Nat) : Prop :=
  0 < period ∧ 2 ≤ copies ∧ start + copies * period ≤ t + 1 ∧
    (∃ i : Nat, i < period ∧ sliceBit t (start + i) = true) ∧
    (∃ i : Nat, i < period ∧ sliceBit t (start + i) = false) ∧
    ∀ block i : Nat, block < copies → i < period →
      sliceBit t (start + block * period + i) = sliceBit t (start + i)

/-- A minimal finite reading: at some time there are two adjacent copies
of one nonconstant block whose length is a positive multiple of 12288.
Use `minTime` to state how late the witness must be. -/
def hasExactSpatialRepeat (minTime : Nat) : Prop :=
  ∃ period t start : Nat, 12288 ∣ period ∧ minTime ≤ t ∧
    repeatedBand t start period 2

/-- Stronger reading proposed here: one positive block length divisible by
12288 works for arbitrarily many complete repetitions at arbitrarily late
times. The position of the band may vary. It need not have least period
`period`. -/
def spatialPeriodicityConjecture : Prop :=
  ∃ period : Nat, 0 < period ∧ 12288 ∣ period ∧
    ∀ minTime copies : Nat, 2 ≤ copies →
      ∃ t start : Nat, minTime ≤ t ∧ repeatedBand t start period copies

/-- The local rule and the coordinate/bit-order convention against the
first nine terms of the OEIS data. -/
lemma sample_values :
    (List.range 9).map a = [1, 3, 5, 13, 17, 59, 81, 219, 257] := by
  decide

/-- The OEIS conjecture, stated as a proposition. -/
theorem main : spatialPeriodicityConjecture := by
  sorry

end OMA.S_oeis_a384193
