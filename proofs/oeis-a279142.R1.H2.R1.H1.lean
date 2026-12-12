import OMAReductions.R_oeis_a279142_R1_H2_R1

-- Step oeis-a279142.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a279142.R1.H2.R1
-- Credit: @para1lel

namespace Rule137Window

open OMA.S_oeis_a279142

-- The rectangle [-18,26] × [-18,18] contains the full dependency cone of
-- the nine cells at time 18. Each row uses 45 bits, so the origin is bit 828.
private def pos (x y : ℤ) : ℕ := (828 + x + 45 * y).toNat

-- The empty cell turns on iff no neighbor is on. An occupied cell stays
-- on iff an odd number of neighbors are on. See also @tarnhold's R1.
private def next (c e w n s : ℕ) : ℕ :=
  ((2 ^ 1665 - 1) ^^^ (c ||| e ||| w ||| n ||| s)) ||| (c &&& (e ^^^ w ^^^ n ^^^ s))

private def image : ℕ → ℕ
  | 0 => 2 ^ 828
  | t + 1 =>
    let v := image t
    next v (v >>> 1) (v <<< 1) (v >>> 45) (v <<< 45)

private theorem rule (c e w n s : Bool) :
    (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      ((true ^^ (c || e || w || n || s)) || (c && (e ^^ w ^^ n ^^ s))) := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

-- The margin shrinks by one each step. Possible wraparound of a shift
-- at the boundary never reaches a cell in the smaller rectangle.
private theorem correct (t : ℕ) (x y : ℤ)
    (hx : -18 + (t : ℤ) ≤ x) (hx' : x ≤ 26 - (t : ℤ))
    (hy : -18 + (t : ℤ) ≤ y) (hy' : y ≤ 18 - (t : ℤ)) :
    cell 137 t x y = (image t).testBit (pos x y) := by
  induction t generalizing x y with
  | zero =>
    rw [cell, image, Nat.testBit_two_pow]
    unfold pos
    simp only [decide_eq_decide]
    omega
  | succ t ih =>
    have atPrev (a b : ℤ) (ha : x-1 ≤ a) (ha' : a ≤ x+1)
        (hb : y-1 ≤ b) (hb' : b ≤ y+1) :
        cell 137 t a b = (image t).testBit (pos a b) :=
      ih a b (by omega) (by omega) (by omega) (by omega)
    have htop : pos x y < 1665 := by unfold pos; omega
    have hbottom : 45 ≤ pos x y := by unfold pos; omega
    simp only [cell, rule, image, next, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      decide_eq_true htop, decide_eq_true hbottom, decide_eq_true (show 1 ≤ pos x y by omega),
      Bool.true_and]
    rw [atPrev x y (by omega) (by omega) (by omega) (by omega),
      atPrev (x+1) y (by omega) (by omega) (by omega) (by omega),
      atPrev (x-1) y (by omega) (by omega) (by omega) (by omega),
      atPrev x (y+1) (by omega) (by omega) (by omega) (by omega),
      atPrev x (y-1) (by omega) (by omega) (by omega) (by omega),
      show pos (x+1) y = 1 + pos x y by unfold pos; omega,
      show pos (x-1) y = pos x y - 1 by unfold pos; omega,
      show pos x (y+1) = 45 + pos x y by unfold pos; omega,
      show pos x (y-1) = pos x y - 45 by unfold pos; omega]

private theorem axis : ∀ x : Fin 9,
    (image 18).testBit (pos x.val 0) = (image 12).testBit (pos x.val 0) := by
  decide +kernel

end Rule137Window

open Rule137Window in
theorem OMA.solution : OMA.R_oeis_a279142_R1_H2_R1.H1 := by
  intro t x h₁ h₂ hx
  have ht : t = 12 := by omega
  subst t
  rw [correct (12+6) x 0 (by omega) (by omega) (by omega) (by omega),
    correct 12 x 0 (by omega) (by omega) (by omega) (by omega)]
  exact axis ⟨x, by omega⟩

