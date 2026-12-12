import OMAReductions.R_oeis_a279141_R1_H1_R2_H2_R1

-- Step oeis-a279141.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a279141.R1.H1.R2.H2.R1
-- Credit: @thehalvo
-- H1 := ∀ t x : ℕ, x % 2 = 1 → x + 15 ≤ t → t ≤ 24 →     cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4

open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1

namespace Rule137Trace

/- After reflection and coordinate exchange the seed can only affect
sites with 0 ≤ y ≤ x and x + y ≤ t. For t ≤ 26 the index 27y + x
records one such site unambiguously. The exterior alternates. -/
private def frame : ℕ → ℕ
  | 0 => 0x1
  | 1 => 0x0
  | 2 => 0x5
  | 3 => 0x10000000
  | 4 => 0x15
  | 5 => 0x300000050000000
  | 6 => 0x400000040000055
  | 7 => 0x1000000100000110000000
  | 8 => 0x40000004000015d
  | 9 => 0x3000000d000003100000550000014
  | 10 => 0x4400000400000541
  | 11 => 0x3000000f000001d00000110000117000001c
  | 12 => 0x1000000000000054000004000015d5
  | 13 => 0x30000007000000700000d5000030100005550000140
  | 14 => 0x4000000000000500000044000045400004000005415
  | 15 => 0x100000010000017000000500001110000101000115500001c0
  | 16 => 0x4000000400000540000044000045400004400015d55
  | 17 => 0x3000000d000003100000d100003010000d11000310100055150001400
  | 18 => 0x40000004000005400000440004454000404000541d5
  | 19 => 0x3000000f000003d00000f100003d10000f010001d11000110100117550001d40
  | 20 => 0x400000040001054000004400055540004100015d415
  | 21 => 0x3000000f000003f00000fd00003f100007d10000701000d5110030001005545500141c0
  | 22 => 0x40400000040005054000444400455d400401400541555
  | 23 => 0x3000000f000003f00000ff00001fd00001f100017d10000501001115100101410115515001c000
  | 24 => 0x100000000000005040000504000555400044040045414004404015d55d5
  | 25 => 0x3000000f000003f000007f000007f0000d7d0003071000d051003000100d115103101c105515550140140
  | 26 => 0x40000000000005000000400000050400007440005754000444404455540404100541d415
  | _ => 0

private def value (t : ℕ) (x y : ℤ) : Bool :=
  if (t : ℤ) < |x| + |y| then decide (t % 2 = 1)
  else (frame t).testBit (27 * (min |x| |y|).toNat + (max |x| |y|).toNat)

private def update (t : ℕ) (x y : ℤ) : Bool :=
  (137 : ℕ).testBit ((value t x y).toNat + 2 *
    ((value t (x+1) y).toNat + (value t (x-1) y).toNat +
      (value t x (y+1)).toNat + (value t x (y-1)).toNat))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem transitions :
    ∀ t : Fin 26, ∀ j : Fin ((t.val + 1) / 2 + 1), ∀ k : Fin (t.val + 2 - 2 * j.val),
    let y : ℤ := j.val
    let x : ℤ := y + k.val
    update t.val x y = value (t.val + 1) x y := by
  decide +kernel

private theorem valid (t : ℕ) (ht : t ≤ 26) (x y : ℤ) :
    cell 137 t x y = value t x y := by
  induction t generalizing x y with
  | zero =>
    by_cases h : ((0 : ℕ) : ℤ) < |x| + |y|
    · rw [outside _ _ _ h, value, if_pos h]
    have hx := abs_nonneg x
    have hy := abs_nonneg y
    rw [show x = 0 from abs_eq_zero.mp (by omega),
        show y = 0 from abs_eq_zero.mp (by omega)]
    decide
  | succ t ih =>
    by_cases h : ((t + 1 : ℕ) : ℤ) < |x| + |y|
    · rw [outside _ _ _ h, value, if_pos h]
    have ref : cell 137 (t+1) |x| |y| = cell 137 (t+1) x y := by
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
        simp only [abs_of_nonneg, abs_of_nonpos, hx, hy, mirrorX, mirrorY]
    rw [← ref, show value (t+1) x y = value (t+1) |x| |y| by simp [value]]
    suffices step : ∀ i j : ℤ, 0 ≤ j → j ≤ i → i + j ≤ ((t+1 : ℕ) : ℤ) →
        cell 137 (t+1) i j = value (t+1) i j by
      rcases le_total |y| |x| with hj | hi
      · exact step |x| |y| (abs_nonneg _) hj (by omega)
      · rw [OMA.R_oeis_a279141_R1.swap]
        exact (step |y| |x| (abs_nonneg _) hi (by omega)).trans
          (by simp only [value, add_comm |y| |x|, min_comm |y| |x|, max_comm |y| |x|, abs_abs])
    intro i j hj hji hij
    have hy : j.toNat < (t + 1) / 2 + 1 := by omega
    have hk : (i - j).toNat < t + 2 - 2 * j.toNat := by omega
    have p := transitions ⟨t, by omega⟩ ⟨j.toNat, hy⟩ ⟨(i-j).toNat, hk⟩
    change update t ((j.toNat : ℤ) + (i-j).toNat) j.toNat =
      value (t+1) ((j.toNat : ℤ) + (i-j).toNat) j.toNat at p
    rw [show (j.toNat : ℤ) + (i-j).toNat = i by omega,
        show (j.toNat : ℤ) = j by omega] at p
    simp only [cell, ih (by omega)]
    exact p

theorem rowFour (t x : ℕ) (lo : x + 15 ≤ t) (hi : t ≤ 24) :
    cell 137 (t + 2) x 4 = cell 137 t x 4 := by
  rw [valid (t+2) (by omega), valid t (by omega)]
  have rows : ∀ u : Fin 25, ∀ v : Fin 10, v.val + 15 ≤ u.val →
      value (u.val + 2) v.val 4 = value u.val v.val 4 := by
    decide +kernel
  exact rows ⟨t, by omega⟩ ⟨x, by omega⟩ lo

end Rule137Trace

theorem OMA.solution : OMA.R_oeis_a279141_R1_H1_R2_H2_R1.H1 := by
  intro t x _ lo hi
  exact Rule137Trace.rowFour t x lo hi
