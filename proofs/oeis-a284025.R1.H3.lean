import OMAReductions.R_oeis_a284025_R1

/-!
Finite Rule 782 grid certificate through time 32.
The symmetry, support, and grid-soundness arguments adapt the merged
reductions/oeis-a284027.R1.lean by @qu1r0ra, under Apache-2.0.
The finite table is recomputed for this proof through time 32.
The coefficient expansion follows the merged reductions/oeis-a284025.R1.lean
by @perturbedmuffin, also under Apache-2.0.
-/

open OMA.S_oeis_a284025

namespace Rule782Initial

private def rule782 (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 => true
  | 4 => true
  | _ => false

lemma rule782_eq (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule782 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  exact rule782_eq _ _ _ _ _

lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

private def bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

/-! ### The grid up to `t = 32`

`gridRow t y` has bit `x` set when the canonical cell `(x, y)`, `y ≤ x`, is ON after `t` steps. -/

private def gridRow : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 1, 0 => 3
  | 2, 0 => 7
  | 3, 0 => 13 | 3, 1 => 4
  | 4, 0 => 25 | 4, 1 => 4
  | 5, 0 => 59 | 5, 1 => 20
  | 6, 0 => 127 | 6, 1 => 22 | 6, 2 => 16
  | 7, 0 => 215 | 7, 1 => 66 | 7, 2 => 56 | 7, 3 => 16
  | 8, 0 => 407 | 8, 1 => 72 | 8, 2 => 40 | 8, 3 => 24
  | 9, 0 => 957 | 9, 1 => 328 | 9, 2 => 32 | 9, 3 => 24
  | 10, 0 => 2029 | 10, 1 => 328 | 10, 2 => 288 | 10, 3 => 16
  | 11, 0 => 3429 | 11, 1 => 1112 | 11, 2 => 936 | 11, 3 => 272
  | 12, 0 => 6437 | 12, 1 => 1136 | 12, 2 => 696 | 12, 3 => 280 | 12, 4 => 256
  | 13, 0 => 15245 | 13, 1 => 5476 | 13, 2 => 656 | 13, 3 => 264 | 13, 4 => 896
  | 13, 5 => 256
  | 14, 0 => 32665 | 14, 1 => 6116 | 14, 2 => 5008 | 14, 3 => 264 | 14, 4 => 1984
  | 14, 5 => 256 | 14, 6 => 256
  | 15, 0 => 55067 | 15, 1 => 17316 | 15, 2 => 14608 | 15, 3 => 5192 | 15, 4 => 3424
  | 15, 5 => 1088 | 15, 6 => 896 | 15, 7 => 256
  | 16, 0 => 103967 | 16, 1 => 18854 | 16, 2 => 10576 | 16, 3 => 7880 | 16, 4 => 2336
  | 16, 5 => 1120 | 16, 6 => 704 | 16, 7 => 384
  | 17, 0 => 245271 | 17, 1 => 84130 | 17, 2 => 8656 | 17, 3 => 7048 | 17, 4 => 2336
  | 17, 5 => 1312 | 17, 6 => 576 | 17, 7 => 384
  | 18, 0 => 518935 | 18, 1 => 84640 | 18, 2 => 73936 | 18, 3 => 4904 | 18, 4 => 2144
  | 18, 5 => 1408 | 18, 6 => 576 | 18, 7 => 256
  | 19, 0 => 876821 | 19, 1 => 285348 | 19, 2 => 239728 | 19, 3 => 71464 | 19, 4 => 2624
  | 19, 5 => 1408 | 19, 6 => 576 | 19, 7 => 256
  | 20, 0 => 1646865 | 20, 1 => 291500 | 20, 2 => 178544 | 20, 3 => 73128 | 20, 4 => 69184
  | 20, 5 => 1920 | 20, 6 => 576 | 20, 7 => 256
  | 21, 0 => 3899667 | 21, 1 => 1402812 | 21, 2 => 168432 | 21, 3 => 67816 | 21, 4 => 230464
  | 21, 5 => 66176 | 21, 6 => 576 | 21, 7 => 256
  | 22, 0 => 8355843 | 22, 1 => 1568022 | 22, 2 => 1283232 | 22, 3 => 67656 | 22, 4 => 508992
  | 22, 5 => 66176 | 22, 6 => 67136 | 22, 7 => 256
  | 23, 0 => 14090241 | 23, 1 => 4434198 | 23, 2 => 3743400 | 23, 3 => 1329240 | 23, 4 => 877664
  | 23, 5 => 279168 | 23, 6 => 232512 | 23, 7 => 66816
  | 24, 0 => 26607617 | 24, 1 => 4827412 | 24, 2 => 2710204 | 24, 3 => 2017912 | 24, 4 => 603184
  | 24, 5 => 281216 | 24, 6 => 170304 | 24, 7 => 66816 | 24, 8 => 66560
  | 25, 0 => 62783491 | 25, 1 => 21540116 | 25, 2 => 2216596 | 25, 3 => 1805176 | 25, 4 => 605328
  | 25, 5 => 346752 | 25, 6 => 176448 | 25, 7 => 70912 | 25, 8 => 232960 | 25, 9 => 66560
  | 26, 0 => 132841475 | 26, 1 => 21671222 | 26, 2 => 18928512 | 26, 3 => 1255888 | 26, 4 => 535680
  | 26, 5 => 346752 | 26, 6 => 238912 | 26, 7 => 70912 | 26, 8 => 511744 | 26, 9 => 67072
  | 26, 10 => 65536
  | 27, 0 => 224460801 | 27, 1 => 73051510 | 27, 2 => 61371168 | 27, 3 => 18294992 | 27, 4 => 664576
  | 27, 5 => 351872 | 27, 6 => 238912 | 27, 7 => 282624 | 27, 8 => 879872 | 27, 9 => 279040
  | 27, 10 => 229376 | 27, 11 => 65536
  | 28, 0 => 421593089 | 28, 1 => 74624340 | 28, 2 => 45707808 | 28, 3 => 18713296 | 28, 4 => 17704000
  | 28, 5 => 489088 | 28, 6 => 189760 | 28, 7 => 290816 | 28, 8 => 1649920 | 28, 9 => 281088
  | 28, 10 => 163840 | 28, 11 => 65536 | 28, 12 => 65536
  | 29, 0 => 998309891 | 29, 1 => 359116116 | 29, 2 => 43111072 | 29, 3 => 17336976 | 29, 4 => 59024480
  | 29, 5 => 16986752 | 29, 6 => 183616 | 29, 7 => 1388544 | 29, 8 => 3908864 | 29, 9 => 1399296
  | 29, 10 => 165888 | 29, 11 => 65536 | 29, 12 => 229376 | 29, 13 => 65536
  | 30, 0 => 2139095043 | 30, 1 => 401419606 | 30, 2 => 328520352 | 30, 3 => 17312400 | 30, 4 => 130327664
  | 30, 5 => 16847488 | 30, 6 => 18074944 | 30, 7 => 1511424 | 30, 8 => 8365312 | 30, 9 => 1561088
  | 30, 10 => 1280000 | 30, 11 => 65536 | 30, 12 => 507904 | 30, 13 => 65536 | 30, 14 => 65536
  | 31, 0 => 3607101441 | 31, 1 => 1135160662 | 31, 2 => 958329504 | 31, 3 => 340273808 | 31, 4 => 224830544
  | 31, 5 => 72700544 | 31, 6 => 62483776 | 31, 7 => 21123072 | 31, 8 => 14101760 | 31, 9 => 4444672
  | 31, 10 => 3737600 | 31, 11 => 1327104 | 31, 12 => 876544 | 31, 13 => 278528 | 31, 14 => 229376
  | 31, 15 => 65536
  | 32, 0 => 6811549697 | 32, 1 => 1235823956 | 32, 2 => 693809824 | 32, 3 => 516426384 | 32, 4 => 153265216
  | 32, 5 => 74805888 | 32, 6 => 48840000 | 32, 7 => 30076928 | 32, 8 => 9846016 | 32, 9 => 4805120
  | 32, 10 => 2689024 | 32, 11 => 2015232 | 32, 12 => 598016 | 32, 13 => 286720 | 32, 14 => 180224
  | 32, 15 => 98304
  | _, _ => 0

private def gridVal (t i j : ℕ) : Bool :=
  if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

lemma gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
  simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

private def stepGridVal (t i j : ℕ) : Bool :=
  rule782
    (gridVal t i j)
    (gridVal t (i + 1) j)
    (gridVal t (if i = 0 then 1 else i - 1) j)
    (gridVal t i (j + 1))
    (gridVal t i (if j = 0 then 1 else j - 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem gridCertificate :
    ∀ t : Fin 32, ∀ i : Fin (t.val + 2),
      ∀ j : Fin (min i.val (t.val + 1 - i.val) + 1),
      stepGridVal t.val i.val j.val = gridVal (t.val + 1) i.val j.val := by
  decide +kernel

lemma gridVal_step_ok (t i j : ℕ) (ht : t < 32) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
    stepGridVal t i j = gridVal (t + 1) i j := by
  exact gridCertificate ⟨t, ht⟩ ⟨i, by change i < t + 2; omega⟩
    ⟨j, by change j < min i (t + 1 - i) + 1; omega⟩

lemma natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

lemma cell_eq_gridVal (t : ℕ) (ht : t ≤ 32) (i j : ℤ) :
    cell 782 t i j = gridVal t i.natAbs j.natAbs := by
  induction t generalizing i j with
  | zero =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases h : 0 < x + y
    · rw [cell_outside 0 (x : ℤ) (y : ℤ) (by simpa using h)]
      simp [gridVal, h]
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rw [hx, hy]
      decide
  | succ t ih =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases hout : t + 1 < x + y
    · rw [cell_outside (t + 1) (x : ℤ) (y : ℤ) (by simpa using hout)]
      simp [gridVal, hout]
    · have hle : x + y ≤ t + 1 := by omega
      suffices step : ∀ u v : ℕ, u + v ≤ t + 1 → v ≤ u →
          cell 782 (t + 1) (u : ℤ) (v : ℤ) = gridVal (t + 1) u v by
        rcases le_total y x with hyx | hxy
        · exact step x y hle hyx
        · rw [← cell_swap, ← gridVal_symm]
          exact step y x (by omega) hxy
      intro u v huv hvu
      rw [cell_succ, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hu1 : ((u : ℤ) + 1).natAbs = u + 1 := by omega
      have hv1 : ((v : ℤ) + 1).natAbs = v + 1 := by omega
      simp only [Int.natAbs_natCast, hu1, hv1, natAbs_sub_one]
      exact gridVal_step_ok t u v (by omega) huv hvu

def initialA : ℕ → ℤ
  | 0 => 1
  | 1 => 11
  | 2 => 111
  | 3 => 1011
  | 4 => 10011
  | 5 => 110111
  | 6 => 1111111
  | 7 => 11101011
  | 8 => 111010011
  | 9 => 1011110111
  | 10 => 10110111111
  | 11 => 101001101011
  | 12 => 1010010010011
  | 13 => 10110001110111
  | 14 => 100110011111111
  | 15 => 1101100011101011
  | 16 => 11111000011010011
  | 17 => 111010000111110111
  | 18 => 1110100011010111111
  | 19 => 10101000100001101011
  | 20 => 100010001000010010011
  | 21 => 1100100010000001110111
  | 22 => 11000000000000011111111
  | 23 => 100000000000000011101011
  | 24 => 1000000000000000011010011
  | 25 => 11000000000000000111110111
  | 26 => 110000000000000011010111111
  | 27 => 1000000000000000100001101011
  | 28 => 10000000000000001000010010011
  | 29 => 110000000000000010000001110111
  | 30 => 1100000000000000000000011111111
  | 31 => 10000000000000000000000011101011
  | 32 => 100000000000000000000000011010011
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem axisCertificate :
    ∀ t : Fin 33,
      (∑ k ∈ Finset.range (t.val + 1), if gridVal t.val k 0 then (10 : ℤ) ^ (t.val - k) else 0) =
        initialA t.val := by
  decide +kernel

lemma a_initial (n : ℕ) (hn : n ≤ 32) : a n = initialA n := by
  unfold a
  simp only [cell_eq_gridVal n hn, Int.natAbs_natCast, Int.natAbs_zero]
  exact axisCertificate ⟨n, by omega⟩

lemma initAdjacent : cell 782 22 1 0 = true := by
  rw [cell_eq_gridVal 22 (by omega)]
  decide

lemma initDiagonal : cell 782 22 1 1 = true := by
  rw [cell_eq_gridVal 22 (by omega)]
  decide

lemma initGap : ∀ k : ℕ, 2 ≤ k → k + 14 ≤ 22 → cell 782 22 (k : ℤ) 0 = false := by
  intro k hk hkn
  rw [cell_eq_gridVal 22 (by omega)]
  have h8 : k ≤ 8 := by omega
  interval_cases k <;> decide


open PowerSeries

set_option maxHeartbeats 8000000 in
lemma coefficients_initial (b : ℕ → ℤ)
    (hinit : ∀ n : ℕ, n ≤ 32 → b n = initialA n) :
    let denominator : PowerSeries ℚ :=
      (X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1)
    let numerator : PowerSeries ℚ :=
      100000000000000000000 * X ^ 32 + 101000000000000000000 * X ^ 30 + 1000000000000000000 * X ^ 28 +
      1010000000000000000 * X ^ 27 - 10000000000000000 * X ^ 26 - 9900000000000000 * X ^ 25 -
      100010001000000000000 * X ^ 24 - 101000000000000 * X ^ 23 - 101000099010000000000 * X ^ 22 -
      1010000000000 * X ^ 21 - 999999010000000000 * X ^ 20 - 1010000000000000000 * X ^ 19 +
      9999999900000000 * X ^ 18 + 9899990100000000 * X ^ 17 + 999900000000 * X ^ 16 +
      100990000000000 * X ^ 15 - 990100000000 * X ^ 14 - 100000000 * X ^ 13 -
      100000000 * X ^ 12 - 9999010000 * X ^ 11 - 1000000 * X ^ 10 - 99999900 * X ^ 9 +
      1000000 * X ^ 8 + 990001 * X ^ 7 + 101 * X ^ 6 + 101 * X ^ 5 + X ^ 4 + X ^ 3 +
      101 * X ^ 2 + X + 1
    ∀ n : ℕ, n ≤ 32 → coeff n (mk (fun j => (b j : ℚ)) * denominator) = coeff n numerator := by
  dsimp only
  intro n hn
  have hden : ((X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) *
        (100 * X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℚ) =
      1 - C (10 : ℚ) * X ^ 1 + C (100 : ℚ) * X ^ 2 - C (1000 : ℚ) * X ^ 3 - X ^ 8 +
        C (10 : ℚ) * X ^ 9 - C (100 : ℚ) * X ^ 10 + C (1000 : ℚ) * X ^ 11 := by
    simp only [map_ofNat]
    ring
  rw [hden]
  conv_rhs => simp only [← map_ofNat (C : ℚ →+* PowerSeries ℚ)]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
    coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_C, coeff_X_pow, coeff_X,
    coeff_one]
  rw [hinit n hn, hinit (n - 1) (by omega), hinit (n - 2) (by omega),
    hinit (n - 3) (by omega), hinit (n - 8) (by omega), hinit (n - 9) (by omega),
    hinit (n - 10) (by omega), hinit (n - 11) (by omega)]
  interval_cases n <;> decide +kernel

end Rule782Initial

theorem OMA.solution : OMA.R_oeis_a284025_R1.H3 := by
  exact ⟨Rule782Initial.initAdjacent, Rule782Initial.initDiagonal,
    Rule782Initial.initGap,
    Rule782Initial.coefficients_initial a Rule782Initial.a_initial⟩
