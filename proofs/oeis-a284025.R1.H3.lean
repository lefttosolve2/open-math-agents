import OMAReductions.R_oeis_a284025_R1

-- Step oeis-a284025.R1.H3: hypothesis H3 of reduction oeis-a284025.R1
-- Credit: @JJYYY-JJY
-- H3: three cells of the rule-782 automaton at time 22, and the first 33 coefficients of
-- (∑ a n X^n) * denominator agree with the numerator.
--
-- Proof: the reflection lemmas and the grid method follow @qu1r0ra's reduction of A284027 (same
-- automaton, grid up to time 22), here extended to time 32: `rows` stores, for each time t and
-- row y, the canonical cells (x, y) with y ≤ x as a bit mask; four `decide +kernel` checks confirm
-- every transition, and `cell_eq_gridVal` transfers the grid to `cell` for t ≤ 32. Then `a n` for
-- n ≤ 32 is read off the grid, and each coefficient is a finite convolution with the eight nonzero
-- coefficients of the denominator (as in the plans posted by @Ho2ru and @loisperrigon).

namespace OMA.A284025Proof

open OMA.S_oeis_a284025 PowerSeries

def rule782 (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 => true
  | 4 => true
  | _ => false

theorem rule782_eq (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

theorem cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule782 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  exact rule782_eq _ _ _ _ _

theorem negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
theorem negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

theorem cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

theorem cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

theorem cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

theorem cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

theorem cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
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

def bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

/-- `rows[t][y]` has bit `x` set when the canonical cell `(x, y)`, `y ≤ x`, is ON at time `t`. -/
def rows : List (List ℕ) :=
  [[1],
    [3],
    [7],
    [13, 4],
    [25, 4],
    [59, 20],
    [127, 22, 16],
    [215, 66, 56, 16],
    [407, 72, 40, 24],
    [957, 328, 32, 24],
    [2029, 328, 288, 16],
    [3429, 1112, 936, 272],
    [6437, 1136, 696, 280, 256],
    [15245, 5476, 656, 264, 896, 256],
    [32665, 6116, 5008, 264, 1984, 256, 256],
    [55067, 17316, 14608, 5192, 3424, 1088, 896, 256],
    [103967, 18854, 10576, 7880, 2336, 1120, 704, 384],
    [245271, 84130, 8656, 7048, 2336, 1312, 576, 384],
    [518935, 84640, 73936, 4904, 2144, 1408, 576, 256],
    [876821, 285348, 239728, 71464, 2624, 1408, 576, 256],
    [1646865, 291500, 178544, 73128, 69184, 1920, 576, 256],
    [3899667, 1402812, 168432, 67816, 230464, 66176, 576, 256],
    [8355843, 1568022, 1283232, 67656, 508992, 66176, 67136, 256],
    [14090241, 4434198, 3743400, 1329240, 877664, 279168, 232512, 66816],
    [26607617, 4827412, 2710204, 2017912, 603184, 281216, 170304, 66816, 66560],
    [62783491, 21540116, 2216596, 1805176, 605328, 346752, 176448, 70912, 232960, 66560],
    [132841475, 21671222, 18928512, 1255888, 535680, 346752, 238912, 70912, 511744, 67072, 65536],
    [224460801, 73051510, 61371168, 18294992, 664576, 351872, 238912, 282624, 879872, 279040, 229376, 65536],
    [421593089, 74624340, 45707808, 18713296, 17704000, 489088, 189760, 290816, 1649920, 281088, 163840, 65536, 65536],
    [998309891, 359116116, 43111072, 17336976, 59024480, 16986752, 183616, 1388544, 3908864, 1399296, 165888, 65536, 229376, 65536],
    [2139095043, 401419606, 328520352, 17312400, 130327664, 16847488, 18074944, 1511424, 8365312, 1561088, 1280000, 65536, 507904, 65536, 65536],
    [3607101441, 1135160662, 958329504, 340273808, 224830544, 72700544, 62483776, 21123072, 14101760, 4444672, 3737600, 1327104, 876544, 278528, 229376, 65536],
    [6811549697, 1235823956, 693809824, 516426384, 153265216, 74805888, 48840000, 30076928, 9846016, 4805120, 2689024, 2015232, 598016, 286720, 180224, 98304]]

def gridRow (t y : ℕ) : ℕ := (rows.getD t []).getD y 0

def gridVal (t i j : ℕ) : Bool :=
  if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

theorem gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
  simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

def stepGridVal (t i j : ℕ) : Bool :=
  rule782
    (gridVal t i j)
    (gridVal t (i + 1) j)
    (gridVal t (if i = 0 then 1 else i - 1) j)
    (gridVal t i (j + 1))
    (gridVal t i (if j = 0 then 1 else j - 1))

/-- Every transition from time `t` with `t0 ≤ t < t1`, on the canonical cells. -/
def stepsOK (t0 t1 : ℕ) : Bool :=
  (List.range' t0 (t1 - t0)).all fun t => (List.range (t + 2)).all fun i =>
    (List.range (t + 2)).all fun j =>
      !(decide (i + j ≤ t + 1) && decide (j ≤ i)) || (stepGridVal t i j == gridVal (t + 1) i j)

theorem stepsOK_sound {t0 t1 t i j : ℕ} (h : stepsOK t0 t1 = true) (h0 : t0 ≤ t) (h1 : t < t1)
    (hij : i + j ≤ t + 1) (hji : j ≤ i) : stepGridVal t i j = gridVal (t + 1) i j := by
  unfold stepsOK at h
  rw [List.all_eq_true] at h
  have h2 := h t (List.mem_range'_1.2 ⟨h0, by omega⟩)
  rw [List.all_eq_true] at h2
  have h3 := h2 i (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h3
  have h4 := h3 j (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_iff_eq] at h4
  rcases h4 with (h5 | h5) | h5
  · exact absurd hij h5
  · exact absurd hji h5
  · exact h5

set_option maxRecDepth 100000 in
theorem steps0 : stepsOK 0 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem steps1 : stepsOK 16 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem steps2 : stepsOK 24 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem steps3 : stepsOK 28 32 = true := by decide +kernel

theorem gridVal_step_ok (t i j : ℕ) (ht : t < 32) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
    stepGridVal t i j = gridVal (t + 1) i j := by
  by_cases h0 : t < 16
  · exact stepsOK_sound steps0 (Nat.zero_le _) h0 hij hji
  by_cases h1 : t < 24
  · exact stepsOK_sound steps1 (by omega) h1 hij hji
  by_cases h2 : t < 28
  · exact stepsOK_sound steps2 (by omega) h2 hij hji
  exact stepsOK_sound steps3 (by omega) ht hij hji

theorem natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

theorem cell_eq_gridVal (t : ℕ) (ht : t ≤ 32) (i j : ℤ) :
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

/-- `a n` for `n ≤ 32`. -/
def aV : List ℤ :=
  [1, 11, 111, 1011,
    10011, 110111, 1111111, 11101011,
    111010011, 1011110111, 10110111111, 101001101011,
    1010010010011, 10110001110111, 100110011111111, 1101100011101011,
    11111000011010011, 111010000111110111, 1110100011010111111, 10101000100001101011,
    100010001000010010011, 1100100010000001110111, 11000000000000011111111, 100000000000000011101011,
    1000000000000000011010011, 11000000000000000111110111, 110000000000000011010111111, 1000000000000000100001101011,
    10000000000000001000010010011, 110000000000000010000001110111, 1100000000000000000000011111111, 10000000000000000000000011101011,
    100000000000000000000000011010011]

set_option maxRecDepth 100000 in
theorem aG_ok : ∀ n < 33, (∑ k ∈ Finset.range (n + 1),
    if gridVal n k 0 then (10 : ℤ) ^ (n - k) else 0) = aV.getD n 0 := by decide +kernel

theorem a_eq (n : ℕ) (hn : n ≤ 32) : a n = aV.getD n 0 := by
  rw [← aG_ok n (by omega)]
  unfold a
  apply Finset.sum_congr rfl
  intro k _
  rw [cell_eq_gridVal n hn]
  simp only [Int.natAbs_natCast, Int.natAbs_zero]

/-- A polynomial as a power series, from `(exponent, coefficient)` pairs. -/
noncomputable def polyPS (ds : List (ℕ × ℚ)) : PowerSeries ℚ := (ds.map fun p => C p.2 * X ^ p.1).sum

theorem coeff_mul_polyPS (f : ℕ → ℚ) (n : ℕ) : ∀ ds : List (ℕ × ℚ),
    coeff n (mk f * polyPS ds) = (ds.map fun p => p.2 * if p.1 ≤ n then f (n - p.1) else 0).sum
  | [] => by simp [polyPS]
  | p :: ds => by
    have ih := coeff_mul_polyPS f n ds
    simp only [polyPS, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, map_add, ih, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]

theorem coeff_polyPS (n : ℕ) : ∀ ds : List (ℕ × ℚ),
    coeff n (polyPS ds) = (ds.map fun p => p.2 * if n = p.1 then 1 else 0).sum
  | [] => by simp [polyPS]
  | p :: ds => by
    have ih := coeff_polyPS n ds
    simp only [polyPS, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ih, coeff_C_mul, coeff_X_pow]

/-- The nonzero coefficients of the denominator. -/
def Ds : List (ℕ × ℚ) := [(0, 1), (1, -10), (2, 100), (3, -1000), (8, -1), (9, 10), (10, -100), (11, 1000)]

/-- The coefficients of the numerator. -/
def Ns : List (ℕ × ℚ) :=
  [(32, 100000000000000000000), (30, 101000000000000000000), (28, 1000000000000000000), (27, 1010000000000000000),
    (26, -10000000000000000), (25, -9900000000000000), (24, -100010001000000000000), (23, -101000000000000),
    (22, -101000099010000000000), (21, -1010000000000), (20, -999999010000000000), (19, -1010000000000000000),
    (18, 9999999900000000), (17, 9899990100000000), (16, 999900000000), (15, 100990000000000),
    (14, -990100000000), (13, -100000000), (12, -100000000), (11, -9999010000),
    (10, -1000000), (9, -99999900), (8, 1000000), (7, 990001),
    (6, 101), (5, 101), (4, 1), (3, 1),
    (2, 101), (1, 1), (0, 1)]

theorem den_eq : ((X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℚ) = polyPS Ds := by
  simp only [polyPS, Ds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_one,
    map_neg, map_ofNat]
  ring

theorem num_eq : (100000000000000000000 * X ^ 32 + 101000000000000000000 * X ^ 30 + 1000000000000000000 * X ^ 28 + 1010000000000000000 * X ^ 27 - 10000000000000000 * X ^ 26 - 9900000000000000 * X ^ 25 - 100010001000000000000 * X ^ 24 - 101000000000000 * X ^ 23 - 101000099010000000000 * X ^ 22 - 1010000000000 * X ^ 21 - 999999010000000000 * X ^ 20 - 1010000000000000000 * X ^ 19 + 9999999900000000 * X ^ 18 + 9899990100000000 * X ^ 17 + 999900000000 * X ^ 16 + 100990000000000 * X ^ 15 - 990100000000 * X ^ 14 - 100000000 * X ^ 13 - 100000000 * X ^ 12 - 9999010000 * X ^ 11 - 1000000 * X ^ 10 - 99999900 * X ^ 9 + 1000000 * X ^ 8 + 990001 * X ^ 7 + 101 * X ^ 6 + 101 * X ^ 5 + X ^ 4 + X ^ 3 + 101 * X ^ 2 + X + 1 : PowerSeries ℚ) = polyPS Ns := by
  simp only [polyPS, Ns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_one,
    map_neg, map_ofNat]
  ring

set_option maxRecDepth 100000 in
theorem coef_ok : ∀ n < 33,
    (Ds.map fun p => p.2 * if p.1 ≤ n then ((aV.getD (n - p.1) 0 : ℤ) : ℚ) else 0).sum =
      (Ns.map fun p => p.2 * if n = p.1 then 1 else 0).sum := by decide +kernel

end OMA.A284025Proof

open OMA.S_oeis_a284025 OMA.A284025Proof PowerSeries in
theorem OMA.solution : OMA.R_oeis_a284025_R1.H3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cell_eq_gridVal 22 (by norm_num)]
    decide
  · rw [cell_eq_gridVal 22 (by norm_num)]
    decide
  · intro k hk1 hk2
    rw [cell_eq_gridVal 22 (by norm_num)]
    simp only [Int.natAbs_natCast, Int.natAbs_zero]
    have hk3 : k ≤ 8 := by omega
    interval_cases k <;> decide
  · intro denominator numerator n hn
    rw [show denominator = polyPS Ds from den_eq, show numerator = polyPS Ns from num_eq,
      coeff_mul_polyPS, coeff_polyPS, ← coef_ok n (by omega)]
    congr 1
    apply List.map_congr_left
    intro p _
    split_ifs with h
    · rw [a_eq _ (by omega)]
    · rfl
