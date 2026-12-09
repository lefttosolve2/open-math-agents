import NonseparatedDissectionSpectrum

/-! Two perfect lattice dissections with 28 and 29 tiles. A barycentric rotation places the disconnected edge unions on vertical lines. -/
open Fig8 Set OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace NS
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

local macro "use_tile " i:num a:term:arg b:term:arg d:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith⟩)

/-- The 28-tile lattice table in an outer triangle of side 351. -/
def table28 : Fin 28 → Tile :=
  ![⟨273, 0, 78⟩,
    ⟨234, 0, 39⟩,
    ⟨143, 0, 91⟩,
    ⟨0, 0, 143⟩,
    ⟨234, 39, -39⟩,
    ⟨208, 78, 65⟩,
    ⟨195, 78, 13⟩,
    ⟨273, 78, -78⟩,
    ⟨143, 91, 52⟩,
    ⟨195, 91, -52⟩,
    ⟨0, 143, 208⟩,
    ⟨208, 143, -65⟩,
    ⟨143, 143, -143⟩,
    ⟨195, 39, 11⟩,
    ⟨195, 50, 8⟩,
    ⟨195, 58, 20⟩,
    ⟨203, 50, 3⟩,
    ⟨203, 53, 5⟩,
    ⟨203, 58, -8⟩,
    ⟨206, 39, 9⟩,
    ⟨206, 48, 2⟩,
    ⟨206, 50, -11⟩,
    ⟨208, 46, 7⟩,
    ⟨208, 48, -2⟩,
    ⟨208, 53, -5⟩,
    ⟨215, 39, 19⟩,
    ⟨215, 46, -7⟩,
    ⟨215, 58, -12⟩]

theorem cover28 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 351) :
    ∃ i, inside (table28 i) x y := by
  by_cases hY0 : y ≤ 39
  · by_cases hX0 : x+y ≤ 143
    · use_tile 3 0 0 143
    by_cases hX1 : x ≤ 143
    · use_tile 12 143 143 (-143)
    by_cases hX2 : x+y ≤ 234
    · use_tile 2 143 0 91
    by_cases hX3 : x ≤ 234
    · use_tile 4 234 39 (-39)
    by_cases hX4 : x+y ≤ 273
    · use_tile 1 234 0 39
    by_cases hX5 : x ≤ 273
    · use_tile 7 273 78 (-78)
    use_tile 0 273 0 78
  by_cases hY1 : y ≤ 46
  · by_cases hX0 : x+y ≤ 143
    · use_tile 3 0 0 143
    by_cases hX1 : x ≤ 143
    · use_tile 12 143 143 (-143)
    by_cases hX2 : x+y ≤ 234
    · use_tile 2 143 0 91
    by_cases hX3 : x ≤ 195
    · use_tile 9 195 91 (-52)
    by_cases hX4 : x+y ≤ 245
    · use_tile 13 195 39 11
    by_cases hX5 : x ≤ 206
    · use_tile 21 206 50 (-11)
    by_cases hX6 : x+y ≤ 254
    · use_tile 19 206 39 9
    by_cases hX7 : x ≤ 215
    · use_tile 26 215 46 (-7)
    by_cases hX8 : x+y ≤ 273
    · use_tile 25 215 39 19
    by_cases hX9 : x ≤ 273
    · use_tile 7 273 78 (-78)
    use_tile 0 273 0 78
  by_cases hY2 : y ≤ 48
  · by_cases hX0 : x+y ≤ 143
    · use_tile 3 0 0 143
    by_cases hX1 : x ≤ 143
    · use_tile 12 143 143 (-143)
    by_cases hX2 : x+y ≤ 234
    · use_tile 2 143 0 91
    by_cases hX3 : x ≤ 195
    · use_tile 9 195 91 (-52)
    by_cases hX4 : x+y ≤ 245
    · use_tile 13 195 39 11
    by_cases hX5 : x ≤ 206
    · use_tile 21 206 50 (-11)
    by_cases hX6 : x+y ≤ 254
    · use_tile 19 206 39 9
    by_cases hX7 : x ≤ 208
    · use_tile 23 208 48 (-2)
    by_cases hX8 : x+y ≤ 261
    · use_tile 22 208 46 7
    by_cases hX9 : x ≤ 215
    · use_tile 27 215 58 (-12)
    by_cases hX10 : x+y ≤ 273
    · use_tile 25 215 39 19
    by_cases hX11 : x ≤ 273
    · use_tile 7 273 78 (-78)
    use_tile 0 273 0 78
  by_cases hY3 : y ≤ 50
  · by_cases hX0 : x+y ≤ 143
    · use_tile 3 0 0 143
    by_cases hX1 : x ≤ 143
    · use_tile 12 143 143 (-143)
    by_cases hX2 : x+y ≤ 234
    · use_tile 2 143 0 91
    by_cases hX3 : x ≤ 195
    · use_tile 9 195 91 (-52)
    by_cases hX4 : x+y ≤ 245
    · use_tile 13 195 39 11
    by_cases hX5 : x ≤ 206
    · use_tile 21 206 50 (-11)
    by_cases hX6 : x+y ≤ 256
    · use_tile 20 206 48 2
    by_cases hX7 : x ≤ 208
    · use_tile 24 208 53 (-5)
    by_cases hX8 : x+y ≤ 261
    · use_tile 22 208 46 7
    by_cases hX9 : x ≤ 215
    · use_tile 27 215 58 (-12)
    by_cases hX10 : x+y ≤ 273
    · use_tile 25 215 39 19
    by_cases hX11 : x ≤ 273
    · use_tile 7 273 78 (-78)
    use_tile 0 273 0 78
  by_cases hY4 : y ≤ 53
  · by_cases hX0 : x+y ≤ 143
    · use_tile 3 0 0 143
    by_cases hX1 : x ≤ 143
    · use_tile 12 143 143 (-143)
    by_cases hX2 : x+y ≤ 234
    · use_tile 2 143 0 91
    by_cases hX3 : x ≤ 195
    · use_tile 9 195 91 (-52)
    by_cases hX4 : x+y ≤ 253
    · use_tile 14 195 50 8
    by_cases hX5 : x ≤ 203
    · use_tile 18 203 58 (-8)
    by_cases hX6 : x+y ≤ 256
    · use_tile 16 203 50 3
    by_cases hX7 : x ≤ 208
    · use_tile 24 208 53 (-5)
    by_cases hX8 : x+y ≤ 261
    · use_tile 22 208 46 7
    by_cases hX9 : x ≤ 215
    · use_tile 27 215 58 (-12)
    by_cases hX10 : x+y ≤ 273
    · use_tile 25 215 39 19
    by_cases hX11 : x ≤ 273
    · use_tile 7 273 78 (-78)
    use_tile 0 273 0 78
  by_cases hY5 : y ≤ 58
  · by_cases hX0 : x+y ≤ 143
    · use_tile 3 0 0 143
    by_cases hX1 : x ≤ 143
    · use_tile 12 143 143 (-143)
    by_cases hX2 : x+y ≤ 234
    · use_tile 2 143 0 91
    by_cases hX3 : x ≤ 195
    · use_tile 9 195 91 (-52)
    by_cases hX4 : x+y ≤ 253
    · use_tile 14 195 50 8
    by_cases hX5 : x ≤ 203
    · use_tile 18 203 58 (-8)
    by_cases hX6 : x+y ≤ 261
    · use_tile 17 203 53 5
    by_cases hX7 : x ≤ 215
    · use_tile 27 215 58 (-12)
    by_cases hX8 : x+y ≤ 273
    · use_tile 25 215 39 19
    by_cases hX9 : x ≤ 273
    · use_tile 7 273 78 (-78)
    use_tile 0 273 0 78
  by_cases hY6 : y ≤ 78
  · by_cases hX0 : x+y ≤ 143
    · use_tile 3 0 0 143
    by_cases hX1 : x ≤ 143
    · use_tile 12 143 143 (-143)
    by_cases hX2 : x+y ≤ 234
    · use_tile 2 143 0 91
    by_cases hX3 : x ≤ 195
    · use_tile 9 195 91 (-52)
    by_cases hX4 : x+y ≤ 273
    · use_tile 15 195 58 20
    by_cases hX5 : x ≤ 273
    · use_tile 7 273 78 (-78)
    use_tile 0 273 0 78
  by_cases hY7 : y ≤ 91
  · by_cases hX0 : x+y ≤ 143
    · use_tile 3 0 0 143
    by_cases hX1 : x ≤ 143
    · use_tile 12 143 143 (-143)
    by_cases hX2 : x+y ≤ 234
    · use_tile 2 143 0 91
    by_cases hX3 : x ≤ 195
    · use_tile 9 195 91 (-52)
    by_cases hX4 : x+y ≤ 286
    · use_tile 6 195 78 13
    by_cases hX5 : x ≤ 208
    · use_tile 11 208 143 (-65)
    use_tile 5 208 78 65
  by_cases hY8 : y ≤ 143
  · by_cases hX0 : x+y ≤ 143
    · use_tile 3 0 0 143
    by_cases hX1 : x ≤ 143
    · use_tile 12 143 143 (-143)
    by_cases hX2 : x+y ≤ 286
    · use_tile 8 143 91 52
    by_cases hX3 : x ≤ 208
    · use_tile 11 208 143 (-65)
    use_tile 5 208 78 65
  use_tile 10 0 143 208

theorem certificate28 : PerfectTable 351 table28 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover28⟩

theorem perfect28 : HasPerfectDissection 28 :=
  let h := certificate28
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 351) table28
    h.nonzero h.unique h.bounded h.separated h.cover

/-- The 29-tile lattice table in an outer triangle of side 432. -/
def table29 : Fin 29 → Tile :=
  ![⟨336, 0, 96⟩,
    ⟨288, 0, 48⟩,
    ⟨176, 0, 112⟩,
    ⟨0, 0, 176⟩,
    ⟨288, 48, -48⟩,
    ⟨256, 96, 80⟩,
    ⟨240, 96, 16⟩,
    ⟨336, 96, -96⟩,
    ⟨176, 112, 64⟩,
    ⟨240, 112, -64⟩,
    ⟨0, 176, 256⟩,
    ⟨256, 176, -80⟩,
    ⟨176, 176, -176⟩,
    ⟨240, 48, 9⟩,
    ⟨249, 48, 7⟩,
    ⟨256, 48, 12⟩,
    ⟨268, 48, 20⟩,
    ⟨249, 55, 2⟩,
    ⟨251, 55, 5⟩,
    ⟨256, 55, -7⟩,
    ⟨240, 57, 11⟩,
    ⟨249, 57, -9⟩,
    ⟨251, 57, -2⟩,
    ⟨248, 60, 8⟩,
    ⟨251, 60, -3⟩,
    ⟨256, 60, -5⟩,
    ⟨240, 68, 28⟩,
    ⟨248, 68, -8⟩,
    ⟨268, 68, -20⟩]

theorem cover29 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 432) :
    ∃ i, inside (table29 i) x y := by
  by_cases hY0 : y ≤ 48
  · by_cases hX0 : x+y ≤ 176
    · use_tile 3 0 0 176
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 176 (-176)
    by_cases hX2 : x+y ≤ 288
    · use_tile 2 176 0 112
    by_cases hX3 : x ≤ 288
    · use_tile 4 288 48 (-48)
    by_cases hX4 : x+y ≤ 336
    · use_tile 1 288 0 48
    by_cases hX5 : x ≤ 336
    · use_tile 7 336 96 (-96)
    use_tile 0 336 0 96
  by_cases hY1 : y ≤ 55
  · by_cases hX0 : x+y ≤ 176
    · use_tile 3 0 0 176
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 176 (-176)
    by_cases hX2 : x+y ≤ 288
    · use_tile 2 176 0 112
    by_cases hX3 : x ≤ 240
    · use_tile 9 240 112 (-64)
    by_cases hX4 : x+y ≤ 297
    · use_tile 13 240 48 9
    by_cases hX5 : x ≤ 249
    · use_tile 21 249 57 (-9)
    by_cases hX6 : x+y ≤ 304
    · use_tile 14 249 48 7
    by_cases hX7 : x ≤ 256
    · use_tile 19 256 55 (-7)
    by_cases hX8 : x+y ≤ 316
    · use_tile 15 256 48 12
    by_cases hX9 : x ≤ 268
    · use_tile 28 268 68 (-20)
    by_cases hX10 : x+y ≤ 336
    · use_tile 16 268 48 20
    by_cases hX11 : x ≤ 336
    · use_tile 7 336 96 (-96)
    use_tile 0 336 0 96
  by_cases hY2 : y ≤ 57
  · by_cases hX0 : x+y ≤ 176
    · use_tile 3 0 0 176
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 176 (-176)
    by_cases hX2 : x+y ≤ 288
    · use_tile 2 176 0 112
    by_cases hX3 : x ≤ 240
    · use_tile 9 240 112 (-64)
    by_cases hX4 : x+y ≤ 297
    · use_tile 13 240 48 9
    by_cases hX5 : x ≤ 249
    · use_tile 21 249 57 (-9)
    by_cases hX6 : x+y ≤ 306
    · use_tile 17 249 55 2
    by_cases hX7 : x ≤ 251
    · use_tile 22 251 57 (-2)
    by_cases hX8 : x+y ≤ 311
    · use_tile 18 251 55 5
    by_cases hX9 : x ≤ 256
    · use_tile 25 256 60 (-5)
    by_cases hX10 : x+y ≤ 316
    · use_tile 15 256 48 12
    by_cases hX11 : x ≤ 268
    · use_tile 28 268 68 (-20)
    by_cases hX12 : x+y ≤ 336
    · use_tile 16 268 48 20
    by_cases hX13 : x ≤ 336
    · use_tile 7 336 96 (-96)
    use_tile 0 336 0 96
  by_cases hY3 : y ≤ 60
  · by_cases hX0 : x+y ≤ 176
    · use_tile 3 0 0 176
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 176 (-176)
    by_cases hX2 : x+y ≤ 288
    · use_tile 2 176 0 112
    by_cases hX3 : x ≤ 240
    · use_tile 9 240 112 (-64)
    by_cases hX4 : x+y ≤ 308
    · use_tile 20 240 57 11
    by_cases hX5 : x ≤ 251
    · use_tile 24 251 60 (-3)
    by_cases hX6 : x+y ≤ 311
    · use_tile 18 251 55 5
    by_cases hX7 : x ≤ 256
    · use_tile 25 256 60 (-5)
    by_cases hX8 : x+y ≤ 316
    · use_tile 15 256 48 12
    by_cases hX9 : x ≤ 268
    · use_tile 28 268 68 (-20)
    by_cases hX10 : x+y ≤ 336
    · use_tile 16 268 48 20
    by_cases hX11 : x ≤ 336
    · use_tile 7 336 96 (-96)
    use_tile 0 336 0 96
  by_cases hY4 : y ≤ 68
  · by_cases hX0 : x+y ≤ 176
    · use_tile 3 0 0 176
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 176 (-176)
    by_cases hX2 : x+y ≤ 288
    · use_tile 2 176 0 112
    by_cases hX3 : x ≤ 240
    · use_tile 9 240 112 (-64)
    by_cases hX4 : x+y ≤ 308
    · use_tile 20 240 57 11
    by_cases hX5 : x ≤ 248
    · use_tile 27 248 68 (-8)
    by_cases hX6 : x+y ≤ 316
    · use_tile 23 248 60 8
    by_cases hX7 : x ≤ 268
    · use_tile 28 268 68 (-20)
    by_cases hX8 : x+y ≤ 336
    · use_tile 16 268 48 20
    by_cases hX9 : x ≤ 336
    · use_tile 7 336 96 (-96)
    use_tile 0 336 0 96
  by_cases hY5 : y ≤ 96
  · by_cases hX0 : x+y ≤ 176
    · use_tile 3 0 0 176
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 176 (-176)
    by_cases hX2 : x+y ≤ 288
    · use_tile 2 176 0 112
    by_cases hX3 : x ≤ 240
    · use_tile 9 240 112 (-64)
    by_cases hX4 : x+y ≤ 336
    · use_tile 26 240 68 28
    by_cases hX5 : x ≤ 336
    · use_tile 7 336 96 (-96)
    use_tile 0 336 0 96
  by_cases hY6 : y ≤ 112
  · by_cases hX0 : x+y ≤ 176
    · use_tile 3 0 0 176
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 176 (-176)
    by_cases hX2 : x+y ≤ 288
    · use_tile 2 176 0 112
    by_cases hX3 : x ≤ 240
    · use_tile 9 240 112 (-64)
    by_cases hX4 : x+y ≤ 352
    · use_tile 6 240 96 16
    by_cases hX5 : x ≤ 256
    · use_tile 11 256 176 (-80)
    use_tile 5 256 96 80
  by_cases hY7 : y ≤ 176
  · by_cases hX0 : x+y ≤ 176
    · use_tile 3 0 0 176
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 176 (-176)
    by_cases hX2 : x+y ≤ 352
    · use_tile 8 176 112 64
    by_cases hX3 : x ≤ 256
    · use_tile 11 256 176 (-80)
    use_tile 5 256 96 80
  use_tile 10 0 176 256

theorem certificate29 : PerfectTable 432 table29 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover29⟩

theorem perfect29 : HasPerfectDissection 29 :=
  let h := certificate29
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 432) table29
    h.nonzero h.unique h.bounded h.separated h.cover


private theorem split_disconnected {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ¬ IsPreconnected (Icc a b ∪ Icc c d) := by
  intro conn
  have left : b ∈ Icc a b ∪ Icc c d := Or.inl ⟨hab,le_rfl⟩
  have right : c ∈ Icc a b ∪ Icc c d := Or.inr ⟨le_rfl,hcd⟩
  have mid := conn.ordConnected.out' left right
    (show (b+c)/2 ∈ Icc b c by constructor <;> linarith)
  rcases mid with h|h
  · have := h.2
    linarith
  · have := h.1
    linarith


theorem split_line_exact28 :
    verticalSides table28 208 = Icc (46 : ℝ) 53 ∪ Icc 78 143 := by
  have cases : ∀ i : Fin 28, (table28 i).a = 208 →
      ((table28 i).b = 78 ∧ (table28 i).d = 65) ∨
      ((table28 i).b = 143 ∧ (table28 i).d = -65) ∨
      ((table28 i).b = 46 ∧ (table28 i).d = 7) ∨
      ((table28 i).b = 48 ∧ (table28 i).d = -2) ∨
      ((table28 i).b = 53 ∧ (table28 i).d = -5) := by decide +kernel
  ext y
  constructor
  · rintro ⟨i,hi,lo,up⟩
    rcases cases i hi with ⟨b,d⟩ | ⟨b,d⟩ | ⟨b,d⟩ | ⟨b,d⟩ | ⟨b,d⟩ <;>
      norm_num [b,d] at lo up <;> first | left; constructor <;> linarith | right; constructor <;> linarith
  · rintro (h | h)
    · refine ⟨22,by decide,?_⟩
      change (46 : ℝ) ≤ y ∧ y ≤ 53
      exact h
    · refine ⟨5,by decide,?_⟩
      change (78 : ℝ) ≤ y ∧ y ≤ 143
      exact h

theorem disconnected_line28 : ¬ IsPreconnected (verticalSides table28 208) := by
  rw [split_line_exact28]
  exact split_disconnected (by norm_num) (by norm_num) (by norm_num)


theorem split_line_exact29 :
    verticalSides table29 256 = Icc (48 : ℝ) 60 ∪ Icc 96 176 := by
  have cases : ∀ i : Fin 29, (table29 i).a = 256 →
      ((table29 i).b = 96 ∧ (table29 i).d = 80) ∨
      ((table29 i).b = 176 ∧ (table29 i).d = -80) ∨
      ((table29 i).b = 48 ∧ (table29 i).d = 12) ∨
      ((table29 i).b = 55 ∧ (table29 i).d = -7) ∨
      ((table29 i).b = 60 ∧ (table29 i).d = -5) := by decide +kernel
  ext y
  constructor
  · rintro ⟨i,hi,lo,up⟩
    rcases cases i hi with ⟨b,d⟩ | ⟨b,d⟩ | ⟨b,d⟩ | ⟨b,d⟩ | ⟨b,d⟩ <;>
      norm_num [b,d] at lo up <;> first | left; constructor <;> linarith | right; constructor <;> linarith
  · rintro (h | h)
    · refine ⟨15,by decide,?_⟩
      change (48 : ℝ) ≤ y ∧ y ≤ 60
      exact h
    · refine ⟨5,by decide,?_⟩
      change (96 : ℝ) ≤ y ∧ y ≤ 176
      exact h

theorem disconnected_line29 : ¬ IsPreconnected (verticalSides table29 256) := by
  rw [split_line_exact29]
  exact split_disconnected (by norm_num) (by norm_num) (by norm_num)

end NS

namespace TriLower

/-- Perfect nonseparated dissections occur at every order from 28 onward. -/
theorem nonseparated_perfect_dissection_of_ge_twenty_eight {n : ℕ} (hn : 28 ≤ n) :
    HasNonseparatedPerfectDissection n := by
  by_cases large : 30 ≤ n
  · exact nonseparated_perfect_dissection_of_ge_thirty large
  have small : n = 28 ∨ n = 29 := by omega
  rcases small with rfl | rfl
  · exact Or.inl ⟨351,NS.table28,208,by decide,NS.certificate28,NS.disconnected_line28⟩
  · exact Or.inl ⟨432,NS.table29,256,by decide,NS.certificate29,NS.disconnected_line29⟩

end TriLower
#print axioms NS.certificate28
#print axioms NS.certificate29
#print axioms NS.split_line_exact28
#print axioms NS.split_line_exact29
#print axioms TriLower.nonseparated_perfect_dissection_of_ge_twenty_eight
