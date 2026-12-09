import NonseparatedTables

/-! Perfect tables with sixfold vertices at orders 30 and 31. -/
open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable
namespace TriLower.ShortCross
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

local macro "use_tile " i:num a:term:arg b:term:arg d:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith⟩)

/-- The 30-tile lattice table in an outer triangle of side 432. -/
def table30 : Fin 30 → Tile :=
  ![⟨0, 0, 96⟩,
    ⟨0, 96, 48⟩,
    ⟨0, 144, 84⟩,
    ⟨0, 228, 204⟩,
    ⟨48, 144, -48⟩,
    ⟨84, 108, 120⟩,
    ⟨84, 144, -36⟩,
    ⟨84, 228, -84⟩,
    ⟨96, 0, 108⟩,
    ⟨96, 96, -96⟩,
    ⟨96, 108, -12⟩,
    ⟨204, 0, 228⟩,
    ⟨204, 108, -108⟩,
    ⟨204, 228, -120⟩,
    ⟨84, 96, 12⟩,
    ⟨77, 96, 7⟩,
    ⟨68, 96, 9⟩,
    ⟨48, 96, 20⟩,
    ⟨79, 103, 5⟩,
    ⟨77, 103, 2⟩,
    ⟨84, 103, -7⟩,
    ⟨68, 105, 11⟩,
    ⟨79, 105, -2⟩,
    ⟨77, 105, -9⟩,
    ⟨76, 108, 8⟩,
    ⟨84, 108, -5⟩,
    ⟨79, 108, -3⟩,
    ⟨48, 116, 28⟩,
    ⟨76, 116, -8⟩,
    ⟨68, 116, -20⟩]

theorem cover30 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 432) :
    ∃ i, inside (table30 i) x y := by
  by_cases hY0 : y ≤ 96
  · by_cases hX0 : x+y ≤ 96
    · use_tile 0 0 0 96
    by_cases hX1 : x ≤ 96
    · use_tile 9 96 96 (-96)
    by_cases hX2 : x+y ≤ 204
    · use_tile 8 96 0 108
    by_cases hX3 : x ≤ 204
    · use_tile 12 204 108 (-108)
    use_tile 11 204 0 228
  by_cases hY1 : y ≤ 103
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 96 48
    by_cases hX1 : x ≤ 48
    · use_tile 4 48 144 (-48)
    by_cases hX2 : x+y ≤ 164
    · use_tile 17 48 96 20
    by_cases hX3 : x ≤ 68
    · use_tile 29 68 116 (-20)
    by_cases hX4 : x+y ≤ 173
    · use_tile 16 68 96 9
    by_cases hX5 : x ≤ 77
    · use_tile 23 77 105 (-9)
    by_cases hX6 : x+y ≤ 180
    · use_tile 15 77 96 7
    by_cases hX7 : x ≤ 84
    · use_tile 20 84 103 (-7)
    by_cases hX8 : x+y ≤ 192
    · use_tile 14 84 96 12
    by_cases hX9 : x ≤ 96
    · use_tile 10 96 108 (-12)
    by_cases hX10 : x+y ≤ 204
    · use_tile 8 96 0 108
    by_cases hX11 : x ≤ 204
    · use_tile 12 204 108 (-108)
    use_tile 11 204 0 228
  by_cases hY2 : y ≤ 105
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 96 48
    by_cases hX1 : x ≤ 48
    · use_tile 4 48 144 (-48)
    by_cases hX2 : x+y ≤ 164
    · use_tile 17 48 96 20
    by_cases hX3 : x ≤ 68
    · use_tile 29 68 116 (-20)
    by_cases hX4 : x+y ≤ 173
    · use_tile 16 68 96 9
    by_cases hX5 : x ≤ 77
    · use_tile 23 77 105 (-9)
    by_cases hX6 : x+y ≤ 182
    · use_tile 19 77 103 2
    by_cases hX7 : x ≤ 79
    · use_tile 22 79 105 (-2)
    by_cases hX8 : x+y ≤ 187
    · use_tile 18 79 103 5
    by_cases hX9 : x ≤ 84
    · use_tile 25 84 108 (-5)
    by_cases hX10 : x+y ≤ 192
    · use_tile 14 84 96 12
    by_cases hX11 : x ≤ 96
    · use_tile 10 96 108 (-12)
    by_cases hX12 : x+y ≤ 204
    · use_tile 8 96 0 108
    by_cases hX13 : x ≤ 204
    · use_tile 12 204 108 (-108)
    use_tile 11 204 0 228
  by_cases hY3 : y ≤ 108
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 96 48
    by_cases hX1 : x ≤ 48
    · use_tile 4 48 144 (-48)
    by_cases hX2 : x+y ≤ 164
    · use_tile 17 48 96 20
    by_cases hX3 : x ≤ 68
    · use_tile 29 68 116 (-20)
    by_cases hX4 : x+y ≤ 184
    · use_tile 21 68 105 11
    by_cases hX5 : x ≤ 79
    · use_tile 26 79 108 (-3)
    by_cases hX6 : x+y ≤ 187
    · use_tile 18 79 103 5
    by_cases hX7 : x ≤ 84
    · use_tile 25 84 108 (-5)
    by_cases hX8 : x+y ≤ 192
    · use_tile 14 84 96 12
    by_cases hX9 : x ≤ 96
    · use_tile 10 96 108 (-12)
    by_cases hX10 : x+y ≤ 204
    · use_tile 8 96 0 108
    by_cases hX11 : x ≤ 204
    · use_tile 12 204 108 (-108)
    use_tile 11 204 0 228
  by_cases hY4 : y ≤ 116
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 96 48
    by_cases hX1 : x ≤ 48
    · use_tile 4 48 144 (-48)
    by_cases hX2 : x+y ≤ 164
    · use_tile 17 48 96 20
    by_cases hX3 : x ≤ 68
    · use_tile 29 68 116 (-20)
    by_cases hX4 : x+y ≤ 184
    · use_tile 21 68 105 11
    by_cases hX5 : x ≤ 76
    · use_tile 28 76 116 (-8)
    by_cases hX6 : x+y ≤ 192
    · use_tile 24 76 108 8
    by_cases hX7 : x ≤ 84
    · use_tile 6 84 144 (-36)
    by_cases hX8 : x+y ≤ 312
    · use_tile 5 84 108 120
    by_cases hX9 : x ≤ 204
    · use_tile 13 204 228 (-120)
    use_tile 11 204 0 228
  by_cases hY5 : y ≤ 144
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 96 48
    by_cases hX1 : x ≤ 48
    · use_tile 4 48 144 (-48)
    by_cases hX2 : x+y ≤ 192
    · use_tile 27 48 116 28
    by_cases hX3 : x ≤ 84
    · use_tile 6 84 144 (-36)
    by_cases hX4 : x+y ≤ 312
    · use_tile 5 84 108 120
    by_cases hX5 : x ≤ 204
    · use_tile 13 204 228 (-120)
    use_tile 11 204 0 228
  by_cases hY6 : y ≤ 228
  · by_cases hX0 : x+y ≤ 228
    · use_tile 2 0 144 84
    by_cases hX1 : x ≤ 84
    · use_tile 7 84 228 (-84)
    by_cases hX2 : x+y ≤ 312
    · use_tile 5 84 108 120
    by_cases hX3 : x ≤ 204
    · use_tile 13 204 228 (-120)
    use_tile 11 204 0 228
  use_tile 3 0 228 204

theorem certificate30 : CertifiedTable 432 table30 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover30⟩

theorem perfect30 : HasPerfectDissection 30 :=
  let h := certificate30
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 432) table30
    h.nonzero h.unique h.bounded h.separated h.cover

/-- The 31-tile lattice table in an outer triangle of side 288. -/
def table31 : Fin 31 → Tile :=
  ![⟨0, 0, 84⟩,
    ⟨0, 84, 60⟩,
    ⟨0, 144, 144⟩,
    ⟨60, 84, 24⟩,
    ⟨60, 108, 36⟩,
    ⟨60, 144, -60⟩,
    ⟨84, 0, 108⟩,
    ⟨84, 84, -84⟩,
    ⟨84, 108, -24⟩,
    ⟨96, 108, -12⟩,
    ⟨96, 144, -36⟩,
    ⟨144, 96, 48⟩,
    ⟨144, 144, -48⟩,
    ⟨192, 0, 96⟩,
    ⟨192, 96, -96⟩,
    ⟨96, 96, 12⟩,
    ⟨96, 108, 7⟩,
    ⟨96, 115, 9⟩,
    ⟨96, 124, 20⟩,
    ⟨103, 101, 5⟩,
    ⟨103, 106, 2⟩,
    ⟨103, 108, -7⟩,
    ⟨105, 104, 11⟩,
    ⟨105, 106, -2⟩,
    ⟨105, 115, -9⟩,
    ⟨108, 96, 8⟩,
    ⟨108, 101, -5⟩,
    ⟨108, 104, -3⟩,
    ⟨116, 96, 28⟩,
    ⟨116, 104, -8⟩,
    ⟨116, 124, -20⟩]

theorem cover31 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 288) :
    ∃ i, inside (table31 i) x y := by
  by_cases hY0 : y ≤ 84
  · by_cases hX0 : x+y ≤ 84
    · use_tile 0 0 0 84
    by_cases hX1 : x ≤ 84
    · use_tile 7 84 84 (-84)
    by_cases hX2 : x+y ≤ 192
    · use_tile 6 84 0 108
    by_cases hX3 : x ≤ 192
    · use_tile 14 192 96 (-96)
    use_tile 13 192 0 96
  by_cases hY1 : y ≤ 96
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 84 60
    by_cases hX1 : x ≤ 60
    · use_tile 5 60 144 (-60)
    by_cases hX2 : x+y ≤ 168
    · use_tile 3 60 84 24
    by_cases hX3 : x ≤ 84
    · use_tile 8 84 108 (-24)
    by_cases hX4 : x+y ≤ 192
    · use_tile 6 84 0 108
    by_cases hX5 : x ≤ 192
    · use_tile 14 192 96 (-96)
    use_tile 13 192 0 96
  by_cases hY2 : y ≤ 101
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 84 60
    by_cases hX1 : x ≤ 60
    · use_tile 5 60 144 (-60)
    by_cases hX2 : x+y ≤ 168
    · use_tile 3 60 84 24
    by_cases hX3 : x ≤ 84
    · use_tile 8 84 108 (-24)
    by_cases hX4 : x+y ≤ 192
    · use_tile 6 84 0 108
    by_cases hX5 : x ≤ 96
    · use_tile 9 96 108 (-12)
    by_cases hX6 : x+y ≤ 204
    · use_tile 15 96 96 12
    by_cases hX7 : x ≤ 108
    · use_tile 26 108 101 (-5)
    by_cases hX8 : x+y ≤ 212
    · use_tile 25 108 96 8
    by_cases hX9 : x ≤ 116
    · use_tile 29 116 104 (-8)
    by_cases hX10 : x+y ≤ 240
    · use_tile 28 116 96 28
    by_cases hX11 : x ≤ 144
    · use_tile 12 144 144 (-48)
    use_tile 11 144 96 48
  by_cases hY3 : y ≤ 104
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 84 60
    by_cases hX1 : x ≤ 60
    · use_tile 5 60 144 (-60)
    by_cases hX2 : x+y ≤ 168
    · use_tile 3 60 84 24
    by_cases hX3 : x ≤ 84
    · use_tile 8 84 108 (-24)
    by_cases hX4 : x+y ≤ 192
    · use_tile 6 84 0 108
    by_cases hX5 : x ≤ 96
    · use_tile 9 96 108 (-12)
    by_cases hX6 : x+y ≤ 204
    · use_tile 15 96 96 12
    by_cases hX7 : x ≤ 103
    · use_tile 21 103 108 (-7)
    by_cases hX8 : x+y ≤ 209
    · use_tile 19 103 101 5
    by_cases hX9 : x ≤ 108
    · use_tile 27 108 104 (-3)
    by_cases hX10 : x+y ≤ 212
    · use_tile 25 108 96 8
    by_cases hX11 : x ≤ 116
    · use_tile 29 116 104 (-8)
    by_cases hX12 : x+y ≤ 240
    · use_tile 28 116 96 28
    by_cases hX13 : x ≤ 144
    · use_tile 12 144 144 (-48)
    use_tile 11 144 96 48
  by_cases hY4 : y ≤ 106
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 84 60
    by_cases hX1 : x ≤ 60
    · use_tile 5 60 144 (-60)
    by_cases hX2 : x+y ≤ 168
    · use_tile 3 60 84 24
    by_cases hX3 : x ≤ 84
    · use_tile 8 84 108 (-24)
    by_cases hX4 : x+y ≤ 192
    · use_tile 6 84 0 108
    by_cases hX5 : x ≤ 96
    · use_tile 9 96 108 (-12)
    by_cases hX6 : x+y ≤ 204
    · use_tile 15 96 96 12
    by_cases hX7 : x ≤ 103
    · use_tile 21 103 108 (-7)
    by_cases hX8 : x+y ≤ 209
    · use_tile 19 103 101 5
    by_cases hX9 : x ≤ 105
    · use_tile 23 105 106 (-2)
    by_cases hX10 : x+y ≤ 220
    · use_tile 22 105 104 11
    by_cases hX11 : x ≤ 116
    · use_tile 30 116 124 (-20)
    by_cases hX12 : x+y ≤ 240
    · use_tile 28 116 96 28
    by_cases hX13 : x ≤ 144
    · use_tile 12 144 144 (-48)
    use_tile 11 144 96 48
  by_cases hY5 : y ≤ 108
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 84 60
    by_cases hX1 : x ≤ 60
    · use_tile 5 60 144 (-60)
    by_cases hX2 : x+y ≤ 168
    · use_tile 3 60 84 24
    by_cases hX3 : x ≤ 84
    · use_tile 8 84 108 (-24)
    by_cases hX4 : x+y ≤ 192
    · use_tile 6 84 0 108
    by_cases hX5 : x ≤ 96
    · use_tile 9 96 108 (-12)
    by_cases hX6 : x+y ≤ 204
    · use_tile 15 96 96 12
    by_cases hX7 : x ≤ 103
    · use_tile 21 103 108 (-7)
    by_cases hX8 : x+y ≤ 211
    · use_tile 20 103 106 2
    by_cases hX9 : x ≤ 105
    · use_tile 24 105 115 (-9)
    by_cases hX10 : x+y ≤ 220
    · use_tile 22 105 104 11
    by_cases hX11 : x ≤ 116
    · use_tile 30 116 124 (-20)
    by_cases hX12 : x+y ≤ 240
    · use_tile 28 116 96 28
    by_cases hX13 : x ≤ 144
    · use_tile 12 144 144 (-48)
    use_tile 11 144 96 48
  by_cases hY6 : y ≤ 115
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 84 60
    by_cases hX1 : x ≤ 60
    · use_tile 5 60 144 (-60)
    by_cases hX2 : x+y ≤ 204
    · use_tile 4 60 108 36
    by_cases hX3 : x ≤ 96
    · use_tile 10 96 144 (-36)
    by_cases hX4 : x+y ≤ 211
    · use_tile 16 96 108 7
    by_cases hX5 : x ≤ 105
    · use_tile 24 105 115 (-9)
    by_cases hX6 : x+y ≤ 220
    · use_tile 22 105 104 11
    by_cases hX7 : x ≤ 116
    · use_tile 30 116 124 (-20)
    by_cases hX8 : x+y ≤ 240
    · use_tile 28 116 96 28
    by_cases hX9 : x ≤ 144
    · use_tile 12 144 144 (-48)
    use_tile 11 144 96 48
  by_cases hY7 : y ≤ 124
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 84 60
    by_cases hX1 : x ≤ 60
    · use_tile 5 60 144 (-60)
    by_cases hX2 : x+y ≤ 204
    · use_tile 4 60 108 36
    by_cases hX3 : x ≤ 96
    · use_tile 10 96 144 (-36)
    by_cases hX4 : x+y ≤ 220
    · use_tile 17 96 115 9
    by_cases hX5 : x ≤ 116
    · use_tile 30 116 124 (-20)
    by_cases hX6 : x+y ≤ 240
    · use_tile 28 116 96 28
    by_cases hX7 : x ≤ 144
    · use_tile 12 144 144 (-48)
    use_tile 11 144 96 48
  by_cases hY8 : y ≤ 144
  · by_cases hX0 : x+y ≤ 144
    · use_tile 1 0 84 60
    by_cases hX1 : x ≤ 60
    · use_tile 5 60 144 (-60)
    by_cases hX2 : x+y ≤ 204
    · use_tile 4 60 108 36
    by_cases hX3 : x ≤ 96
    · use_tile 10 96 144 (-36)
    by_cases hX4 : x+y ≤ 240
    · use_tile 18 96 124 20
    by_cases hX5 : x ≤ 144
    · use_tile 12 144 144 (-48)
    use_tile 11 144 96 48
  use_tile 2 0 144 144

theorem certificate31 : CertifiedTable 288 table31 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover31⟩

theorem perfect31 : HasPerfectDissection 31 :=
  let h := certificate31
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 288) table31
    h.nonzero h.unique h.bounded h.separated h.cover

end TriLower.ShortCross
#print axioms TriLower.ShortCross.certificate30
#print axioms TriLower.ShortCross.certificate31
