import NonseparatedTables

/-! Two parity seeds with sixfold vertices, in their original lattice coordinates. -/
open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable
namespace NS
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

local macro "use_tile " i:num a:term:arg b:term:arg d:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith⟩)

/-- The 33-tile lattice table in an outer triangle of side 195. -/
def table33 : Fin 33 → Tile :=
  ![⟨50, 35, 10⟩,
    ⟨60, 35, -35⟩,
    ⟨0, 60, 40⟩,
    ⟨25, 60, -25⟩,
    ⟨40, 60, -15⟩,
    ⟨40, 100, -40⟩,
    ⟨0, 100, 95⟩,
    ⟨50, 45, -10⟩,
    ⟨95, 45, -45⟩,
    ⟨0, 0, 60⟩,
    ⟨60, 0, 35⟩,
    ⟨25, 35, 25⟩,
    ⟨95, 0, 100⟩,
    ⟨95, 100, -55⟩,
    ⟨62, 45, 6⟩,
    ⟨56, 52, -1⟩,
    ⟨48, 60, -8⟩,
    ⟨62, 51, -6⟩,
    ⟨55, 45, 7⟩,
    ⟨57, 56, -5⟩,
    ⟨40, 72, 28⟩,
    ⟨48, 52, 8⟩,
    ⟨40, 60, 12⟩,
    ⟨68, 72, -16⟩,
    ⟨40, 45, 15⟩,
    ⟨68, 45, 27⟩,
    ⟨52, 72, -12⟩,
    ⟨52, 60, -4⟩,
    ⟨68, 56, -11⟩,
    ⟨52, 56, 16⟩,
    ⟨57, 51, 5⟩,
    ⟨56, 51, 1⟩,
    ⟨55, 52, -7⟩]

theorem cover33 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 195) :
    ∃ i, inside (table33 i) x y := by
  by_cases hY0 : y ≤ 35
  · by_cases hX0 : x+y ≤ 60
    · use_tile 9 0 0 60
    by_cases hX1 : x ≤ 60
    · use_tile 1 60 35 (-35)
    by_cases hX2 : x+y ≤ 95
    · use_tile 10 60 0 35
    by_cases hX3 : x ≤ 95
    · use_tile 8 95 45 (-45)
    use_tile 12 95 0 100
  by_cases hY1 : y ≤ 45
  · by_cases hX0 : x+y ≤ 60
    · use_tile 9 0 0 60
    by_cases hX1 : x ≤ 25
    · use_tile 3 25 60 (-25)
    by_cases hX2 : x+y ≤ 85
    · use_tile 11 25 35 25
    by_cases hX3 : x ≤ 50
    · use_tile 7 50 45 (-10)
    by_cases hX4 : x+y ≤ 95
    · use_tile 0 50 35 10
    by_cases hX5 : x ≤ 95
    · use_tile 8 95 45 (-45)
    use_tile 12 95 0 100
  by_cases hY2 : y ≤ 51
  · by_cases hX0 : x+y ≤ 60
    · use_tile 9 0 0 60
    by_cases hX1 : x ≤ 25
    · use_tile 3 25 60 (-25)
    by_cases hX2 : x+y ≤ 85
    · use_tile 11 25 35 25
    by_cases hX3 : x ≤ 40
    · use_tile 4 40 60 (-15)
    by_cases hX4 : x+y ≤ 100
    · use_tile 24 40 45 15
    by_cases hX5 : x ≤ 55
    · use_tile 32 55 52 (-7)
    by_cases hX6 : x+y ≤ 107
    · use_tile 18 55 45 7
    by_cases hX7 : x ≤ 62
    · use_tile 17 62 51 (-6)
    by_cases hX8 : x+y ≤ 113
    · use_tile 14 62 45 6
    by_cases hX9 : x ≤ 68
    · use_tile 28 68 56 (-11)
    by_cases hX10 : x+y ≤ 140
    · use_tile 25 68 45 27
    by_cases hX11 : x ≤ 95
    · use_tile 13 95 100 (-55)
    use_tile 12 95 0 100
  by_cases hY3 : y ≤ 52
  · by_cases hX0 : x+y ≤ 60
    · use_tile 9 0 0 60
    by_cases hX1 : x ≤ 25
    · use_tile 3 25 60 (-25)
    by_cases hX2 : x+y ≤ 85
    · use_tile 11 25 35 25
    by_cases hX3 : x ≤ 40
    · use_tile 4 40 60 (-15)
    by_cases hX4 : x+y ≤ 100
    · use_tile 24 40 45 15
    by_cases hX5 : x ≤ 55
    · use_tile 32 55 52 (-7)
    by_cases hX6 : x+y ≤ 107
    · use_tile 18 55 45 7
    by_cases hX7 : x ≤ 56
    · use_tile 15 56 52 (-1)
    by_cases hX8 : x+y ≤ 108
    · use_tile 31 56 51 1
    by_cases hX9 : x ≤ 57
    · use_tile 19 57 56 (-5)
    by_cases hX10 : x+y ≤ 113
    · use_tile 30 57 51 5
    by_cases hX11 : x ≤ 68
    · use_tile 28 68 56 (-11)
    by_cases hX12 : x+y ≤ 140
    · use_tile 25 68 45 27
    by_cases hX13 : x ≤ 95
    · use_tile 13 95 100 (-55)
    use_tile 12 95 0 100
  by_cases hY4 : y ≤ 56
  · by_cases hX0 : x+y ≤ 60
    · use_tile 9 0 0 60
    by_cases hX1 : x ≤ 25
    · use_tile 3 25 60 (-25)
    by_cases hX2 : x+y ≤ 85
    · use_tile 11 25 35 25
    by_cases hX3 : x ≤ 40
    · use_tile 4 40 60 (-15)
    by_cases hX4 : x+y ≤ 100
    · use_tile 24 40 45 15
    by_cases hX5 : x ≤ 48
    · use_tile 16 48 60 (-8)
    by_cases hX6 : x+y ≤ 108
    · use_tile 21 48 52 8
    by_cases hX7 : x ≤ 57
    · use_tile 19 57 56 (-5)
    by_cases hX8 : x+y ≤ 113
    · use_tile 30 57 51 5
    by_cases hX9 : x ≤ 68
    · use_tile 28 68 56 (-11)
    by_cases hX10 : x+y ≤ 140
    · use_tile 25 68 45 27
    by_cases hX11 : x ≤ 95
    · use_tile 13 95 100 (-55)
    use_tile 12 95 0 100
  by_cases hY5 : y ≤ 60
  · by_cases hX0 : x+y ≤ 60
    · use_tile 9 0 0 60
    by_cases hX1 : x ≤ 25
    · use_tile 3 25 60 (-25)
    by_cases hX2 : x+y ≤ 85
    · use_tile 11 25 35 25
    by_cases hX3 : x ≤ 40
    · use_tile 4 40 60 (-15)
    by_cases hX4 : x+y ≤ 100
    · use_tile 24 40 45 15
    by_cases hX5 : x ≤ 48
    · use_tile 16 48 60 (-8)
    by_cases hX6 : x+y ≤ 108
    · use_tile 21 48 52 8
    by_cases hX7 : x ≤ 52
    · use_tile 27 52 60 (-4)
    by_cases hX8 : x+y ≤ 124
    · use_tile 29 52 56 16
    by_cases hX9 : x ≤ 68
    · use_tile 23 68 72 (-16)
    by_cases hX10 : x+y ≤ 140
    · use_tile 25 68 45 27
    by_cases hX11 : x ≤ 95
    · use_tile 13 95 100 (-55)
    use_tile 12 95 0 100
  by_cases hY6 : y ≤ 72
  · by_cases hX0 : x+y ≤ 100
    · use_tile 2 0 60 40
    by_cases hX1 : x ≤ 40
    · use_tile 5 40 100 (-40)
    by_cases hX2 : x+y ≤ 112
    · use_tile 22 40 60 12
    by_cases hX3 : x ≤ 52
    · use_tile 26 52 72 (-12)
    by_cases hX4 : x+y ≤ 124
    · use_tile 29 52 56 16
    by_cases hX5 : x ≤ 68
    · use_tile 23 68 72 (-16)
    by_cases hX6 : x+y ≤ 140
    · use_tile 25 68 45 27
    by_cases hX7 : x ≤ 95
    · use_tile 13 95 100 (-55)
    use_tile 12 95 0 100
  by_cases hY7 : y ≤ 100
  · by_cases hX0 : x+y ≤ 100
    · use_tile 2 0 60 40
    by_cases hX1 : x ≤ 40
    · use_tile 5 40 100 (-40)
    by_cases hX2 : x+y ≤ 140
    · use_tile 20 40 72 28
    by_cases hX3 : x ≤ 95
    · use_tile 13 95 100 (-55)
    use_tile 12 95 0 100
  use_tile 6 0 100 95

theorem certificate33 : PerfectTable 195 table33 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover33⟩

theorem perfect33 : HasPerfectDissection 33 :=
  let h := certificate33
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 195) table33
    h.nonzero h.unique h.bounded h.separated h.cover

/-- The 34-tile lattice table in an outer triangle of side 624. -/
def table34 : Fin 34 → Tile :=
  ![⟨160, 112, 32⟩,
    ⟨192, 112, -112⟩,
    ⟨0, 192, 128⟩,
    ⟨80, 192, -80⟩,
    ⟨128, 192, -48⟩,
    ⟨128, 320, -128⟩,
    ⟨0, 320, 304⟩,
    ⟨160, 144, -32⟩,
    ⟨128, 144, 176⟩,
    ⟨304, 144, -144⟩,
    ⟨0, 0, 192⟩,
    ⟨192, 0, 112⟩,
    ⟨304, 0, 320⟩,
    ⟨304, 320, -176⟩,
    ⟨115, 137, 7⟩,
    ⟨128, 131, 13⟩,
    ⟨122, 137, -7⟩,
    ⟨117, 155, -11⟩,
    ⟨123, 129, -17⟩,
    ⟨117, 144, 11⟩,
    ⟨128, 144, -13⟩,
    ⟨106, 155, -26⟩,
    ⟨123, 112, 18⟩,
    ⟨123, 130, -1⟩,
    ⟨80, 112, 43⟩,
    ⟨122, 130, 1⟩,
    ⟨106, 146, 9⟩,
    ⟨122, 131, 6⟩,
    ⟨106, 129, 17⟩,
    ⟨80, 155, 37⟩,
    ⟨115, 144, 2⟩,
    ⟨115, 146, -9⟩,
    ⟨141, 112, 19⟩,
    ⟨141, 131, -19⟩]

theorem cover34 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 624) :
    ∃ i, inside (table34 i) x y := by
  by_cases hY0 : y ≤ 112
  · by_cases hX0 : x+y ≤ 192
    · use_tile 10 0 0 192
    by_cases hX1 : x ≤ 192
    · use_tile 1 192 112 (-112)
    by_cases hX2 : x+y ≤ 304
    · use_tile 11 192 0 112
    by_cases hX3 : x ≤ 304
    · use_tile 9 304 144 (-144)
    use_tile 12 304 0 320
  by_cases hY1 : y ≤ 129
  · by_cases hX0 : x+y ≤ 192
    · use_tile 10 0 0 192
    by_cases hX1 : x ≤ 80
    · use_tile 3 80 192 (-80)
    by_cases hX2 : x+y ≤ 235
    · use_tile 24 80 112 43
    by_cases hX3 : x ≤ 123
    · use_tile 18 123 129 (-17)
    by_cases hX4 : x+y ≤ 253
    · use_tile 22 123 112 18
    by_cases hX5 : x ≤ 141
    · use_tile 33 141 131 (-19)
    by_cases hX6 : x+y ≤ 272
    · use_tile 32 141 112 19
    by_cases hX7 : x ≤ 160
    · use_tile 7 160 144 (-32)
    by_cases hX8 : x+y ≤ 304
    · use_tile 0 160 112 32
    by_cases hX9 : x ≤ 304
    · use_tile 9 304 144 (-144)
    use_tile 12 304 0 320
  by_cases hY2 : y ≤ 130
  · by_cases hX0 : x+y ≤ 192
    · use_tile 10 0 0 192
    by_cases hX1 : x ≤ 80
    · use_tile 3 80 192 (-80)
    by_cases hX2 : x+y ≤ 235
    · use_tile 24 80 112 43
    by_cases hX3 : x ≤ 106
    · use_tile 21 106 155 (-26)
    by_cases hX4 : x+y ≤ 252
    · use_tile 28 106 129 17
    by_cases hX5 : x ≤ 123
    · use_tile 23 123 130 (-1)
    by_cases hX6 : x+y ≤ 253
    · use_tile 22 123 112 18
    by_cases hX7 : x ≤ 141
    · use_tile 33 141 131 (-19)
    by_cases hX8 : x+y ≤ 272
    · use_tile 32 141 112 19
    by_cases hX9 : x ≤ 160
    · use_tile 7 160 144 (-32)
    by_cases hX10 : x+y ≤ 304
    · use_tile 0 160 112 32
    by_cases hX11 : x ≤ 304
    · use_tile 9 304 144 (-144)
    use_tile 12 304 0 320
  by_cases hY3 : y ≤ 131
  · by_cases hX0 : x+y ≤ 192
    · use_tile 10 0 0 192
    by_cases hX1 : x ≤ 80
    · use_tile 3 80 192 (-80)
    by_cases hX2 : x+y ≤ 235
    · use_tile 24 80 112 43
    by_cases hX3 : x ≤ 106
    · use_tile 21 106 155 (-26)
    by_cases hX4 : x+y ≤ 252
    · use_tile 28 106 129 17
    by_cases hX5 : x ≤ 122
    · use_tile 16 122 137 (-7)
    by_cases hX6 : x+y ≤ 253
    · use_tile 25 122 130 1
    by_cases hX7 : x ≤ 141
    · use_tile 33 141 131 (-19)
    by_cases hX8 : x+y ≤ 272
    · use_tile 32 141 112 19
    by_cases hX9 : x ≤ 160
    · use_tile 7 160 144 (-32)
    by_cases hX10 : x+y ≤ 304
    · use_tile 0 160 112 32
    by_cases hX11 : x ≤ 304
    · use_tile 9 304 144 (-144)
    use_tile 12 304 0 320
  by_cases hY4 : y ≤ 137
  · by_cases hX0 : x+y ≤ 192
    · use_tile 10 0 0 192
    by_cases hX1 : x ≤ 80
    · use_tile 3 80 192 (-80)
    by_cases hX2 : x+y ≤ 235
    · use_tile 24 80 112 43
    by_cases hX3 : x ≤ 106
    · use_tile 21 106 155 (-26)
    by_cases hX4 : x+y ≤ 252
    · use_tile 28 106 129 17
    by_cases hX5 : x ≤ 122
    · use_tile 16 122 137 (-7)
    by_cases hX6 : x+y ≤ 259
    · use_tile 27 122 131 6
    by_cases hX7 : x ≤ 128
    · use_tile 20 128 144 (-13)
    by_cases hX8 : x+y ≤ 272
    · use_tile 15 128 131 13
    by_cases hX9 : x ≤ 160
    · use_tile 7 160 144 (-32)
    by_cases hX10 : x+y ≤ 304
    · use_tile 0 160 112 32
    by_cases hX11 : x ≤ 304
    · use_tile 9 304 144 (-144)
    use_tile 12 304 0 320
  by_cases hY5 : y ≤ 144
  · by_cases hX0 : x+y ≤ 192
    · use_tile 10 0 0 192
    by_cases hX1 : x ≤ 80
    · use_tile 3 80 192 (-80)
    by_cases hX2 : x+y ≤ 235
    · use_tile 24 80 112 43
    by_cases hX3 : x ≤ 106
    · use_tile 21 106 155 (-26)
    by_cases hX4 : x+y ≤ 252
    · use_tile 28 106 129 17
    by_cases hX5 : x ≤ 115
    · use_tile 31 115 146 (-9)
    by_cases hX6 : x+y ≤ 259
    · use_tile 14 115 137 7
    by_cases hX7 : x ≤ 128
    · use_tile 20 128 144 (-13)
    by_cases hX8 : x+y ≤ 272
    · use_tile 15 128 131 13
    by_cases hX9 : x ≤ 160
    · use_tile 7 160 144 (-32)
    by_cases hX10 : x+y ≤ 304
    · use_tile 0 160 112 32
    by_cases hX11 : x ≤ 304
    · use_tile 9 304 144 (-144)
    use_tile 12 304 0 320
  by_cases hY6 : y ≤ 146
  · by_cases hX0 : x+y ≤ 192
    · use_tile 10 0 0 192
    by_cases hX1 : x ≤ 80
    · use_tile 3 80 192 (-80)
    by_cases hX2 : x+y ≤ 235
    · use_tile 24 80 112 43
    by_cases hX3 : x ≤ 106
    · use_tile 21 106 155 (-26)
    by_cases hX4 : x+y ≤ 252
    · use_tile 28 106 129 17
    by_cases hX5 : x ≤ 115
    · use_tile 31 115 146 (-9)
    by_cases hX6 : x+y ≤ 261
    · use_tile 30 115 144 2
    by_cases hX7 : x ≤ 117
    · use_tile 17 117 155 (-11)
    by_cases hX8 : x+y ≤ 272
    · use_tile 19 117 144 11
    by_cases hX9 : x ≤ 128
    · use_tile 4 128 192 (-48)
    by_cases hX10 : x+y ≤ 448
    · use_tile 8 128 144 176
    by_cases hX11 : x ≤ 304
    · use_tile 13 304 320 (-176)
    use_tile 12 304 0 320
  by_cases hY7 : y ≤ 155
  · by_cases hX0 : x+y ≤ 192
    · use_tile 10 0 0 192
    by_cases hX1 : x ≤ 80
    · use_tile 3 80 192 (-80)
    by_cases hX2 : x+y ≤ 235
    · use_tile 24 80 112 43
    by_cases hX3 : x ≤ 106
    · use_tile 21 106 155 (-26)
    by_cases hX4 : x+y ≤ 261
    · use_tile 26 106 146 9
    by_cases hX5 : x ≤ 117
    · use_tile 17 117 155 (-11)
    by_cases hX6 : x+y ≤ 272
    · use_tile 19 117 144 11
    by_cases hX7 : x ≤ 128
    · use_tile 4 128 192 (-48)
    by_cases hX8 : x+y ≤ 448
    · use_tile 8 128 144 176
    by_cases hX9 : x ≤ 304
    · use_tile 13 304 320 (-176)
    use_tile 12 304 0 320
  by_cases hY8 : y ≤ 192
  · by_cases hX0 : x+y ≤ 192
    · use_tile 10 0 0 192
    by_cases hX1 : x ≤ 80
    · use_tile 3 80 192 (-80)
    by_cases hX2 : x+y ≤ 272
    · use_tile 29 80 155 37
    by_cases hX3 : x ≤ 128
    · use_tile 4 128 192 (-48)
    by_cases hX4 : x+y ≤ 448
    · use_tile 8 128 144 176
    by_cases hX5 : x ≤ 304
    · use_tile 13 304 320 (-176)
    use_tile 12 304 0 320
  by_cases hY9 : y ≤ 320
  · by_cases hX0 : x+y ≤ 320
    · use_tile 2 0 192 128
    by_cases hX1 : x ≤ 128
    · use_tile 5 128 320 (-128)
    by_cases hX2 : x+y ≤ 448
    · use_tile 8 128 144 176
    by_cases hX3 : x ≤ 304
    · use_tile 13 304 320 (-176)
    use_tile 12 304 0 320
  use_tile 6 0 320 304

theorem certificate34 : PerfectTable 624 table34 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover34⟩

theorem perfect34 : HasPerfectDissection 34 :=
  let h := certificate34
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 624) table34
    h.nonzero h.unique h.bounded h.separated h.cover

end NS
#print axioms NS.certificate33
#print axioms NS.certificate34
