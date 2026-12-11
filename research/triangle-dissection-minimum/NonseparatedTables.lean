import PhysicalLatticeTable

/-! Two explicit perfect equilateral-triangle dissections. Coordinates are
integer pairs in the triangular lattice; the signed width records orientation. -/

open OMA.S_oeis_a290653 Fig8 TriLower.LatticeTable

namespace NS

abbrev PerfectTable (D : ℕ) {n : ℕ} (T : Fin n → Tile) := CertifiedTable D T
noncomputable abbrev region (t : Tile) := tileRegion t

namespace PerfectTable
export TriLower.LatticeTable.CertifiedTable (physical)
end PerfectTable

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

local macro "use_tile " i:num a:term:arg b:term:arg d:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith⟩)

/-- The 31-tile lattice table in an outer triangle of side 234. -/
def table31 : Fin 31 → Tile :=
  ![⟨60, 42, 12⟩,
    ⟨72, 42, -42⟩,
    ⟨0, 72, 48⟩,
    ⟨30, 72, -30⟩,
    ⟨48, 72, -18⟩,
    ⟨48, 120, -48⟩,
    ⟨0, 120, 114⟩,
    ⟨60, 54, -12⟩,
    ⟨114, 54, -54⟩,
    ⟨0, 0, 72⟩,
    ⟨72, 0, 42⟩,
    ⟨30, 42, 30⟩,
    ⟨114, 0, 120⟩,
    ⟨114, 120, -66⟩,
    ⟨58, 74, 2⟩,
    ⟨60, 81, -7⟩,
    ⟨48, 73, 8⟩,
    ⟨53, 81, -5⟩,
    ⟨56, 76, -3⟩,
    ⟨56, 73, -8⟩,
    ⟨48, 54, 19⟩,
    ⟨58, 76, -2⟩,
    ⟨56, 65, 11⟩,
    ⟨67, 74, -9⟩,
    ⟨60, 74, 7⟩,
    ⟨53, 76, 5⟩,
    ⟨67, 54, 20⟩,
    ⟨67, 65, -11⟩,
    ⟨48, 81, 39⟩,
    ⟨87, 54, 27⟩,
    ⟨87, 81, -27⟩]

theorem cover31 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 234) :
    ∃ i, inside (table31 i) x y := by
  by_cases hY0 : y ≤ 42
  · by_cases hX0 : x+y ≤ 72
    · use_tile 9 0 0 72
    by_cases hX1 : x ≤ 72
    · use_tile 1 72 42 (-42)
    by_cases hX2 : x+y ≤ 114
    · use_tile 10 72 0 42
    by_cases hX3 : x ≤ 114
    · use_tile 8 114 54 (-54)
    use_tile 12 114 0 120
  by_cases hY1 : y ≤ 54
  · by_cases hX0 : x+y ≤ 72
    · use_tile 9 0 0 72
    by_cases hX1 : x ≤ 30
    · use_tile 3 30 72 (-30)
    by_cases hX2 : x+y ≤ 102
    · use_tile 11 30 42 30
    by_cases hX3 : x ≤ 60
    · use_tile 7 60 54 (-12)
    by_cases hX4 : x+y ≤ 114
    · use_tile 0 60 42 12
    by_cases hX5 : x ≤ 114
    · use_tile 8 114 54 (-54)
    use_tile 12 114 0 120
  by_cases hY2 : y ≤ 65
  · by_cases hX0 : x+y ≤ 72
    · use_tile 9 0 0 72
    by_cases hX1 : x ≤ 30
    · use_tile 3 30 72 (-30)
    by_cases hX2 : x+y ≤ 102
    · use_tile 11 30 42 30
    by_cases hX3 : x ≤ 48
    · use_tile 4 48 72 (-18)
    by_cases hX4 : x+y ≤ 121
    · use_tile 20 48 54 19
    by_cases hX5 : x ≤ 67
    · use_tile 27 67 65 (-11)
    by_cases hX6 : x+y ≤ 141
    · use_tile 26 67 54 20
    by_cases hX7 : x ≤ 87
    · use_tile 30 87 81 (-27)
    by_cases hX8 : x+y ≤ 168
    · use_tile 29 87 54 27
    by_cases hX9 : x ≤ 114
    · use_tile 13 114 120 (-66)
    use_tile 12 114 0 120
  by_cases hY3 : y ≤ 72
  · by_cases hX0 : x+y ≤ 72
    · use_tile 9 0 0 72
    by_cases hX1 : x ≤ 30
    · use_tile 3 30 72 (-30)
    by_cases hX2 : x+y ≤ 102
    · use_tile 11 30 42 30
    by_cases hX3 : x ≤ 48
    · use_tile 4 48 72 (-18)
    by_cases hX4 : x+y ≤ 121
    · use_tile 20 48 54 19
    by_cases hX5 : x ≤ 56
    · use_tile 19 56 73 (-8)
    by_cases hX6 : x+y ≤ 132
    · use_tile 22 56 65 11
    by_cases hX7 : x ≤ 67
    · use_tile 23 67 74 (-9)
    by_cases hX8 : x+y ≤ 141
    · use_tile 26 67 54 20
    by_cases hX9 : x ≤ 87
    · use_tile 30 87 81 (-27)
    by_cases hX10 : x+y ≤ 168
    · use_tile 29 87 54 27
    by_cases hX11 : x ≤ 114
    · use_tile 13 114 120 (-66)
    use_tile 12 114 0 120
  by_cases hY4 : y ≤ 73
  · by_cases hX0 : x+y ≤ 120
    · use_tile 2 0 72 48
    by_cases hX1 : x ≤ 48
    · use_tile 5 48 120 (-48)
    by_cases hX2 : x+y ≤ 121
    · use_tile 20 48 54 19
    by_cases hX3 : x ≤ 56
    · use_tile 19 56 73 (-8)
    by_cases hX4 : x+y ≤ 132
    · use_tile 22 56 65 11
    by_cases hX5 : x ≤ 67
    · use_tile 23 67 74 (-9)
    by_cases hX6 : x+y ≤ 141
    · use_tile 26 67 54 20
    by_cases hX7 : x ≤ 87
    · use_tile 30 87 81 (-27)
    by_cases hX8 : x+y ≤ 168
    · use_tile 29 87 54 27
    by_cases hX9 : x ≤ 114
    · use_tile 13 114 120 (-66)
    use_tile 12 114 0 120
  by_cases hY5 : y ≤ 74
  · by_cases hX0 : x+y ≤ 120
    · use_tile 2 0 72 48
    by_cases hX1 : x ≤ 48
    · use_tile 5 48 120 (-48)
    by_cases hX2 : x+y ≤ 129
    · use_tile 16 48 73 8
    by_cases hX3 : x ≤ 56
    · use_tile 18 56 76 (-3)
    by_cases hX4 : x+y ≤ 132
    · use_tile 22 56 65 11
    by_cases hX5 : x ≤ 67
    · use_tile 23 67 74 (-9)
    by_cases hX6 : x+y ≤ 141
    · use_tile 26 67 54 20
    by_cases hX7 : x ≤ 87
    · use_tile 30 87 81 (-27)
    by_cases hX8 : x+y ≤ 168
    · use_tile 29 87 54 27
    by_cases hX9 : x ≤ 114
    · use_tile 13 114 120 (-66)
    use_tile 12 114 0 120
  by_cases hY6 : y ≤ 76
  · by_cases hX0 : x+y ≤ 120
    · use_tile 2 0 72 48
    by_cases hX1 : x ≤ 48
    · use_tile 5 48 120 (-48)
    by_cases hX2 : x+y ≤ 129
    · use_tile 16 48 73 8
    by_cases hX3 : x ≤ 56
    · use_tile 18 56 76 (-3)
    by_cases hX4 : x+y ≤ 132
    · use_tile 22 56 65 11
    by_cases hX5 : x ≤ 58
    · use_tile 21 58 76 (-2)
    by_cases hX6 : x+y ≤ 134
    · use_tile 14 58 74 2
    by_cases hX7 : x ≤ 60
    · use_tile 15 60 81 (-7)
    by_cases hX8 : x+y ≤ 141
    · use_tile 24 60 74 7
    by_cases hX9 : x ≤ 87
    · use_tile 30 87 81 (-27)
    by_cases hX10 : x+y ≤ 168
    · use_tile 29 87 54 27
    by_cases hX11 : x ≤ 114
    · use_tile 13 114 120 (-66)
    use_tile 12 114 0 120
  by_cases hY7 : y ≤ 81
  · by_cases hX0 : x+y ≤ 120
    · use_tile 2 0 72 48
    by_cases hX1 : x ≤ 48
    · use_tile 5 48 120 (-48)
    by_cases hX2 : x+y ≤ 129
    · use_tile 16 48 73 8
    by_cases hX3 : x ≤ 53
    · use_tile 17 53 81 (-5)
    by_cases hX4 : x+y ≤ 134
    · use_tile 25 53 76 5
    by_cases hX5 : x ≤ 60
    · use_tile 15 60 81 (-7)
    by_cases hX6 : x+y ≤ 141
    · use_tile 24 60 74 7
    by_cases hX7 : x ≤ 87
    · use_tile 30 87 81 (-27)
    by_cases hX8 : x+y ≤ 168
    · use_tile 29 87 54 27
    by_cases hX9 : x ≤ 114
    · use_tile 13 114 120 (-66)
    use_tile 12 114 0 120
  by_cases hY8 : y ≤ 120
  · by_cases hX0 : x+y ≤ 120
    · use_tile 2 0 72 48
    by_cases hX1 : x ≤ 48
    · use_tile 5 48 120 (-48)
    by_cases hX2 : x+y ≤ 168
    · use_tile 28 48 81 39
    by_cases hX3 : x ≤ 114
    · use_tile 13 114 120 (-66)
    use_tile 12 114 0 120
  use_tile 6 0 120 114

theorem certificate31 : PerfectTable 234 table31 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover31⟩

theorem perfect31 : HasPerfectDissection 31 :=
  let h := certificate31
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 234) table31
    h.nonzero h.unique h.bounded h.separated h.cover

/-- The 36-tile lattice table in an outer triangle of side 1209. -/
def table36 : Fin 36 → Tile :=
  ![⟨310, 217, 62⟩,
    ⟨372, 217, -217⟩,
    ⟨155, 372, -155⟩,
    ⟨248, 372, -93⟩,
    ⟨248, 620, -248⟩,
    ⟨0, 620, 589⟩,
    ⟨310, 279, -62⟩,
    ⟨248, 279, 341⟩,
    ⟨589, 279, -279⟩,
    ⟨0, 0, 372⟩,
    ⟨372, 0, 217⟩,
    ⟨155, 217, 155⟩,
    ⟨589, 0, 620⟩,
    ⟨589, 620, -341⟩,
    ⟨144, 384, -3⟩,
    ⟨144, 392, -8⟩,
    ⟨141, 379, 5⟩,
    ⟨164, 392, -20⟩,
    ⟨136, 392, 28⟩,
    ⟨155, 372, 9⟩,
    ⟨136, 384, 8⟩,
    ⟨146, 379, 2⟩,
    ⟨148, 379, -7⟩,
    ⟨141, 384, -5⟩,
    ⟨144, 381, 11⟩,
    ⟨148, 372, 7⟩,
    ⟨146, 381, -2⟩,
    ⟨155, 381, -9⟩,
    ⟨100, 420, 36⟩,
    ⟨136, 420, -36⟩,
    ⟨164, 372, 84⟩,
    ⟨100, 456, 64⟩,
    ⟨164, 456, -64⟩,
    ⟨0, 372, 148⟩,
    ⟨0, 520, 100⟩,
    ⟨100, 520, -100⟩]

theorem cover36 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1209) :
    ∃ i, inside (table36 i) x y := by
  by_cases hY0 : y ≤ 217
  · by_cases hX0 : x+y ≤ 372
    · use_tile 9 0 0 372
    by_cases hX1 : x ≤ 372
    · use_tile 1 372 217 (-217)
    by_cases hX2 : x+y ≤ 589
    · use_tile 10 372 0 217
    by_cases hX3 : x ≤ 589
    · use_tile 8 589 279 (-279)
    use_tile 12 589 0 620
  by_cases hY1 : y ≤ 279
  · by_cases hX0 : x+y ≤ 372
    · use_tile 9 0 0 372
    by_cases hX1 : x ≤ 155
    · use_tile 2 155 372 (-155)
    by_cases hX2 : x+y ≤ 527
    · use_tile 11 155 217 155
    by_cases hX3 : x ≤ 310
    · use_tile 6 310 279 (-62)
    by_cases hX4 : x+y ≤ 589
    · use_tile 0 310 217 62
    by_cases hX5 : x ≤ 589
    · use_tile 8 589 279 (-279)
    use_tile 12 589 0 620
  by_cases hY2 : y ≤ 372
  · by_cases hX0 : x+y ≤ 372
    · use_tile 9 0 0 372
    by_cases hX1 : x ≤ 155
    · use_tile 2 155 372 (-155)
    by_cases hX2 : x+y ≤ 527
    · use_tile 11 155 217 155
    by_cases hX3 : x ≤ 248
    · use_tile 3 248 372 (-93)
    by_cases hX4 : x+y ≤ 868
    · use_tile 7 248 279 341
    by_cases hX5 : x ≤ 589
    · use_tile 13 589 620 (-341)
    use_tile 12 589 0 620
  by_cases hY3 : y ≤ 379
  · by_cases hX0 : x+y ≤ 520
    · use_tile 33 0 372 148
    by_cases hX1 : x ≤ 148
    · use_tile 22 148 379 (-7)
    by_cases hX2 : x+y ≤ 527
    · use_tile 25 148 372 7
    by_cases hX3 : x ≤ 155
    · use_tile 27 155 381 (-9)
    by_cases hX4 : x+y ≤ 536
    · use_tile 19 155 372 9
    by_cases hX5 : x ≤ 164
    · use_tile 17 164 392 (-20)
    by_cases hX6 : x+y ≤ 620
    · use_tile 30 164 372 84
    by_cases hX7 : x ≤ 248
    · use_tile 4 248 620 (-248)
    by_cases hX8 : x+y ≤ 868
    · use_tile 7 248 279 341
    by_cases hX9 : x ≤ 589
    · use_tile 13 589 620 (-341)
    use_tile 12 589 0 620
  by_cases hY4 : y ≤ 381
  · by_cases hX0 : x+y ≤ 520
    · use_tile 33 0 372 148
    by_cases hX1 : x ≤ 141
    · use_tile 23 141 384 (-5)
    by_cases hX2 : x+y ≤ 525
    · use_tile 16 141 379 5
    by_cases hX3 : x ≤ 146
    · use_tile 26 146 381 (-2)
    by_cases hX4 : x+y ≤ 527
    · use_tile 21 146 379 2
    by_cases hX5 : x ≤ 155
    · use_tile 27 155 381 (-9)
    by_cases hX6 : x+y ≤ 536
    · use_tile 19 155 372 9
    by_cases hX7 : x ≤ 164
    · use_tile 17 164 392 (-20)
    by_cases hX8 : x+y ≤ 620
    · use_tile 30 164 372 84
    by_cases hX9 : x ≤ 248
    · use_tile 4 248 620 (-248)
    by_cases hX10 : x+y ≤ 868
    · use_tile 7 248 279 341
    by_cases hX11 : x ≤ 589
    · use_tile 13 589 620 (-341)
    use_tile 12 589 0 620
  by_cases hY5 : y ≤ 384
  · by_cases hX0 : x+y ≤ 520
    · use_tile 33 0 372 148
    by_cases hX1 : x ≤ 141
    · use_tile 23 141 384 (-5)
    by_cases hX2 : x+y ≤ 525
    · use_tile 16 141 379 5
    by_cases hX3 : x ≤ 144
    · use_tile 14 144 384 (-3)
    by_cases hX4 : x+y ≤ 536
    · use_tile 24 144 381 11
    by_cases hX5 : x ≤ 164
    · use_tile 17 164 392 (-20)
    by_cases hX6 : x+y ≤ 620
    · use_tile 30 164 372 84
    by_cases hX7 : x ≤ 248
    · use_tile 4 248 620 (-248)
    by_cases hX8 : x+y ≤ 868
    · use_tile 7 248 279 341
    by_cases hX9 : x ≤ 589
    · use_tile 13 589 620 (-341)
    use_tile 12 589 0 620
  by_cases hY6 : y ≤ 392
  · by_cases hX0 : x+y ≤ 520
    · use_tile 33 0 372 148
    by_cases hX1 : x ≤ 136
    · use_tile 29 136 420 (-36)
    by_cases hX2 : x+y ≤ 528
    · use_tile 20 136 384 8
    by_cases hX3 : x ≤ 144
    · use_tile 15 144 392 (-8)
    by_cases hX4 : x+y ≤ 536
    · use_tile 24 144 381 11
    by_cases hX5 : x ≤ 164
    · use_tile 17 164 392 (-20)
    by_cases hX6 : x+y ≤ 620
    · use_tile 30 164 372 84
    by_cases hX7 : x ≤ 248
    · use_tile 4 248 620 (-248)
    by_cases hX8 : x+y ≤ 868
    · use_tile 7 248 279 341
    by_cases hX9 : x ≤ 589
    · use_tile 13 589 620 (-341)
    use_tile 12 589 0 620
  by_cases hY7 : y ≤ 420
  · by_cases hX0 : x+y ≤ 520
    · use_tile 33 0 372 148
    by_cases hX1 : x ≤ 136
    · use_tile 29 136 420 (-36)
    by_cases hX2 : x+y ≤ 556
    · use_tile 18 136 392 28
    by_cases hX3 : x ≤ 164
    · use_tile 32 164 456 (-64)
    by_cases hX4 : x+y ≤ 620
    · use_tile 30 164 372 84
    by_cases hX5 : x ≤ 248
    · use_tile 4 248 620 (-248)
    by_cases hX6 : x+y ≤ 868
    · use_tile 7 248 279 341
    by_cases hX7 : x ≤ 589
    · use_tile 13 589 620 (-341)
    use_tile 12 589 0 620
  by_cases hY8 : y ≤ 456
  · by_cases hX0 : x+y ≤ 520
    · use_tile 33 0 372 148
    by_cases hX1 : x ≤ 100
    · use_tile 35 100 520 (-100)
    by_cases hX2 : x+y ≤ 556
    · use_tile 28 100 420 36
    by_cases hX3 : x ≤ 164
    · use_tile 32 164 456 (-64)
    by_cases hX4 : x+y ≤ 620
    · use_tile 30 164 372 84
    by_cases hX5 : x ≤ 248
    · use_tile 4 248 620 (-248)
    by_cases hX6 : x+y ≤ 868
    · use_tile 7 248 279 341
    by_cases hX7 : x ≤ 589
    · use_tile 13 589 620 (-341)
    use_tile 12 589 0 620
  by_cases hY9 : y ≤ 520
  · by_cases hX0 : x+y ≤ 520
    · use_tile 33 0 372 148
    by_cases hX1 : x ≤ 100
    · use_tile 35 100 520 (-100)
    by_cases hX2 : x+y ≤ 620
    · use_tile 31 100 456 64
    by_cases hX3 : x ≤ 248
    · use_tile 4 248 620 (-248)
    by_cases hX4 : x+y ≤ 868
    · use_tile 7 248 279 341
    by_cases hX5 : x ≤ 589
    · use_tile 13 589 620 (-341)
    use_tile 12 589 0 620
  by_cases hY10 : y ≤ 620
  · by_cases hX0 : x+y ≤ 620
    · use_tile 34 0 520 100
    by_cases hX1 : x ≤ 248
    · use_tile 4 248 620 (-248)
    by_cases hX2 : x+y ≤ 868
    · use_tile 7 248 279 341
    by_cases hX3 : x ≤ 589
    · use_tile 13 589 620 (-341)
    use_tile 12 589 0 620
  use_tile 5 0 620 589

theorem certificate36 : PerfectTable 1209 table36 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover36⟩

theorem perfect36 : HasPerfectDissection 36 :=
  let h := certificate36
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 1209) table36
    h.nonzero h.unique h.bounded h.separated h.cover

end NS
#print axioms NS.PerfectTable.physical
#print axioms NS.certificate31
#print axioms NS.certificate36
