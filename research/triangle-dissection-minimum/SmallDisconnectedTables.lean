import NonseparatedTables
import LatticeDissectionEdges

/-! Two explicitly disconnected lattice dissections with the separating gap displayed vertically. -/
open Fig8 Set OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace NS
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

local macro "use_tile " i:num a:term:arg b:term:arg d:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith⟩)

/-- The 30-tile lattice table in an outer triangle of side 624. -/
def table30 : Fin 30 → Tile :=
  ![⟨320, 160, 32⟩,
    ⟨432, 192, -112⟩,
    ⟨304, 0, 128⟩,
    ⟨432, 80, -80⟩,
    ⟨304, 128, -128⟩,
    ⟨0, 0, 304⟩,
    ⟨352, 160, -32⟩,
    ⟨176, 128, 176⟩,
    ⟨320, 304, -144⟩,
    ⟨432, 0, 192⟩,
    ⟨320, 192, 112⟩,
    ⟨352, 80, 80⟩,
    ⟨0, 304, 320⟩,
    ⟨176, 304, -176⟩,
    ⟨327, 121, -5⟩,
    ⟨324, 108, 8⟩,
    ⟨313, 128, -9⟩,
    ⟨324, 116, 3⟩,
    ⟨352, 108, -28⟩,
    ⟨332, 116, -8⟩,
    ⟨313, 119, 9⟩,
    ⟨324, 119, -11⟩,
    ⟨327, 116, 5⟩,
    ⟨352, 128, -20⟩,
    ⟨332, 128, -12⟩,
    ⟨320, 128, -7⟩,
    ⟨332, 108, 20⟩,
    ⟨322, 121, -2⟩,
    ⟨320, 121, 7⟩,
    ⟨322, 119, 2⟩]

theorem cover30 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 624) :
    ∃ i, inside (table30 i) x y := by
  by_cases hY0 : y ≤ 80
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 432
    · use_tile 3 432 80 (-80)
    use_tile 9 432 0 192
  by_cases hY1 : y ≤ 108
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 352
    · use_tile 18 352 108 (-28)
    by_cases hX4 : x+y ≤ 512
    · use_tile 11 352 80 80
    by_cases hX5 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 9 432 0 192
  by_cases hY2 : y ≤ 116
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 324
    · use_tile 21 324 119 (-11)
    by_cases hX4 : x+y ≤ 440
    · use_tile 15 324 108 8
    by_cases hX5 : x ≤ 332
    · use_tile 19 332 116 (-8)
    by_cases hX6 : x+y ≤ 460
    · use_tile 26 332 108 20
    by_cases hX7 : x ≤ 352
    · use_tile 23 352 128 (-20)
    by_cases hX8 : x+y ≤ 512
    · use_tile 11 352 80 80
    by_cases hX9 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 9 432 0 192
  by_cases hY3 : y ≤ 119
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 324
    · use_tile 21 324 119 (-11)
    by_cases hX4 : x+y ≤ 443
    · use_tile 17 324 116 3
    by_cases hX5 : x ≤ 327
    · use_tile 14 327 121 (-5)
    by_cases hX6 : x+y ≤ 448
    · use_tile 22 327 116 5
    by_cases hX7 : x ≤ 332
    · use_tile 24 332 128 (-12)
    by_cases hX8 : x+y ≤ 460
    · use_tile 26 332 108 20
    by_cases hX9 : x ≤ 352
    · use_tile 23 352 128 (-20)
    by_cases hX10 : x+y ≤ 512
    · use_tile 11 352 80 80
    by_cases hX11 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 9 432 0 192
  by_cases hY4 : y ≤ 121
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 313
    · use_tile 16 313 128 (-9)
    by_cases hX4 : x+y ≤ 441
    · use_tile 20 313 119 9
    by_cases hX5 : x ≤ 322
    · use_tile 27 322 121 (-2)
    by_cases hX6 : x+y ≤ 443
    · use_tile 29 322 119 2
    by_cases hX7 : x ≤ 327
    · use_tile 14 327 121 (-5)
    by_cases hX8 : x+y ≤ 448
    · use_tile 22 327 116 5
    by_cases hX9 : x ≤ 332
    · use_tile 24 332 128 (-12)
    by_cases hX10 : x+y ≤ 460
    · use_tile 26 332 108 20
    by_cases hX11 : x ≤ 352
    · use_tile 23 352 128 (-20)
    by_cases hX12 : x+y ≤ 512
    · use_tile 11 352 80 80
    by_cases hX13 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 9 432 0 192
  by_cases hY5 : y ≤ 128
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 313
    · use_tile 16 313 128 (-9)
    by_cases hX4 : x+y ≤ 441
    · use_tile 20 313 119 9
    by_cases hX5 : x ≤ 320
    · use_tile 25 320 128 (-7)
    by_cases hX6 : x+y ≤ 448
    · use_tile 28 320 121 7
    by_cases hX7 : x ≤ 332
    · use_tile 24 332 128 (-12)
    by_cases hX8 : x+y ≤ 460
    · use_tile 26 332 108 20
    by_cases hX9 : x ≤ 352
    · use_tile 23 352 128 (-20)
    by_cases hX10 : x+y ≤ 512
    · use_tile 11 352 80 80
    by_cases hX11 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 9 432 0 192
  by_cases hY6 : y ≤ 160
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 176
    · use_tile 13 176 304 (-176)
    by_cases hX2 : x+y ≤ 480
    · use_tile 7 176 128 176
    by_cases hX3 : x ≤ 352
    · use_tile 6 352 160 (-32)
    by_cases hX4 : x+y ≤ 512
    · use_tile 11 352 80 80
    by_cases hX5 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 9 432 0 192
  by_cases hY7 : y ≤ 192
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 176
    · use_tile 13 176 304 (-176)
    by_cases hX2 : x+y ≤ 480
    · use_tile 7 176 128 176
    by_cases hX3 : x ≤ 320
    · use_tile 8 320 304 (-144)
    by_cases hX4 : x+y ≤ 512
    · use_tile 0 320 160 32
    by_cases hX5 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 9 432 0 192
  by_cases hY8 : y ≤ 304
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 176
    · use_tile 13 176 304 (-176)
    by_cases hX2 : x+y ≤ 480
    · use_tile 7 176 128 176
    by_cases hX3 : x ≤ 320
    · use_tile 8 320 304 (-144)
    use_tile 10 320 192 112
  use_tile 12 0 304 320

theorem certificate30 : PerfectTable 624 table30 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover30⟩

theorem perfect30 : HasPerfectDissection 30 :=
  let h := certificate30
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 624) table30
    h.nonzero h.unique h.bounded h.separated h.cover

/-- The 32-tile lattice table in an outer triangle of side 1056. -/
def table32 : Fin 32 → Tile :=
  ![⟨320, 160, 32⟩,
    ⟨432, 192, -112⟩,
    ⟨304, 0, 128⟩,
    ⟨432, 80, -80⟩,
    ⟨304, 128, -128⟩,
    ⟨0, 0, 304⟩,
    ⟨352, 160, -32⟩,
    ⟨176, 128, 176⟩,
    ⟨320, 304, -144⟩,
    ⟨320, 192, 112⟩,
    ⟨352, 80, 80⟩,
    ⟨0, 304, 320⟩,
    ⟨176, 304, -176⟩,
    ⟨327, 121, -5⟩,
    ⟨324, 108, 8⟩,
    ⟨313, 128, -9⟩,
    ⟨324, 116, 3⟩,
    ⟨352, 108, -28⟩,
    ⟨332, 116, -8⟩,
    ⟨313, 119, 9⟩,
    ⟨324, 119, -11⟩,
    ⟨327, 116, 5⟩,
    ⟨352, 128, -20⟩,
    ⟨332, 128, -12⟩,
    ⟨320, 128, -7⟩,
    ⟨332, 108, 20⟩,
    ⟨322, 121, -2⟩,
    ⟨320, 121, 7⟩,
    ⟨322, 119, 2⟩,
    ⟨432, 0, 624⟩,
    ⟨0, 624, 432⟩,
    ⟨432, 624, -432⟩]

theorem cover32 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1056) :
    ∃ i, inside (table32 i) x y := by
  by_cases hY0 : y ≤ 80
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 432
    · use_tile 3 432 80 (-80)
    use_tile 29 432 0 624
  by_cases hY1 : y ≤ 108
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 352
    · use_tile 17 352 108 (-28)
    by_cases hX4 : x+y ≤ 512
    · use_tile 10 352 80 80
    by_cases hX5 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 29 432 0 624
  by_cases hY2 : y ≤ 116
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 324
    · use_tile 20 324 119 (-11)
    by_cases hX4 : x+y ≤ 440
    · use_tile 14 324 108 8
    by_cases hX5 : x ≤ 332
    · use_tile 18 332 116 (-8)
    by_cases hX6 : x+y ≤ 460
    · use_tile 25 332 108 20
    by_cases hX7 : x ≤ 352
    · use_tile 22 352 128 (-20)
    by_cases hX8 : x+y ≤ 512
    · use_tile 10 352 80 80
    by_cases hX9 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 29 432 0 624
  by_cases hY3 : y ≤ 119
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 324
    · use_tile 20 324 119 (-11)
    by_cases hX4 : x+y ≤ 443
    · use_tile 16 324 116 3
    by_cases hX5 : x ≤ 327
    · use_tile 13 327 121 (-5)
    by_cases hX6 : x+y ≤ 448
    · use_tile 21 327 116 5
    by_cases hX7 : x ≤ 332
    · use_tile 23 332 128 (-12)
    by_cases hX8 : x+y ≤ 460
    · use_tile 25 332 108 20
    by_cases hX9 : x ≤ 352
    · use_tile 22 352 128 (-20)
    by_cases hX10 : x+y ≤ 512
    · use_tile 10 352 80 80
    by_cases hX11 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 29 432 0 624
  by_cases hY4 : y ≤ 121
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 313
    · use_tile 15 313 128 (-9)
    by_cases hX4 : x+y ≤ 441
    · use_tile 19 313 119 9
    by_cases hX5 : x ≤ 322
    · use_tile 26 322 121 (-2)
    by_cases hX6 : x+y ≤ 443
    · use_tile 28 322 119 2
    by_cases hX7 : x ≤ 327
    · use_tile 13 327 121 (-5)
    by_cases hX8 : x+y ≤ 448
    · use_tile 21 327 116 5
    by_cases hX9 : x ≤ 332
    · use_tile 23 332 128 (-12)
    by_cases hX10 : x+y ≤ 460
    · use_tile 25 332 108 20
    by_cases hX11 : x ≤ 352
    · use_tile 22 352 128 (-20)
    by_cases hX12 : x+y ≤ 512
    · use_tile 10 352 80 80
    by_cases hX13 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 29 432 0 624
  by_cases hY5 : y ≤ 128
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 304
    · use_tile 4 304 128 (-128)
    by_cases hX2 : x+y ≤ 432
    · use_tile 2 304 0 128
    by_cases hX3 : x ≤ 313
    · use_tile 15 313 128 (-9)
    by_cases hX4 : x+y ≤ 441
    · use_tile 19 313 119 9
    by_cases hX5 : x ≤ 320
    · use_tile 24 320 128 (-7)
    by_cases hX6 : x+y ≤ 448
    · use_tile 27 320 121 7
    by_cases hX7 : x ≤ 332
    · use_tile 23 332 128 (-12)
    by_cases hX8 : x+y ≤ 460
    · use_tile 25 332 108 20
    by_cases hX9 : x ≤ 352
    · use_tile 22 352 128 (-20)
    by_cases hX10 : x+y ≤ 512
    · use_tile 10 352 80 80
    by_cases hX11 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 29 432 0 624
  by_cases hY6 : y ≤ 160
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 304 (-176)
    by_cases hX2 : x+y ≤ 480
    · use_tile 7 176 128 176
    by_cases hX3 : x ≤ 352
    · use_tile 6 352 160 (-32)
    by_cases hX4 : x+y ≤ 512
    · use_tile 10 352 80 80
    by_cases hX5 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 29 432 0 624
  by_cases hY7 : y ≤ 192
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 304 (-176)
    by_cases hX2 : x+y ≤ 480
    · use_tile 7 176 128 176
    by_cases hX3 : x ≤ 320
    · use_tile 8 320 304 (-144)
    by_cases hX4 : x+y ≤ 512
    · use_tile 0 320 160 32
    by_cases hX5 : x ≤ 432
    · use_tile 1 432 192 (-112)
    use_tile 29 432 0 624
  by_cases hY8 : y ≤ 304
  · by_cases hX0 : x+y ≤ 304
    · use_tile 5 0 0 304
    by_cases hX1 : x ≤ 176
    · use_tile 12 176 304 (-176)
    by_cases hX2 : x+y ≤ 480
    · use_tile 7 176 128 176
    by_cases hX3 : x ≤ 320
    · use_tile 8 320 304 (-144)
    by_cases hX4 : x+y ≤ 624
    · use_tile 9 320 192 112
    by_cases hX5 : x ≤ 432
    · use_tile 31 432 624 (-432)
    use_tile 29 432 0 624
  by_cases hY9 : y ≤ 624
  · by_cases hX0 : x+y ≤ 624
    · use_tile 11 0 304 320
    by_cases hX1 : x ≤ 432
    · use_tile 31 432 624 (-432)
    use_tile 29 432 0 624
  use_tile 30 0 624 432

theorem certificate32 : PerfectTable 1056 table32 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover32⟩

theorem perfect32 : HasPerfectDissection 32 :=
  let h := certificate32
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 1056) table32
    h.nonzero h.unique h.bounded h.separated h.cover


private def onIntegerEdge {n : ℕ} (T : Fin n → Tile) (x y : ℤ) : Prop :=
  ∃ i, (T i).a = x ∧ min (T i).b ((T i).b+(T i).d) ≤ y ∧ y ≤ max (T i).b ((T i).b+(T i).d)

private instance {n : ℕ} (T : Fin n → Tile) (x y : ℤ) : Decidable (onIntegerEdge T x y) := by
  unfold onIntegerEdge
  infer_instance

private theorem integerEdge_mem {n : ℕ} (T : Fin n → Tile) (x y : ℤ) :
    (y:ℝ) ∈ verticalSides T x ↔ onIntegerEdge T x y := by
  constructor
  · rintro ⟨i,ha,lo,hi⟩
    exact ⟨i,ha,by exact_mod_cast lo,by exact_mod_cast hi⟩
  · rintro ⟨i,ha,lo,hi⟩
    exact ⟨i,ha,by exact_mod_cast lo,by exact_mod_cast hi⟩

private theorem disconnected_of_missing_midpoint {n : ℕ} (T : Fin n → Tile)
    (lo : onIntegerEdge T 320 128) (hi : onIntegerEdge T 320 160)
    (gap : ¬ onIntegerEdge T 320 144) : ¬ IsPreconnected (verticalSides T 320) := by
  intro connected
  have low : (128:ℝ) ∈ verticalSides T 320 := (integerEdge_mem T 320 128).2 lo
  have high : (160:ℝ) ∈ verticalSides T 320 := (integerEdge_mem T 320 160).2 hi
  have mid : (144:ℝ) ∈ Icc (128:ℝ) 160 := by constructor <;> norm_num
  exact gap ((integerEdge_mem T 320 144).1 (connected.ordConnected.out' low high mid))

theorem disconnected_line30 : ¬ IsPreconnected (verticalSides table30 320) :=
  disconnected_of_missing_midpoint table30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem disconnected_line32 : ¬ IsPreconnected (verticalSides table32 320) :=
  disconnected_of_missing_midpoint table32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end NS
#print axioms NS.certificate30
#print axioms NS.certificate32
#print axioms NS.disconnected_line30
#print axioms NS.disconnected_line32

