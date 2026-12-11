import AlternatingShellRecurrence

/-! A side-248 dissection with a three-corner junction at three eighths of its left side. -/

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.Shell31
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private def seedTiles : Fin 22 → Tile :=
  ![⟨0, 0, 84⟩,
    ⟨0, 84, 9⟩,
    ⟨0, 93, 7⟩,
    ⟨0, 100, 148⟩,
    ⟨7, 93, 2⟩,
    ⟨7, 95, 5⟩,
    ⟨7, 100, -7⟩,
    ⟨9, 84, 11⟩,
    ⟨9, 93, -9⟩,
    ⟨9, 95, -2⟩,
    ⟨12, 92, 8⟩,
    ⟨12, 95, -3⟩,
    ⟨12, 100, -5⟩,
    ⟨20, 64, 28⟩,
    ⟨20, 84, -20⟩,
    ⟨20, 92, -8⟩,
    ⟨48, 64, 36⟩,
    ⟨48, 100, -36⟩,
    ⟨84, 0, 64⟩,
    ⟨84, 64, -64⟩,
    ⟨148, 0, 100⟩,
    ⟨148, 100, -100⟩]

local macro "in_tile " i:num a:term:arg b:term:arg d:term:arg
    lo:term:arg hi:term:arg left:term:arg right:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [$lo,$hi,$left,$right]⟩)

private theorem strip0 (x y : ℝ) (hx : 0≤x) (lo : 0≤y) (hi : y≤64) (endX : x+y≤248) :
    ∃ i, inside (seedTiles i) x y := by
  by_cases h0 : x+y≤84
  · in_tile 0 0 0 84 lo hi hx h0
  by_cases h1 : x≤84
  · in_tile 19 84 64 (-64) lo hi h0 h1
  by_cases h2 : x+y≤148
  · in_tile 18 84 0 64 lo hi h1 h2
  by_cases h3 : x≤148
  · in_tile 21 148 100 (-100) lo hi h2 h3
  in_tile 20 148 0 100 lo hi h3 endX

private theorem strip1 (x y : ℝ) (hx : 0≤x) (lo : 64≤y) (hi : y≤84) (endX : x+y≤248) :
    ∃ i, inside (seedTiles i) x y := by
  by_cases h0 : x+y≤84
  · in_tile 0 0 0 84 lo hi hx h0
  by_cases h1 : x≤20
  · in_tile 14 20 84 (-20) lo hi h0 h1
  by_cases h2 : x+y≤112
  · in_tile 13 20 64 28 lo hi h1 h2
  by_cases h3 : x≤48
  · in_tile 17 48 100 (-36) lo hi h2 h3
  by_cases h4 : x+y≤148
  · in_tile 16 48 64 36 lo hi h3 h4
  by_cases h5 : x≤148
  · in_tile 21 148 100 (-100) lo hi h4 h5
  in_tile 20 148 0 100 lo hi h5 endX

private theorem strip2 (x y : ℝ) (hx : 0≤x) (lo : 84≤y) (hi : y≤92) (endX : x+y≤248) :
    ∃ i, inside (seedTiles i) x y := by
  by_cases h0 : x+y≤93
  · in_tile 1 0 84 9 lo hi hx h0
  by_cases h1 : x≤9
  · in_tile 8 9 93 (-9) lo hi h0 h1
  by_cases h2 : x+y≤104
  · in_tile 7 9 84 11 lo hi h1 h2
  by_cases h3 : x≤20
  · in_tile 15 20 92 (-8) lo hi h2 h3
  by_cases h4 : x+y≤112
  · in_tile 13 20 64 28 lo hi h3 h4
  by_cases h5 : x≤48
  · in_tile 17 48 100 (-36) lo hi h4 h5
  by_cases h6 : x+y≤148
  · in_tile 16 48 64 36 lo hi h5 h6
  by_cases h7 : x≤148
  · in_tile 21 148 100 (-100) lo hi h6 h7
  in_tile 20 148 0 100 lo hi h7 endX

private theorem strip3 (x y : ℝ) (hx : 0≤x) (lo : 92≤y) (hi : y≤93) (endX : x+y≤248) :
    ∃ i, inside (seedTiles i) x y := by
  by_cases h0 : x+y≤93
  · in_tile 1 0 84 9 lo hi hx h0
  by_cases h1 : x≤9
  · in_tile 8 9 93 (-9) lo hi h0 h1
  by_cases h2 : x+y≤104
  · in_tile 7 9 84 11 lo hi h1 h2
  by_cases h3 : x≤12
  · in_tile 11 12 95 (-3) lo hi h2 h3
  by_cases h4 : x+y≤112
  · in_tile 10 12 92 8 lo hi h3 h4
  by_cases h5 : x≤48
  · in_tile 17 48 100 (-36) lo hi h4 h5
  by_cases h6 : x+y≤148
  · in_tile 16 48 64 36 lo hi h5 h6
  by_cases h7 : x≤148
  · in_tile 21 148 100 (-100) lo hi h6 h7
  in_tile 20 148 0 100 lo hi h7 endX

private theorem strip4 (x y : ℝ) (hx : 0≤x) (lo : 93≤y) (hi : y≤95) (endX : x+y≤248) :
    ∃ i, inside (seedTiles i) x y := by
  by_cases h0 : x+y≤100
  · in_tile 2 0 93 7 lo hi hx h0
  by_cases h1 : x≤7
  · in_tile 6 7 100 (-7) lo hi h0 h1
  by_cases h2 : x+y≤102
  · in_tile 4 7 93 2 lo hi h1 h2
  by_cases h3 : x≤9
  · in_tile 9 9 95 (-2) lo hi h2 h3
  by_cases h4 : x+y≤104
  · in_tile 7 9 84 11 lo hi h3 h4
  by_cases h5 : x≤12
  · in_tile 11 12 95 (-3) lo hi h4 h5
  by_cases h6 : x+y≤112
  · in_tile 10 12 92 8 lo hi h5 h6
  by_cases h7 : x≤48
  · in_tile 17 48 100 (-36) lo hi h6 h7
  by_cases h8 : x+y≤148
  · in_tile 16 48 64 36 lo hi h7 h8
  by_cases h9 : x≤148
  · in_tile 21 148 100 (-100) lo hi h8 h9
  in_tile 20 148 0 100 lo hi h9 endX

private theorem strip5 (x y : ℝ) (hx : 0≤x) (lo : 95≤y) (hi : y≤100) (endX : x+y≤248) :
    ∃ i, inside (seedTiles i) x y := by
  by_cases h0 : x+y≤100
  · in_tile 2 0 93 7 lo hi hx h0
  by_cases h1 : x≤7
  · in_tile 6 7 100 (-7) lo hi h0 h1
  by_cases h2 : x+y≤107
  · in_tile 5 7 95 5 lo hi h1 h2
  by_cases h3 : x≤12
  · in_tile 12 12 100 (-5) lo hi h2 h3
  by_cases h4 : x+y≤112
  · in_tile 10 12 92 8 lo hi h3 h4
  by_cases h5 : x≤48
  · in_tile 17 48 100 (-36) lo hi h4 h5
  by_cases h6 : x+y≤148
  · in_tile 16 48 64 36 lo hi h5 h6
  by_cases h7 : x≤148
  · in_tile 21 148 100 (-100) lo hi h6 h7
  in_tile 20 148 0 100 lo hi h7 endX

private theorem strip6 (x y : ℝ) (hx : 0≤x) (lo : 100≤y) (endX : x+y≤248) :
    ∃ i, inside (seedTiles i) x y := by
  in_tile 3 0 100 148 lo lo hx endX

private theorem seedCover (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hs : x+y≤248) :
    ∃ i, inside (seedTiles i) x y := by
  by_cases h0 : y≤64
  · apply strip0 x y hx (by linarith) h0 hs
  by_cases h1 : y≤84
  · apply strip1 x y hx (by linarith) h1 hs
  by_cases h2 : y≤92
  · apply strip2 x y hx (by linarith) h2 hs
  by_cases h3 : y≤93
  · apply strip3 x y hx (by linarith) h3 hs
  by_cases h4 : y≤95
  · apply strip4 x y hx (by linarith) h4 hs
  by_cases h5 : y≤100
  · apply strip5 x y hx (by linarith) h5 hs
  exact strip6 x y hx (by linarith) hs

/-- A 22-row seed whose left boundary and signed widths satisfy the alternating construction. -/
def seed22 : Ready 22 0 where
  scale := 248
  pos := by decide
  tiles := seedTiles
  valid := ⟨by decide,by decide +kernel,by decide,by decide +kernel,seedCover⟩
  small := by decide +kernel
  points := ⟨Fin.elim0,fun j => Fin.elim0 j⟩
  nonnegative := fun j => Fin.elim0 j
  six := fun j => Fin.elim0 j
  safe := by unfold Avoids; decide +kernel
  height := 93
  fraction := by decide
  rim := ⟨![1, 2, 8],by decide⟩
  hit := by decide +kernel

/-- After j enlargements, the 22-tile seed supports 2j distinct sixfold vertices. -/
theorem alternating_shell_from_22 (j : ℕ) :
    HasManySixfoldVertices (22+31*j) (2*j) := by
  have grow (i : ℕ) : Nonempty (Ready (22+31*i) (2*i)) := by
    induction i with
    | zero => exact ⟨seed22⟩
    | succ i ih =>
      obtain ⟨B⟩ := ih
      exact (show 31+(22+31*i)=22+31*(i+1) by omega) ▸
        (show 2*i+2=2*(i+1) by omega) ▸ ⟨step B⟩
  obtain ⟨B⟩ := grow j
  exact B.toMarkedTable.geometric

end TriLower.Shell31
