import ShellPatchCertificate

/-! A pair of 17-tile shells leaves 32 outer tiles when row 25 is removed. -/

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.Shell32
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def tiles : Fin 33 → Tile :=
  ![⟨0, 0, 400⟩,
    ⟨0, 400, 140⟩,
    ⟨0, 540, 660⟩,
    ⟨120, 420, 120⟩,
    ⟨120, 540, -120⟩,
    ⟨140, 260, 100⟩,
    ⟨140, 360, 40⟩,
    ⟨140, 400, -140⟩,
    ⟨180, 360, 60⟩,
    ⟨240, 260, 160⟩,
    ⟨240, 360, -100⟩,
    ⟨240, 420, -60⟩,
    ⟨400, 0, 260⟩,
    ⟨400, 260, -260⟩,
    ⟨660, 0, 540⟩,
    ⟨660, 540, -540⟩,
    ⟨140, 420, -20⟩,
    ⟨147, 400, -7⟩,
    ⟨180, 393, -33⟩,
    ⟨153, 399, -6⟩,
    ⟨147, 393, 6⟩,
    ⟨145, 407, -5⟩,
    ⟨147, 402, -2⟩,
    ⟨140, 400, 7⟩,
    ⟨150, 402, -3⟩,
    ⟨147, 399, 3⟩,
    ⟨153, 407, -8⟩,
    ⟨145, 402, 5⟩,
    ⟨150, 399, 3⟩,
    ⟨153, 420, -13⟩,
    ⟨140, 407, 13⟩,
    ⟨180, 420, -27⟩,
    ⟨153, 393, 27⟩]

local macro "in_tile " i:num a:term:arg b:term:arg d:term:arg
    lo:term:arg hi:term:arg left:term:arg right:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [$lo,$hi,$left,$right]⟩)

private theorem strip0 (x y : ℝ) (hx : 0≤x) (lo : 0≤y) (hi : y≤260) (endX : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤400
  · in_tile 0 0 0 400 lo hi hx h0
  by_cases h1 : x≤400
  · in_tile 13 400 260 (-260) lo hi h0 h1
  by_cases h2 : x+y≤660
  · in_tile 12 400 0 260 lo hi h1 h2
  by_cases h3 : x≤660
  · in_tile 15 660 540 (-540) lo hi h2 h3
  in_tile 14 660 0 540 lo hi h3 endX

private theorem strip1 (x y : ℝ) (hx : 0≤x) (lo : 260≤y) (hi : y≤360) (endX : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤400
  · in_tile 0 0 0 400 lo hi hx h0
  by_cases h1 : x≤140
  · in_tile 7 140 400 (-140) lo hi h0 h1
  by_cases h2 : x+y≤500
  · in_tile 5 140 260 100 lo hi h1 h2
  by_cases h3 : x≤240
  · in_tile 10 240 360 (-100) lo hi h2 h3
  by_cases h4 : x+y≤660
  · in_tile 9 240 260 160 lo hi h3 h4
  by_cases h5 : x≤660
  · in_tile 15 660 540 (-540) lo hi h4 h5
  in_tile 14 660 0 540 lo hi h5 endX

private theorem strip2 (x y : ℝ) (hx : 0≤x) (lo : 360≤y) (hi : y≤393) (endX : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤400
  · in_tile 0 0 0 400 lo hi hx h0
  by_cases h1 : x≤140
  · in_tile 7 140 400 (-140) lo hi h0 h1
  by_cases h2 : x+y≤540
  · in_tile 6 140 360 40 lo hi h1 h2
  by_cases h3 : x≤180
  · in_tile 18 180 393 (-33) lo hi h2 h3
  by_cases h4 : x+y≤600
  · in_tile 8 180 360 60 lo hi h3 h4
  by_cases h5 : x≤240
  · in_tile 11 240 420 (-60) lo hi h4 h5
  by_cases h6 : x+y≤660
  · in_tile 9 240 260 160 lo hi h5 h6
  by_cases h7 : x≤660
  · in_tile 15 660 540 (-540) lo hi h6 h7
  in_tile 14 660 0 540 lo hi h7 endX

private theorem strip3 (x y : ℝ) (hx : 0≤x) (lo : 393≤y) (hi : y≤399) (endX : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤400
  · in_tile 0 0 0 400 lo hi hx h0
  by_cases h1 : x≤140
  · in_tile 7 140 400 (-140) lo hi h0 h1
  by_cases h2 : x+y≤540
  · in_tile 6 140 360 40 lo hi h1 h2
  by_cases h3 : x≤147
  · in_tile 17 147 400 (-7) lo hi h2 h3
  by_cases h4 : x+y≤546
  · in_tile 20 147 393 6 lo hi h3 h4
  by_cases h5 : x≤153
  · in_tile 19 153 399 (-6) lo hi h4 h5
  by_cases h6 : x+y≤573
  · in_tile 32 153 393 27 lo hi h5 h6
  by_cases h7 : x≤180
  · in_tile 31 180 420 (-27) lo hi h6 h7
  by_cases h8 : x+y≤600
  · in_tile 8 180 360 60 lo hi h7 h8
  by_cases h9 : x≤240
  · in_tile 11 240 420 (-60) lo hi h8 h9
  by_cases h10 : x+y≤660
  · in_tile 9 240 260 160 lo hi h9 h10
  by_cases h11 : x≤660
  · in_tile 15 660 540 (-540) lo hi h10 h11
  in_tile 14 660 0 540 lo hi h11 endX

private theorem strip4 (x y : ℝ) (hx : 0≤x) (lo : 399≤y) (hi : y≤400) (endX : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤400
  · in_tile 0 0 0 400 lo hi hx h0
  by_cases h1 : x≤140
  · in_tile 7 140 400 (-140) lo hi h0 h1
  by_cases h2 : x+y≤540
  · in_tile 6 140 360 40 lo hi h1 h2
  by_cases h3 : x≤147
  · in_tile 17 147 400 (-7) lo hi h2 h3
  by_cases h4 : x+y≤549
  · in_tile 25 147 399 3 lo hi h3 h4
  by_cases h5 : x≤150
  · in_tile 24 150 402 (-3) lo hi h4 h5
  by_cases h6 : x+y≤552
  · in_tile 28 150 399 3 lo hi h5 h6
  by_cases h7 : x≤153
  · in_tile 26 153 407 (-8) lo hi h6 h7
  by_cases h8 : x+y≤573
  · in_tile 32 153 393 27 lo hi h7 h8
  by_cases h9 : x≤180
  · in_tile 31 180 420 (-27) lo hi h8 h9
  by_cases h10 : x+y≤600
  · in_tile 8 180 360 60 lo hi h9 h10
  by_cases h11 : x≤240
  · in_tile 11 240 420 (-60) lo hi h10 h11
  by_cases h12 : x+y≤660
  · in_tile 9 240 260 160 lo hi h11 h12
  by_cases h13 : x≤660
  · in_tile 15 660 540 (-540) lo hi h12 h13
  in_tile 14 660 0 540 lo hi h13 endX

private theorem strip5 (x y : ℝ) (hx : 0≤x) (lo : 400≤y) (hi : y≤402) (endX : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤540
  · in_tile 1 0 400 140 lo hi hx h0
  by_cases h1 : x≤140
  · in_tile 16 140 420 (-20) lo hi h0 h1
  by_cases h2 : x+y≤547
  · in_tile 23 140 400 7 lo hi h1 h2
  by_cases h3 : x≤147
  · in_tile 22 147 402 (-2) lo hi h2 h3
  by_cases h4 : x+y≤549
  · in_tile 25 147 399 3 lo hi h3 h4
  by_cases h5 : x≤150
  · in_tile 24 150 402 (-3) lo hi h4 h5
  by_cases h6 : x+y≤552
  · in_tile 28 150 399 3 lo hi h5 h6
  by_cases h7 : x≤153
  · in_tile 26 153 407 (-8) lo hi h6 h7
  by_cases h8 : x+y≤573
  · in_tile 32 153 393 27 lo hi h7 h8
  by_cases h9 : x≤180
  · in_tile 31 180 420 (-27) lo hi h8 h9
  by_cases h10 : x+y≤600
  · in_tile 8 180 360 60 lo hi h9 h10
  by_cases h11 : x≤240
  · in_tile 11 240 420 (-60) lo hi h10 h11
  by_cases h12 : x+y≤660
  · in_tile 9 240 260 160 lo hi h11 h12
  by_cases h13 : x≤660
  · in_tile 15 660 540 (-540) lo hi h12 h13
  in_tile 14 660 0 540 lo hi h13 endX

private theorem strip6 (x y : ℝ) (hx : 0≤x) (lo : 402≤y) (hi : y≤407) (endX : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤540
  · in_tile 1 0 400 140 lo hi hx h0
  by_cases h1 : x≤140
  · in_tile 16 140 420 (-20) lo hi h0 h1
  by_cases h2 : x+y≤547
  · in_tile 23 140 400 7 lo hi h1 h2
  by_cases h3 : x≤145
  · in_tile 21 145 407 (-5) lo hi h2 h3
  by_cases h4 : x+y≤552
  · in_tile 27 145 402 5 lo hi h3 h4
  by_cases h5 : x≤153
  · in_tile 26 153 407 (-8) lo hi h4 h5
  by_cases h6 : x+y≤573
  · in_tile 32 153 393 27 lo hi h5 h6
  by_cases h7 : x≤180
  · in_tile 31 180 420 (-27) lo hi h6 h7
  by_cases h8 : x+y≤600
  · in_tile 8 180 360 60 lo hi h7 h8
  by_cases h9 : x≤240
  · in_tile 11 240 420 (-60) lo hi h8 h9
  by_cases h10 : x+y≤660
  · in_tile 9 240 260 160 lo hi h9 h10
  by_cases h11 : x≤660
  · in_tile 15 660 540 (-540) lo hi h10 h11
  in_tile 14 660 0 540 lo hi h11 endX

private theorem strip7 (x y : ℝ) (hx : 0≤x) (lo : 407≤y) (hi : y≤420) (endX : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤540
  · in_tile 1 0 400 140 lo hi hx h0
  by_cases h1 : x≤140
  · in_tile 16 140 420 (-20) lo hi h0 h1
  by_cases h2 : x+y≤560
  · in_tile 30 140 407 13 lo hi h1 h2
  by_cases h3 : x≤153
  · in_tile 29 153 420 (-13) lo hi h2 h3
  by_cases h4 : x+y≤573
  · in_tile 32 153 393 27 lo hi h3 h4
  by_cases h5 : x≤180
  · in_tile 31 180 420 (-27) lo hi h4 h5
  by_cases h6 : x+y≤600
  · in_tile 8 180 360 60 lo hi h5 h6
  by_cases h7 : x≤240
  · in_tile 11 240 420 (-60) lo hi h6 h7
  by_cases h8 : x+y≤660
  · in_tile 9 240 260 160 lo hi h7 h8
  by_cases h9 : x≤660
  · in_tile 15 660 540 (-540) lo hi h8 h9
  in_tile 14 660 0 540 lo hi h9 endX

private theorem strip8 (x y : ℝ) (hx : 0≤x) (lo : 420≤y) (hi : y≤540) (endX : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤540
  · in_tile 1 0 400 140 lo hi hx h0
  by_cases h1 : x≤120
  · in_tile 4 120 540 (-120) lo hi h0 h1
  by_cases h2 : x+y≤660
  · in_tile 3 120 420 120 lo hi h1 h2
  by_cases h3 : x≤660
  · in_tile 15 660 540 (-540) lo hi h2 h3
  in_tile 14 660 0 540 lo hi h3 endX

private theorem strip9 (x y : ℝ) (hx : 0≤x) (lo : 540≤y) (_hi : y≤1200) (endX : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  in_tile 2 0 540 660 lo _hi hx endX

theorem cover (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hs : x+y≤1200) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : y≤260
  · apply strip0 x y hx (by linarith) h0 hs
  by_cases h1 : y≤360
  · apply strip1 x y hx (by linarith) h1 hs
  by_cases h2 : y≤393
  · apply strip2 x y hx (by linarith) h2 hs
  by_cases h3 : y≤399
  · apply strip3 x y hx (by linarith) h3 hs
  by_cases h4 : y≤400
  · apply strip4 x y hx (by linarith) h4 hs
  by_cases h5 : y≤402
  · apply strip5 x y hx (by linarith) h5 hs
  by_cases h6 : y≤407
  · apply strip6 x y hx (by linarith) h6 hs
  by_cases h7 : y≤420
  · apply strip7 x y hx (by linarith) h7 hs
  by_cases h8 : y≤540
  · apply strip8 x y hx (by linarith) h8 hs
  exact strip9 x y hx (by linarith) (by linarith) hs

theorem shell_table : ShellTable 1200 tiles 25 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover⟩

end TriLower.Shell32
