import ShellPatchCertificate

/-! A 17-tile layout and a 16-tile layout leave 31 rows when row 26 is removed. -/

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.Shell31
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def tiles : Fin 32 → Tile :=
  ![⟨0, 0, 204⟩,
    ⟨0, 204, 84⟩,
    ⟨0, 288, 48⟩,
    ⟨0, 336, 432⟩,
    ⟨48, 288, -48⟩,
    ⟨84, 120, 120⟩,
    ⟨84, 204, -84⟩,
    ⟨84, 240, -36⟩,
    ⟨96, 228, 108⟩,
    ⟨96, 240, -12⟩,
    ⟨96, 336, -96⟩,
    ⟨204, 0, 228⟩,
    ⟨204, 120, -120⟩,
    ⟨204, 228, -108⟩,
    ⟨432, 0, 336⟩,
    ⟨432, 336, -336⟩,
    ⟨84, 240, 12⟩,
    ⟨77, 240, 7⟩,
    ⟨68, 240, 9⟩,
    ⟨48, 240, 20⟩,
    ⟨79, 247, 5⟩,
    ⟨77, 247, 2⟩,
    ⟨84, 247, -7⟩,
    ⟨68, 249, 11⟩,
    ⟨79, 249, -2⟩,
    ⟨77, 249, -9⟩,
    ⟨76, 252, 8⟩,
    ⟨84, 252, -5⟩,
    ⟨79, 252, -3⟩,
    ⟨48, 260, 28⟩,
    ⟨76, 260, -8⟩,
    ⟨68, 260, -20⟩]

local macro "in_tile " i:num a:term:arg b:term:arg d:term:arg
    lo:term:arg hi:term:arg left:term:arg right:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [$lo,$hi,$left,$right]⟩)

private theorem strip0 (x y : ℝ) (hx : 0≤x) (lo : 0≤y) (hi : y≤120) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤204
  · in_tile 0 0 0 204 lo hi hx h0
  by_cases h1 : x≤204
  · in_tile 12 204 120 (-120) lo hi h0 h1
  by_cases h2 : x+y≤432
  · in_tile 11 204 0 228 lo hi h1 h2
  by_cases h3 : x≤432
  · in_tile 15 432 336 (-336) lo hi h2 h3
  in_tile 14 432 0 336 lo hi h3 endX

private theorem strip1 (x y : ℝ) (hx : 0≤x) (lo : 120≤y) (hi : y≤204) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤204
  · in_tile 0 0 0 204 lo hi hx h0
  by_cases h1 : x≤84
  · in_tile 6 84 204 (-84) lo hi h0 h1
  by_cases h2 : x+y≤324
  · in_tile 5 84 120 120 lo hi h1 h2
  by_cases h3 : x≤204
  · in_tile 13 204 228 (-108) lo hi h2 h3
  by_cases h4 : x+y≤432
  · in_tile 11 204 0 228 lo hi h3 h4
  by_cases h5 : x≤432
  · in_tile 15 432 336 (-336) lo hi h4 h5
  in_tile 14 432 0 336 lo hi h5 endX

private theorem strip2 (x y : ℝ) (hx : 0≤x) (lo : 204≤y) (hi : y≤228) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤288
  · in_tile 1 0 204 84 lo hi hx h0
  by_cases h1 : x≤84
  · in_tile 7 84 240 (-36) lo hi h0 h1
  by_cases h2 : x+y≤324
  · in_tile 5 84 120 120 lo hi h1 h2
  by_cases h3 : x≤204
  · in_tile 13 204 228 (-108) lo hi h2 h3
  by_cases h4 : x+y≤432
  · in_tile 11 204 0 228 lo hi h3 h4
  by_cases h5 : x≤432
  · in_tile 15 432 336 (-336) lo hi h4 h5
  in_tile 14 432 0 336 lo hi h5 endX

private theorem strip3 (x y : ℝ) (hx : 0≤x) (lo : 228≤y) (hi : y≤240) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤288
  · in_tile 1 0 204 84 lo hi hx h0
  by_cases h1 : x≤84
  · in_tile 7 84 240 (-36) lo hi h0 h1
  by_cases h2 : x+y≤324
  · in_tile 5 84 120 120 lo hi h1 h2
  by_cases h3 : x≤96
  · in_tile 9 96 240 (-12) lo hi h2 h3
  by_cases h4 : x+y≤432
  · in_tile 8 96 228 108 lo hi h3 h4
  by_cases h5 : x≤432
  · in_tile 15 432 336 (-336) lo hi h4 h5
  in_tile 14 432 0 336 lo hi h5 endX

private theorem strip4 (x y : ℝ) (hx : 0≤x) (lo : 240≤y) (hi : y≤247) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤288
  · in_tile 1 0 204 84 lo hi hx h0
  by_cases h1 : x≤48
  · in_tile 4 48 288 (-48) lo hi h0 h1
  by_cases h2 : x+y≤308
  · in_tile 19 48 240 20 lo hi h1 h2
  by_cases h3 : x≤68
  · in_tile 31 68 260 (-20) lo hi h2 h3
  by_cases h4 : x+y≤317
  · in_tile 18 68 240 9 lo hi h3 h4
  by_cases h5 : x≤77
  · in_tile 25 77 249 (-9) lo hi h4 h5
  by_cases h6 : x+y≤324
  · in_tile 17 77 240 7 lo hi h5 h6
  by_cases h7 : x≤84
  · in_tile 22 84 247 (-7) lo hi h6 h7
  by_cases h8 : x+y≤336
  · in_tile 16 84 240 12 lo hi h7 h8
  by_cases h9 : x≤96
  · in_tile 10 96 336 (-96) lo hi h8 h9
  by_cases h10 : x+y≤432
  · in_tile 8 96 228 108 lo hi h9 h10
  by_cases h11 : x≤432
  · in_tile 15 432 336 (-336) lo hi h10 h11
  in_tile 14 432 0 336 lo hi h11 endX

private theorem strip5 (x y : ℝ) (hx : 0≤x) (lo : 247≤y) (hi : y≤249) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤288
  · in_tile 1 0 204 84 lo hi hx h0
  by_cases h1 : x≤48
  · in_tile 4 48 288 (-48) lo hi h0 h1
  by_cases h2 : x+y≤308
  · in_tile 19 48 240 20 lo hi h1 h2
  by_cases h3 : x≤68
  · in_tile 31 68 260 (-20) lo hi h2 h3
  by_cases h4 : x+y≤317
  · in_tile 18 68 240 9 lo hi h3 h4
  by_cases h5 : x≤77
  · in_tile 25 77 249 (-9) lo hi h4 h5
  by_cases h6 : x+y≤326
  · in_tile 21 77 247 2 lo hi h5 h6
  by_cases h7 : x≤79
  · in_tile 24 79 249 (-2) lo hi h6 h7
  by_cases h8 : x+y≤331
  · in_tile 20 79 247 5 lo hi h7 h8
  by_cases h9 : x≤84
  · in_tile 27 84 252 (-5) lo hi h8 h9
  by_cases h10 : x+y≤336
  · in_tile 16 84 240 12 lo hi h9 h10
  by_cases h11 : x≤96
  · in_tile 10 96 336 (-96) lo hi h10 h11
  by_cases h12 : x+y≤432
  · in_tile 8 96 228 108 lo hi h11 h12
  by_cases h13 : x≤432
  · in_tile 15 432 336 (-336) lo hi h12 h13
  in_tile 14 432 0 336 lo hi h13 endX

private theorem strip6 (x y : ℝ) (hx : 0≤x) (lo : 249≤y) (hi : y≤252) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤288
  · in_tile 1 0 204 84 lo hi hx h0
  by_cases h1 : x≤48
  · in_tile 4 48 288 (-48) lo hi h0 h1
  by_cases h2 : x+y≤308
  · in_tile 19 48 240 20 lo hi h1 h2
  by_cases h3 : x≤68
  · in_tile 31 68 260 (-20) lo hi h2 h3
  by_cases h4 : x+y≤328
  · in_tile 23 68 249 11 lo hi h3 h4
  by_cases h5 : x≤79
  · in_tile 28 79 252 (-3) lo hi h4 h5
  by_cases h6 : x+y≤331
  · in_tile 20 79 247 5 lo hi h5 h6
  by_cases h7 : x≤84
  · in_tile 27 84 252 (-5) lo hi h6 h7
  by_cases h8 : x+y≤336
  · in_tile 16 84 240 12 lo hi h7 h8
  by_cases h9 : x≤96
  · in_tile 10 96 336 (-96) lo hi h8 h9
  by_cases h10 : x+y≤432
  · in_tile 8 96 228 108 lo hi h9 h10
  by_cases h11 : x≤432
  · in_tile 15 432 336 (-336) lo hi h10 h11
  in_tile 14 432 0 336 lo hi h11 endX

private theorem strip7 (x y : ℝ) (hx : 0≤x) (lo : 252≤y) (hi : y≤260) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤288
  · in_tile 1 0 204 84 lo hi hx h0
  by_cases h1 : x≤48
  · in_tile 4 48 288 (-48) lo hi h0 h1
  by_cases h2 : x+y≤308
  · in_tile 19 48 240 20 lo hi h1 h2
  by_cases h3 : x≤68
  · in_tile 31 68 260 (-20) lo hi h2 h3
  by_cases h4 : x+y≤328
  · in_tile 23 68 249 11 lo hi h3 h4
  by_cases h5 : x≤76
  · in_tile 30 76 260 (-8) lo hi h4 h5
  by_cases h6 : x+y≤336
  · in_tile 26 76 252 8 lo hi h5 h6
  by_cases h7 : x≤96
  · in_tile 10 96 336 (-96) lo hi h6 h7
  by_cases h8 : x+y≤432
  · in_tile 8 96 228 108 lo hi h7 h8
  by_cases h9 : x≤432
  · in_tile 15 432 336 (-336) lo hi h8 h9
  in_tile 14 432 0 336 lo hi h9 endX

private theorem strip8 (x y : ℝ) (hx : 0≤x) (lo : 260≤y) (hi : y≤288) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤288
  · in_tile 1 0 204 84 lo hi hx h0
  by_cases h1 : x≤48
  · in_tile 4 48 288 (-48) lo hi h0 h1
  by_cases h2 : x+y≤336
  · in_tile 29 48 260 28 lo hi h1 h2
  by_cases h3 : x≤96
  · in_tile 10 96 336 (-96) lo hi h2 h3
  by_cases h4 : x+y≤432
  · in_tile 8 96 228 108 lo hi h3 h4
  by_cases h5 : x≤432
  · in_tile 15 432 336 (-336) lo hi h4 h5
  in_tile 14 432 0 336 lo hi h5 endX

private theorem strip9 (x y : ℝ) (hx : 0≤x) (lo : 288≤y) (hi : y≤336) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤336
  · in_tile 2 0 288 48 lo hi hx h0
  by_cases h1 : x≤96
  · in_tile 10 96 336 (-96) lo hi h0 h1
  by_cases h2 : x+y≤432
  · in_tile 8 96 228 108 lo hi h1 h2
  by_cases h3 : x≤432
  · in_tile 15 432 336 (-336) lo hi h2 h3
  in_tile 14 432 0 336 lo hi h3 endX

private theorem strip10 (x y : ℝ) (hx : 0≤x) (lo : 336≤y) (_hi : y≤768) (endX : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  in_tile 3 0 336 432 lo _hi hx endX

theorem cover (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hs : x+y≤768) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : y≤120
  · apply strip0 x y hx (by linarith) h0 hs
  by_cases h1 : y≤204
  · apply strip1 x y hx (by linarith) h1 hs
  by_cases h2 : y≤228
  · apply strip2 x y hx (by linarith) h2 hs
  by_cases h3 : y≤240
  · apply strip3 x y hx (by linarith) h3 hs
  by_cases h4 : y≤247
  · apply strip4 x y hx (by linarith) h4 hs
  by_cases h5 : y≤249
  · apply strip5 x y hx (by linarith) h5 hs
  by_cases h6 : y≤252
  · apply strip6 x y hx (by linarith) h6 hs
  by_cases h7 : y≤260
  · apply strip7 x y hx (by linarith) h7 hs
  by_cases h8 : y≤288
  · apply strip8 x y hx (by linarith) h8 hs
  by_cases h9 : y≤336
  · apply strip9 x y hx (by linarith) h9 hs
  exact strip10 x y hx (by linarith) (by linarith) hs

theorem shell_table : ShellTable 768 tiles 26 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover⟩

end TriLower.Shell31
