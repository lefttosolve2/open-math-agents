import MarkedDissection

/-! A perfect 46-tile dissection with two distinct sixfold vertices. -/

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.EvenDoubleSeed
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def table46 : Fin 46 → Tile :=
  ![⟨0, 0, 1248⟩,
    ⟨0, 1248, 672⟩,
    ⟨0, 1920, 2592⟩,
    ⟨480, 768, 480⟩,
    ⟨480, 1248, -480⟩,
    ⟨672, 1248, -192⟩,
    ⟨672, 1344, 576⟩,
    ⟨672, 1920, -672⟩,
    ⟨960, 768, 288⟩,
    ⟨960, 1056, -288⟩,
    ⟨1248, 0, 1344⟩,
    ⟨1248, 768, -768⟩,
    ⟨1248, 1344, -576⟩,
    ⟨2592, 0, 1920⟩,
    ⟨2592, 1920, -1920⟩,
    ⟨672, 1056, 84⟩,
    ⟨756, 1056, 60⟩,
    ⟨816, 1056, 144⟩,
    ⟨756, 1116, 24⟩,
    ⟨780, 1116, 36⟩,
    ⟨816, 1116, -60⟩,
    ⟨672, 1140, 108⟩,
    ⟨756, 1140, -84⟩,
    ⟨780, 1140, -24⟩,
    ⟨780, 1152, -12⟩,
    ⟨816, 1152, -36⟩,
    ⟨768, 1200, 48⟩,
    ⟨816, 1200, -48⟩,
    ⟨672, 1248, 96⟩,
    ⟨768, 1248, -96⟩,
    ⟨768, 1152, 12⟩,
    ⟨780, 1152, 7⟩,
    ⟨787, 1152, 9⟩,
    ⟨796, 1152, 20⟩,
    ⟨773, 1159, 5⟩,
    ⟨778, 1159, 2⟩,
    ⟨780, 1159, -7⟩,
    ⟨776, 1161, 11⟩,
    ⟨778, 1161, -2⟩,
    ⟨787, 1161, -9⟩,
    ⟨768, 1164, 8⟩,
    ⟨773, 1164, -5⟩,
    ⟨776, 1164, -3⟩,
    ⟨768, 1172, 28⟩,
    ⟨776, 1172, -8⟩,
    ⟨796, 1172, -20⟩]

local macro "in_tile " i:num a:term:arg b:term:arg d:term:arg
    lo:term:arg hi:term:arg left:term:arg right:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [$lo,$hi,$left,$right]⟩)

private theorem strip0 (x y : ℝ) (hx : 0≤x) (lo : 0≤y) (hi : y≤768) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤1248
  · in_tile 11 1248 768 (-768) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h1 h2
  by_cases h3 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h2 h3
  in_tile 13 2592 0 1920 lo hi h3 endX

private theorem strip1 (x y : ℝ) (hx : 0≤x) (lo : 768≤y) (hi : y≤1056) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤480
  · in_tile 4 480 1248 (-480) lo hi h0 h1
  by_cases h2 : x+y≤1728
  · in_tile 3 480 768 480 lo hi h1 h2
  by_cases h3 : x≤960
  · in_tile 9 960 1056 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2016
  · in_tile 8 960 768 288 lo hi h3 h4
  by_cases h5 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h4 h5
  by_cases h6 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h5 h6
  by_cases h7 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h6 h7
  in_tile 13 2592 0 1920 lo hi h7 endX

private theorem strip2 (x y : ℝ) (hx : 0≤x) (lo : 1056≤y) (hi : y≤1116) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤480
  · in_tile 4 480 1248 (-480) lo hi h0 h1
  by_cases h2 : x+y≤1728
  · in_tile 3 480 768 480 lo hi h1 h2
  by_cases h3 : x≤672
  · in_tile 5 672 1248 (-192) lo hi h2 h3
  by_cases h4 : x+y≤1812
  · in_tile 15 672 1056 84 lo hi h3 h4
  by_cases h5 : x≤756
  · in_tile 22 756 1140 (-84) lo hi h4 h5
  by_cases h6 : x+y≤1872
  · in_tile 16 756 1056 60 lo hi h5 h6
  by_cases h7 : x≤816
  · in_tile 20 816 1116 (-60) lo hi h6 h7
  by_cases h8 : x+y≤2016
  · in_tile 17 816 1056 144 lo hi h7 h8
  by_cases h9 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h8 h9
  by_cases h10 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h9 h10
  by_cases h11 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h10 h11
  in_tile 13 2592 0 1920 lo hi h11 endX

private theorem strip3 (x y : ℝ) (hx : 0≤x) (lo : 1116≤y) (hi : y≤1140) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤480
  · in_tile 4 480 1248 (-480) lo hi h0 h1
  by_cases h2 : x+y≤1728
  · in_tile 3 480 768 480 lo hi h1 h2
  by_cases h3 : x≤672
  · in_tile 5 672 1248 (-192) lo hi h2 h3
  by_cases h4 : x+y≤1812
  · in_tile 15 672 1056 84 lo hi h3 h4
  by_cases h5 : x≤756
  · in_tile 22 756 1140 (-84) lo hi h4 h5
  by_cases h6 : x+y≤1896
  · in_tile 18 756 1116 24 lo hi h5 h6
  by_cases h7 : x≤780
  · in_tile 23 780 1140 (-24) lo hi h6 h7
  by_cases h8 : x+y≤1932
  · in_tile 19 780 1116 36 lo hi h7 h8
  by_cases h9 : x≤816
  · in_tile 25 816 1152 (-36) lo hi h8 h9
  by_cases h10 : x+y≤2016
  · in_tile 17 816 1056 144 lo hi h9 h10
  by_cases h11 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h10 h11
  by_cases h12 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h11 h12
  by_cases h13 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h12 h13
  in_tile 13 2592 0 1920 lo hi h13 endX

private theorem strip4 (x y : ℝ) (hx : 0≤x) (lo : 1140≤y) (hi : y≤1152) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤480
  · in_tile 4 480 1248 (-480) lo hi h0 h1
  by_cases h2 : x+y≤1728
  · in_tile 3 480 768 480 lo hi h1 h2
  by_cases h3 : x≤672
  · in_tile 5 672 1248 (-192) lo hi h2 h3
  by_cases h4 : x+y≤1920
  · in_tile 21 672 1140 108 lo hi h3 h4
  by_cases h5 : x≤780
  · in_tile 24 780 1152 (-12) lo hi h4 h5
  by_cases h6 : x+y≤1932
  · in_tile 19 780 1116 36 lo hi h5 h6
  by_cases h7 : x≤816
  · in_tile 25 816 1152 (-36) lo hi h6 h7
  by_cases h8 : x+y≤2016
  · in_tile 17 816 1056 144 lo hi h7 h8
  by_cases h9 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h8 h9
  by_cases h10 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h9 h10
  by_cases h11 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h10 h11
  in_tile 13 2592 0 1920 lo hi h11 endX

private theorem strip5 (x y : ℝ) (hx : 0≤x) (lo : 1152≤y) (hi : y≤1159) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤480
  · in_tile 4 480 1248 (-480) lo hi h0 h1
  by_cases h2 : x+y≤1728
  · in_tile 3 480 768 480 lo hi h1 h2
  by_cases h3 : x≤672
  · in_tile 5 672 1248 (-192) lo hi h2 h3
  by_cases h4 : x+y≤1920
  · in_tile 21 672 1140 108 lo hi h3 h4
  by_cases h5 : x≤768
  · in_tile 29 768 1248 (-96) lo hi h4 h5
  by_cases h6 : x+y≤1932
  · in_tile 30 768 1152 12 lo hi h5 h6
  by_cases h7 : x≤780
  · in_tile 36 780 1159 (-7) lo hi h6 h7
  by_cases h8 : x+y≤1939
  · in_tile 31 780 1152 7 lo hi h7 h8
  by_cases h9 : x≤787
  · in_tile 39 787 1161 (-9) lo hi h8 h9
  by_cases h10 : x+y≤1948
  · in_tile 32 787 1152 9 lo hi h9 h10
  by_cases h11 : x≤796
  · in_tile 45 796 1172 (-20) lo hi h10 h11
  by_cases h12 : x+y≤1968
  · in_tile 33 796 1152 20 lo hi h11 h12
  by_cases h13 : x≤816
  · in_tile 27 816 1200 (-48) lo hi h12 h13
  by_cases h14 : x+y≤2016
  · in_tile 17 816 1056 144 lo hi h13 h14
  by_cases h15 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h14 h15
  by_cases h16 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h15 h16
  by_cases h17 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h16 h17
  in_tile 13 2592 0 1920 lo hi h17 endX

private theorem strip6 (x y : ℝ) (hx : 0≤x) (lo : 1159≤y) (hi : y≤1161) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤480
  · in_tile 4 480 1248 (-480) lo hi h0 h1
  by_cases h2 : x+y≤1728
  · in_tile 3 480 768 480 lo hi h1 h2
  by_cases h3 : x≤672
  · in_tile 5 672 1248 (-192) lo hi h2 h3
  by_cases h4 : x+y≤1920
  · in_tile 21 672 1140 108 lo hi h3 h4
  by_cases h5 : x≤768
  · in_tile 29 768 1248 (-96) lo hi h4 h5
  by_cases h6 : x+y≤1932
  · in_tile 30 768 1152 12 lo hi h5 h6
  by_cases h7 : x≤773
  · in_tile 41 773 1164 (-5) lo hi h6 h7
  by_cases h8 : x+y≤1937
  · in_tile 34 773 1159 5 lo hi h7 h8
  by_cases h9 : x≤778
  · in_tile 38 778 1161 (-2) lo hi h8 h9
  by_cases h10 : x+y≤1939
  · in_tile 35 778 1159 2 lo hi h9 h10
  by_cases h11 : x≤787
  · in_tile 39 787 1161 (-9) lo hi h10 h11
  by_cases h12 : x+y≤1948
  · in_tile 32 787 1152 9 lo hi h11 h12
  by_cases h13 : x≤796
  · in_tile 45 796 1172 (-20) lo hi h12 h13
  by_cases h14 : x+y≤1968
  · in_tile 33 796 1152 20 lo hi h13 h14
  by_cases h15 : x≤816
  · in_tile 27 816 1200 (-48) lo hi h14 h15
  by_cases h16 : x+y≤2016
  · in_tile 17 816 1056 144 lo hi h15 h16
  by_cases h17 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h16 h17
  by_cases h18 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h17 h18
  by_cases h19 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h18 h19
  in_tile 13 2592 0 1920 lo hi h19 endX

private theorem strip7 (x y : ℝ) (hx : 0≤x) (lo : 1161≤y) (hi : y≤1164) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤480
  · in_tile 4 480 1248 (-480) lo hi h0 h1
  by_cases h2 : x+y≤1728
  · in_tile 3 480 768 480 lo hi h1 h2
  by_cases h3 : x≤672
  · in_tile 5 672 1248 (-192) lo hi h2 h3
  by_cases h4 : x+y≤1920
  · in_tile 21 672 1140 108 lo hi h3 h4
  by_cases h5 : x≤768
  · in_tile 29 768 1248 (-96) lo hi h4 h5
  by_cases h6 : x+y≤1932
  · in_tile 30 768 1152 12 lo hi h5 h6
  by_cases h7 : x≤773
  · in_tile 41 773 1164 (-5) lo hi h6 h7
  by_cases h8 : x+y≤1937
  · in_tile 34 773 1159 5 lo hi h7 h8
  by_cases h9 : x≤776
  · in_tile 42 776 1164 (-3) lo hi h8 h9
  by_cases h10 : x+y≤1948
  · in_tile 37 776 1161 11 lo hi h9 h10
  by_cases h11 : x≤796
  · in_tile 45 796 1172 (-20) lo hi h10 h11
  by_cases h12 : x+y≤1968
  · in_tile 33 796 1152 20 lo hi h11 h12
  by_cases h13 : x≤816
  · in_tile 27 816 1200 (-48) lo hi h12 h13
  by_cases h14 : x+y≤2016
  · in_tile 17 816 1056 144 lo hi h13 h14
  by_cases h15 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h14 h15
  by_cases h16 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h15 h16
  by_cases h17 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h16 h17
  in_tile 13 2592 0 1920 lo hi h17 endX

private theorem strip8 (x y : ℝ) (hx : 0≤x) (lo : 1164≤y) (hi : y≤1172) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤480
  · in_tile 4 480 1248 (-480) lo hi h0 h1
  by_cases h2 : x+y≤1728
  · in_tile 3 480 768 480 lo hi h1 h2
  by_cases h3 : x≤672
  · in_tile 5 672 1248 (-192) lo hi h2 h3
  by_cases h4 : x+y≤1920
  · in_tile 21 672 1140 108 lo hi h3 h4
  by_cases h5 : x≤768
  · in_tile 29 768 1248 (-96) lo hi h4 h5
  by_cases h6 : x+y≤1940
  · in_tile 40 768 1164 8 lo hi h5 h6
  by_cases h7 : x≤776
  · in_tile 44 776 1172 (-8) lo hi h6 h7
  by_cases h8 : x+y≤1948
  · in_tile 37 776 1161 11 lo hi h7 h8
  by_cases h9 : x≤796
  · in_tile 45 796 1172 (-20) lo hi h8 h9
  by_cases h10 : x+y≤1968
  · in_tile 33 796 1152 20 lo hi h9 h10
  by_cases h11 : x≤816
  · in_tile 27 816 1200 (-48) lo hi h10 h11
  by_cases h12 : x+y≤2016
  · in_tile 17 816 1056 144 lo hi h11 h12
  by_cases h13 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h12 h13
  by_cases h14 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h13 h14
  by_cases h15 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h14 h15
  in_tile 13 2592 0 1920 lo hi h15 endX

private theorem strip9 (x y : ℝ) (hx : 0≤x) (lo : 1172≤y) (hi : y≤1200) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤480
  · in_tile 4 480 1248 (-480) lo hi h0 h1
  by_cases h2 : x+y≤1728
  · in_tile 3 480 768 480 lo hi h1 h2
  by_cases h3 : x≤672
  · in_tile 5 672 1248 (-192) lo hi h2 h3
  by_cases h4 : x+y≤1920
  · in_tile 21 672 1140 108 lo hi h3 h4
  by_cases h5 : x≤768
  · in_tile 29 768 1248 (-96) lo hi h4 h5
  by_cases h6 : x+y≤1968
  · in_tile 43 768 1172 28 lo hi h5 h6
  by_cases h7 : x≤816
  · in_tile 27 816 1200 (-48) lo hi h6 h7
  by_cases h8 : x+y≤2016
  · in_tile 17 816 1056 144 lo hi h7 h8
  by_cases h9 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h8 h9
  by_cases h10 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h9 h10
  by_cases h11 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h10 h11
  in_tile 13 2592 0 1920 lo hi h11 endX

private theorem strip10 (x y : ℝ) (hx : 0≤x) (lo : 1200≤y) (hi : y≤1248) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1248
  · in_tile 0 0 0 1248 lo hi hx h0
  by_cases h1 : x≤480
  · in_tile 4 480 1248 (-480) lo hi h0 h1
  by_cases h2 : x+y≤1728
  · in_tile 3 480 768 480 lo hi h1 h2
  by_cases h3 : x≤672
  · in_tile 5 672 1248 (-192) lo hi h2 h3
  by_cases h4 : x+y≤1920
  · in_tile 21 672 1140 108 lo hi h3 h4
  by_cases h5 : x≤768
  · in_tile 29 768 1248 (-96) lo hi h4 h5
  by_cases h6 : x+y≤2016
  · in_tile 26 768 1200 48 lo hi h5 h6
  by_cases h7 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h6 h7
  by_cases h8 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h7 h8
  by_cases h9 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h8 h9
  in_tile 13 2592 0 1920 lo hi h9 endX

private theorem strip11 (x y : ℝ) (hx : 0≤x) (lo : 1248≤y) (hi : y≤1344) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1920
  · in_tile 1 0 1248 672 lo hi hx h0
  by_cases h1 : x≤672
  · in_tile 7 672 1920 (-672) lo hi h0 h1
  by_cases h2 : x+y≤2016
  · in_tile 28 672 1248 96 lo hi h1 h2
  by_cases h3 : x≤1248
  · in_tile 12 1248 1344 (-576) lo hi h2 h3
  by_cases h4 : x+y≤2592
  · in_tile 10 1248 0 1344 lo hi h3 h4
  by_cases h5 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h4 h5
  in_tile 13 2592 0 1920 lo hi h5 endX

private theorem strip12 (x y : ℝ) (hx : 0≤x) (lo : 1344≤y) (hi : y≤1920) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : x+y≤1920
  · in_tile 1 0 1248 672 lo hi hx h0
  by_cases h1 : x≤672
  · in_tile 7 672 1920 (-672) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 6 672 1344 576 lo hi h1 h2
  by_cases h3 : x≤2592
  · in_tile 14 2592 1920 (-1920) lo hi h2 h3
  in_tile 13 2592 0 1920 lo hi h3 endX

private theorem strip13 (x y : ℝ) (hx : 0≤x) (lo : 1920≤y) (_hi : y≤4512) (endX : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  in_tile 2 0 1920 2592 lo _hi hx endX

theorem cover46 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hs : x+y≤4512) :
    ∃ i, inside (table46 i) x y := by
  by_cases h0 : y≤768
  · apply strip0 x y hx (by linarith) h0 hs
  by_cases h1 : y≤1056
  · apply strip1 x y hx (by linarith) h1 hs
  by_cases h2 : y≤1116
  · apply strip2 x y hx (by linarith) h2 hs
  by_cases h3 : y≤1140
  · apply strip3 x y hx (by linarith) h3 hs
  by_cases h4 : y≤1152
  · apply strip4 x y hx (by linarith) h4 hs
  by_cases h5 : y≤1159
  · apply strip5 x y hx (by linarith) h5 hs
  by_cases h6 : y≤1161
  · apply strip6 x y hx (by linarith) h6 hs
  by_cases h7 : y≤1164
  · apply strip7 x y hx (by linarith) h7 hs
  by_cases h8 : y≤1172
  · apply strip8 x y hx (by linarith) h8 hs
  by_cases h9 : y≤1200
  · apply strip9 x y hx (by linarith) h9 hs
  by_cases h10 : y≤1248
  · apply strip10 x y hx (by linarith) h10 hs
  by_cases h11 : y≤1344
  · apply strip11 x y hx (by linarith) h11 hs
  by_cases h12 : y≤1920
  · apply strip12 x y hx (by linarith) h12 hs
  exact strip13 x y hx (by linarith) (by linarith) hs

theorem certificate46 : CertifiedTable 4512 table46 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover46⟩

def sites : Fin 2 ↪ ℤ × ℤ :=
  ⟨![(672,1248), (780,1152)], by decide +kernel⟩

def witnesses : Fin 2 → Fin 6 ↪ Fin 46 :=
  ![⟨![1,5,7,21,28,29], by decide +kernel⟩,
    ⟨![19,24,25,30,31,36], by decide +kernel⟩]

/-- A marked dissection on the stated side length with two explicitly located sixfold vertices. -/
def marked46 : MarkedTable 46 2 :=
  ⟨4512,by decide,table46,certificate46,by decide +kernel,sites,by decide +kernel,
    fun j => ⟨witnesses j,(by decide +kernel : ∀ j u,atVertex (table46 (witnesses j u)) (sites j).1 (sites j).2) j⟩⟩

theorem two_sixfold_vertices_46 : HasManySixfoldVertices 46 2 := marked46.geometric

end TriLower.EvenDoubleSeed
