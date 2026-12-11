import MarkedDissection

/-! A perfect 45-tile dissection with two distinct sixfold vertices. -/

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.DoubleSeed
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def table45 : Fin 45 → Tile :=
  ![⟨0, 0, 1872⟩,
    ⟨0, 1872, 1008⟩,
    ⟨0, 2880, 3888⟩,
    ⟨720, 1152, 720⟩,
    ⟨720, 1872, -720⟩,
    ⟨1008, 1872, -288⟩,
    ⟨1008, 2016, 864⟩,
    ⟨1008, 2880, -1008⟩,
    ⟨1440, 1152, 432⟩,
    ⟨1440, 1584, -432⟩,
    ⟨1872, 0, 2016⟩,
    ⟨1872, 1152, -1152⟩,
    ⟨1872, 2016, -864⟩,
    ⟨3888, 0, 2880⟩,
    ⟨3888, 2880, -2880⟩,
    ⟨1008, 1920, 96⟩,
    ⟨1008, 1872, 48⟩,
    ⟨1008, 1788, 84⟩,
    ⟨1008, 1584, 204⟩,
    ⟨1056, 1872, -48⟩,
    ⟨1092, 1704, 120⟩,
    ⟨1092, 1824, -36⟩,
    ⟨1092, 1788, -84⟩,
    ⟨1104, 1812, 108⟩,
    ⟨1104, 1920, -96⟩,
    ⟨1104, 1824, -12⟩,
    ⟨1212, 1584, 228⟩,
    ⟨1212, 1812, -108⟩,
    ⟨1212, 1704, -120⟩,
    ⟨1092, 1824, 12⟩,
    ⟨1085, 1836, 7⟩,
    ⟨1076, 1843, 9⟩,
    ⟨1056, 1852, 20⟩,
    ⟨1087, 1829, 5⟩,
    ⟨1085, 1834, 2⟩,
    ⟨1092, 1836, -7⟩,
    ⟨1076, 1832, 11⟩,
    ⟨1087, 1834, -2⟩,
    ⟨1085, 1843, -9⟩,
    ⟨1084, 1824, 8⟩,
    ⟨1092, 1829, -5⟩,
    ⟨1087, 1832, -3⟩,
    ⟨1056, 1824, 28⟩,
    ⟨1084, 1832, -8⟩,
    ⟨1076, 1852, -20⟩]

local macro "in_tile " i:num a:term:arg b:term:arg d:term:arg
    lo:term:arg hi:term:arg left:term:arg right:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [$lo,$hi,$left,$right]⟩)

private theorem strip0 (x y : ℝ) (hx : 0≤x) (lo : 0≤y) (hi : y≤1152) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤1872
  · in_tile 11 1872 1152 (-1152) lo hi h0 h1
  by_cases h2 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h1 h2
  by_cases h3 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h2 h3
  in_tile 13 3888 0 2880 lo hi h3 endX

private theorem strip1 (x y : ℝ) (hx : 0≤x) (lo : 1152≤y) (hi : y≤1584) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1440
  · in_tile 9 1440 1584 (-432) lo hi h2 h3
  by_cases h4 : x+y≤3024
  · in_tile 8 1440 1152 432 lo hi h3 h4
  by_cases h5 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h4 h5
  by_cases h6 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h5 h6
  by_cases h7 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h6 h7
  in_tile 13 3888 0 2880 lo hi h7 endX

private theorem strip2 (x y : ℝ) (hx : 0≤x) (lo : 1584≤y) (hi : y≤1704) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2796
  · in_tile 18 1008 1584 204 lo hi h3 h4
  by_cases h5 : x≤1212
  · in_tile 28 1212 1704 (-120) lo hi h4 h5
  by_cases h6 : x+y≤3024
  · in_tile 26 1212 1584 228 lo hi h5 h6
  by_cases h7 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h6 h7
  by_cases h8 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h7 h8
  by_cases h9 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h8 h9
  in_tile 13 3888 0 2880 lo hi h9 endX

private theorem strip3 (x y : ℝ) (hx : 0≤x) (lo : 1704≤y) (hi : y≤1788) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2796
  · in_tile 18 1008 1584 204 lo hi h3 h4
  by_cases h5 : x≤1092
  · in_tile 22 1092 1788 (-84) lo hi h4 h5
  by_cases h6 : x+y≤2916
  · in_tile 20 1092 1704 120 lo hi h5 h6
  by_cases h7 : x≤1212
  · in_tile 27 1212 1812 (-108) lo hi h6 h7
  by_cases h8 : x+y≤3024
  · in_tile 26 1212 1584 228 lo hi h7 h8
  by_cases h9 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h8 h9
  by_cases h10 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h9 h10
  by_cases h11 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h10 h11
  in_tile 13 3888 0 2880 lo hi h11 endX

private theorem strip4 (x y : ℝ) (hx : 0≤x) (lo : 1788≤y) (hi : y≤1812) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2880
  · in_tile 17 1008 1788 84 lo hi h3 h4
  by_cases h5 : x≤1092
  · in_tile 21 1092 1824 (-36) lo hi h4 h5
  by_cases h6 : x+y≤2916
  · in_tile 20 1092 1704 120 lo hi h5 h6
  by_cases h7 : x≤1212
  · in_tile 27 1212 1812 (-108) lo hi h6 h7
  by_cases h8 : x+y≤3024
  · in_tile 26 1212 1584 228 lo hi h7 h8
  by_cases h9 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h8 h9
  by_cases h10 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h9 h10
  by_cases h11 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h10 h11
  in_tile 13 3888 0 2880 lo hi h11 endX

private theorem strip5 (x y : ℝ) (hx : 0≤x) (lo : 1812≤y) (hi : y≤1824) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2880
  · in_tile 17 1008 1788 84 lo hi h3 h4
  by_cases h5 : x≤1092
  · in_tile 21 1092 1824 (-36) lo hi h4 h5
  by_cases h6 : x+y≤2916
  · in_tile 20 1092 1704 120 lo hi h5 h6
  by_cases h7 : x≤1104
  · in_tile 25 1104 1824 (-12) lo hi h6 h7
  by_cases h8 : x+y≤3024
  · in_tile 23 1104 1812 108 lo hi h7 h8
  by_cases h9 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h8 h9
  by_cases h10 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h9 h10
  by_cases h11 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h10 h11
  in_tile 13 3888 0 2880 lo hi h11 endX

private theorem strip6 (x y : ℝ) (hx : 0≤x) (lo : 1824≤y) (hi : y≤1829) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2880
  · in_tile 17 1008 1788 84 lo hi h3 h4
  by_cases h5 : x≤1056
  · in_tile 19 1056 1872 (-48) lo hi h4 h5
  by_cases h6 : x+y≤2908
  · in_tile 42 1056 1824 28 lo hi h5 h6
  by_cases h7 : x≤1084
  · in_tile 43 1084 1832 (-8) lo hi h6 h7
  by_cases h8 : x+y≤2916
  · in_tile 39 1084 1824 8 lo hi h7 h8
  by_cases h9 : x≤1092
  · in_tile 40 1092 1829 (-5) lo hi h8 h9
  by_cases h10 : x+y≤2928
  · in_tile 29 1092 1824 12 lo hi h9 h10
  by_cases h11 : x≤1104
  · in_tile 24 1104 1920 (-96) lo hi h10 h11
  by_cases h12 : x+y≤3024
  · in_tile 23 1104 1812 108 lo hi h11 h12
  by_cases h13 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h12 h13
  by_cases h14 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h13 h14
  by_cases h15 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h14 h15
  in_tile 13 3888 0 2880 lo hi h15 endX

private theorem strip7 (x y : ℝ) (hx : 0≤x) (lo : 1829≤y) (hi : y≤1832) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2880
  · in_tile 17 1008 1788 84 lo hi h3 h4
  by_cases h5 : x≤1056
  · in_tile 19 1056 1872 (-48) lo hi h4 h5
  by_cases h6 : x+y≤2908
  · in_tile 42 1056 1824 28 lo hi h5 h6
  by_cases h7 : x≤1084
  · in_tile 43 1084 1832 (-8) lo hi h6 h7
  by_cases h8 : x+y≤2916
  · in_tile 39 1084 1824 8 lo hi h7 h8
  by_cases h9 : x≤1087
  · in_tile 41 1087 1832 (-3) lo hi h8 h9
  by_cases h10 : x+y≤2921
  · in_tile 33 1087 1829 5 lo hi h9 h10
  by_cases h11 : x≤1092
  · in_tile 35 1092 1836 (-7) lo hi h10 h11
  by_cases h12 : x+y≤2928
  · in_tile 29 1092 1824 12 lo hi h11 h12
  by_cases h13 : x≤1104
  · in_tile 24 1104 1920 (-96) lo hi h12 h13
  by_cases h14 : x+y≤3024
  · in_tile 23 1104 1812 108 lo hi h13 h14
  by_cases h15 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h14 h15
  by_cases h16 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h15 h16
  by_cases h17 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h16 h17
  in_tile 13 3888 0 2880 lo hi h17 endX

private theorem strip8 (x y : ℝ) (hx : 0≤x) (lo : 1832≤y) (hi : y≤1834) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2880
  · in_tile 17 1008 1788 84 lo hi h3 h4
  by_cases h5 : x≤1056
  · in_tile 19 1056 1872 (-48) lo hi h4 h5
  by_cases h6 : x+y≤2908
  · in_tile 42 1056 1824 28 lo hi h5 h6
  by_cases h7 : x≤1076
  · in_tile 44 1076 1852 (-20) lo hi h6 h7
  by_cases h8 : x+y≤2919
  · in_tile 36 1076 1832 11 lo hi h7 h8
  by_cases h9 : x≤1087
  · in_tile 37 1087 1834 (-2) lo hi h8 h9
  by_cases h10 : x+y≤2921
  · in_tile 33 1087 1829 5 lo hi h9 h10
  by_cases h11 : x≤1092
  · in_tile 35 1092 1836 (-7) lo hi h10 h11
  by_cases h12 : x+y≤2928
  · in_tile 29 1092 1824 12 lo hi h11 h12
  by_cases h13 : x≤1104
  · in_tile 24 1104 1920 (-96) lo hi h12 h13
  by_cases h14 : x+y≤3024
  · in_tile 23 1104 1812 108 lo hi h13 h14
  by_cases h15 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h14 h15
  by_cases h16 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h15 h16
  by_cases h17 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h16 h17
  in_tile 13 3888 0 2880 lo hi h17 endX

private theorem strip9 (x y : ℝ) (hx : 0≤x) (lo : 1834≤y) (hi : y≤1836) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2880
  · in_tile 17 1008 1788 84 lo hi h3 h4
  by_cases h5 : x≤1056
  · in_tile 19 1056 1872 (-48) lo hi h4 h5
  by_cases h6 : x+y≤2908
  · in_tile 42 1056 1824 28 lo hi h5 h6
  by_cases h7 : x≤1076
  · in_tile 44 1076 1852 (-20) lo hi h6 h7
  by_cases h8 : x+y≤2919
  · in_tile 36 1076 1832 11 lo hi h7 h8
  by_cases h9 : x≤1085
  · in_tile 38 1085 1843 (-9) lo hi h8 h9
  by_cases h10 : x+y≤2921
  · in_tile 34 1085 1834 2 lo hi h9 h10
  by_cases h11 : x≤1092
  · in_tile 35 1092 1836 (-7) lo hi h10 h11
  by_cases h12 : x+y≤2928
  · in_tile 29 1092 1824 12 lo hi h11 h12
  by_cases h13 : x≤1104
  · in_tile 24 1104 1920 (-96) lo hi h12 h13
  by_cases h14 : x+y≤3024
  · in_tile 23 1104 1812 108 lo hi h13 h14
  by_cases h15 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h14 h15
  by_cases h16 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h15 h16
  by_cases h17 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h16 h17
  in_tile 13 3888 0 2880 lo hi h17 endX

private theorem strip10 (x y : ℝ) (hx : 0≤x) (lo : 1836≤y) (hi : y≤1843) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2880
  · in_tile 17 1008 1788 84 lo hi h3 h4
  by_cases h5 : x≤1056
  · in_tile 19 1056 1872 (-48) lo hi h4 h5
  by_cases h6 : x+y≤2908
  · in_tile 42 1056 1824 28 lo hi h5 h6
  by_cases h7 : x≤1076
  · in_tile 44 1076 1852 (-20) lo hi h6 h7
  by_cases h8 : x+y≤2919
  · in_tile 36 1076 1832 11 lo hi h7 h8
  by_cases h9 : x≤1085
  · in_tile 38 1085 1843 (-9) lo hi h8 h9
  by_cases h10 : x+y≤2928
  · in_tile 30 1085 1836 7 lo hi h9 h10
  by_cases h11 : x≤1104
  · in_tile 24 1104 1920 (-96) lo hi h10 h11
  by_cases h12 : x+y≤3024
  · in_tile 23 1104 1812 108 lo hi h11 h12
  by_cases h13 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h12 h13
  by_cases h14 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h13 h14
  by_cases h15 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h14 h15
  in_tile 13 3888 0 2880 lo hi h15 endX

private theorem strip11 (x y : ℝ) (hx : 0≤x) (lo : 1843≤y) (hi : y≤1852) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2880
  · in_tile 17 1008 1788 84 lo hi h3 h4
  by_cases h5 : x≤1056
  · in_tile 19 1056 1872 (-48) lo hi h4 h5
  by_cases h6 : x+y≤2908
  · in_tile 42 1056 1824 28 lo hi h5 h6
  by_cases h7 : x≤1076
  · in_tile 44 1076 1852 (-20) lo hi h6 h7
  by_cases h8 : x+y≤2928
  · in_tile 31 1076 1843 9 lo hi h7 h8
  by_cases h9 : x≤1104
  · in_tile 24 1104 1920 (-96) lo hi h8 h9
  by_cases h10 : x+y≤3024
  · in_tile 23 1104 1812 108 lo hi h9 h10
  by_cases h11 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h10 h11
  by_cases h12 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h11 h12
  by_cases h13 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h12 h13
  in_tile 13 3888 0 2880 lo hi h13 endX

private theorem strip12 (x y : ℝ) (hx : 0≤x) (lo : 1852≤y) (hi : y≤1872) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤1872
  · in_tile 0 0 0 1872 lo hi hx h0
  by_cases h1 : x≤720
  · in_tile 4 720 1872 (-720) lo hi h0 h1
  by_cases h2 : x+y≤2592
  · in_tile 3 720 1152 720 lo hi h1 h2
  by_cases h3 : x≤1008
  · in_tile 5 1008 1872 (-288) lo hi h2 h3
  by_cases h4 : x+y≤2880
  · in_tile 17 1008 1788 84 lo hi h3 h4
  by_cases h5 : x≤1056
  · in_tile 19 1056 1872 (-48) lo hi h4 h5
  by_cases h6 : x+y≤2928
  · in_tile 32 1056 1852 20 lo hi h5 h6
  by_cases h7 : x≤1104
  · in_tile 24 1104 1920 (-96) lo hi h6 h7
  by_cases h8 : x+y≤3024
  · in_tile 23 1104 1812 108 lo hi h7 h8
  by_cases h9 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h8 h9
  by_cases h10 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h9 h10
  by_cases h11 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h10 h11
  in_tile 13 3888 0 2880 lo hi h11 endX

private theorem strip13 (x y : ℝ) (hx : 0≤x) (lo : 1872≤y) (hi : y≤1920) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤2880
  · in_tile 1 0 1872 1008 lo hi hx h0
  by_cases h1 : x≤1008
  · in_tile 7 1008 2880 (-1008) lo hi h0 h1
  by_cases h2 : x+y≤2928
  · in_tile 16 1008 1872 48 lo hi h1 h2
  by_cases h3 : x≤1104
  · in_tile 24 1104 1920 (-96) lo hi h2 h3
  by_cases h4 : x+y≤3024
  · in_tile 23 1104 1812 108 lo hi h3 h4
  by_cases h5 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h4 h5
  by_cases h6 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h5 h6
  by_cases h7 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h6 h7
  in_tile 13 3888 0 2880 lo hi h7 endX

private theorem strip14 (x y : ℝ) (hx : 0≤x) (lo : 1920≤y) (hi : y≤2016) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤2880
  · in_tile 1 0 1872 1008 lo hi hx h0
  by_cases h1 : x≤1008
  · in_tile 7 1008 2880 (-1008) lo hi h0 h1
  by_cases h2 : x+y≤3024
  · in_tile 15 1008 1920 96 lo hi h1 h2
  by_cases h3 : x≤1872
  · in_tile 12 1872 2016 (-864) lo hi h2 h3
  by_cases h4 : x+y≤3888
  · in_tile 10 1872 0 2016 lo hi h3 h4
  by_cases h5 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h4 h5
  in_tile 13 3888 0 2880 lo hi h5 endX

private theorem strip15 (x y : ℝ) (hx : 0≤x) (lo : 2016≤y) (hi : y≤2880) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : x+y≤2880
  · in_tile 1 0 1872 1008 lo hi hx h0
  by_cases h1 : x≤1008
  · in_tile 7 1008 2880 (-1008) lo hi h0 h1
  by_cases h2 : x+y≤3888
  · in_tile 6 1008 2016 864 lo hi h1 h2
  by_cases h3 : x≤3888
  · in_tile 14 3888 2880 (-2880) lo hi h2 h3
  in_tile 13 3888 0 2880 lo hi h3 endX

private theorem strip16 (x y : ℝ) (hx : 0≤x) (lo : 2880≤y) (_hi : y≤6768) (endX : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  in_tile 2 0 2880 3888 lo _hi hx endX

theorem cover45 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hs : x+y≤6768) :
    ∃ i, inside (table45 i) x y := by
  by_cases h0 : y≤1152
  · apply strip0 x y hx (by linarith) h0 hs
  by_cases h1 : y≤1584
  · apply strip1 x y hx (by linarith) h1 hs
  by_cases h2 : y≤1704
  · apply strip2 x y hx (by linarith) h2 hs
  by_cases h3 : y≤1788
  · apply strip3 x y hx (by linarith) h3 hs
  by_cases h4 : y≤1812
  · apply strip4 x y hx (by linarith) h4 hs
  by_cases h5 : y≤1824
  · apply strip5 x y hx (by linarith) h5 hs
  by_cases h6 : y≤1829
  · apply strip6 x y hx (by linarith) h6 hs
  by_cases h7 : y≤1832
  · apply strip7 x y hx (by linarith) h7 hs
  by_cases h8 : y≤1834
  · apply strip8 x y hx (by linarith) h8 hs
  by_cases h9 : y≤1836
  · apply strip9 x y hx (by linarith) h9 hs
  by_cases h10 : y≤1843
  · apply strip10 x y hx (by linarith) h10 hs
  by_cases h11 : y≤1852
  · apply strip11 x y hx (by linarith) h11 hs
  by_cases h12 : y≤1872
  · apply strip12 x y hx (by linarith) h12 hs
  by_cases h13 : y≤1920
  · apply strip13 x y hx (by linarith) h13 hs
  by_cases h14 : y≤2016
  · apply strip14 x y hx (by linarith) h14 hs
  by_cases h15 : y≤2880
  · apply strip15 x y hx (by linarith) h15 hs
  exact strip16 x y hx (by linarith) (by linarith) hs

theorem certificate45 : CertifiedTable 6768 table45 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover45⟩

def sites : Fin 2 ↪ ℤ × ℤ :=
  ⟨![(1008,1872), (1092,1824)], by decide +kernel⟩

def witnesses : Fin 2 → Fin 6 ↪ Fin 45 :=
  ![⟨![1,5,7,16,17,19], by decide +kernel⟩,
    ⟨![20,21,25,29,39,40], by decide +kernel⟩]

/-- A marked dissection on the stated side length with two explicitly located sixfold vertices. -/
def marked45 : MarkedTable 45 2 :=
  ⟨6768,by decide,table45,certificate45,by decide +kernel,sites,by decide +kernel,
    fun j => ⟨witnesses j,(by decide +kernel : ∀ j u,atVertex (table45 (witnesses j u)) (sites j).1 (sites j).2) j⟩⟩

theorem two_sixfold_vertices_45 : HasManySixfoldVertices 45 2 := marked45.geometric

/-- The positive side-two tile between the two marks can be replaced without removing either one. -/
theorem slot45 : ∃ slot, (table45 slot).d=2 ∧ (∀ i,2≤(table45 i).d.natAbs) ∧
    ∀ j, (marked45.points j).1 < (table45 slot).a ∨
      (table45 slot).a+2 < (marked45.points j).1 := by
  exact ⟨34,by decide,by decide +kernel,by decide +kernel⟩

end TriLower.DoubleSeed
