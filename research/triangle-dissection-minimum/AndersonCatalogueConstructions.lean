import LatticeTileCertificate

/-!
# Three catalogued perfect equilateral dissections

These tables transcribe the first diagram in Stuart Anderson's online catalogues
of the perfect equilateral triangle tilings enumerated by Aleš Drápal and
Carlo Hämäläinen. The entries are integer lattice origins and signed lengths.

* Order 18: [catalogue, p. 1](https://www.squaring.net/tri/petts/o18/o18pett.pdf#page=1),
  [authors’ vector diagram](https://github.com/carlohamalainen/triangle_dissections/blob/66c6871d2f0a7b8380c39c26a597a23f42232beb/dissections-sage/output-dissections-perfect/dissection18_i24817_r2_c1.pdf).
* Order 19: [catalogue, p. 1](https://www.squaring.net/tri/petts/o19/o19pett.pdf#page=1),
  [authors’ vector diagram](https://github.com/carlohamalainen/triangle_dissections/blob/66c6871d2f0a7b8380c39c26a597a23f42232beb/dissections-sage/output-dissections-perfect/dissection19_i143695_r1_c3.pdf).
* Order 20: [catalogue, p. 1](https://www.squaring.net/tri/petts/o20/o20pett.pdf#page=1),
  [authors’ vector diagram](https://github.com/carlohamalainen/triangle_dissections/blob/66c6871d2f0a7b8380c39c26a597a23f42232beb/dissections-sage/output-dissections-perfect/dissection20_i182134_r4_c6.pdf).
-/

open OMA.S_oeis_a290653 Fig8
namespace AndersonCatalogues

local macro "use_tile " i:num a:term:arg b:term:arg d:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith⟩)

/-- Page 1 of the order-18 catalogue, with outer side 45. -/
def catalogue18 : Fin 18 → Tile :=
  ![⟨26, 7, -7⟩,
    ⟨19, 7, 7⟩,
    ⟨14, 17, 2⟩,
    ⟨19, 14, -3⟩,
    ⟨15, 15, -15⟩,
    ⟨26, 19, -12⟩,
    ⟨14, 31, -14⟩,
    ⟨14, 19, 12⟩,
    ⟨16, 14, 3⟩,
    ⟨16, 17, -2⟩,
    ⟨0, 0, 15⟩,
    ⟨19, 11, -4⟩,
    ⟨0, 15, 16⟩,
    ⟨0, 31, 14⟩,
    ⟨15, 0, 11⟩,
    ⟨15, 11, 4⟩,
    ⟨26, 0, 19⟩,
    ⟨16, 15, -1⟩]

private theorem cover18 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 45) :
    ∃ i, inside (catalogue18 i) x y := by
  by_cases hY0 : y ≤ 7
  · by_cases hX0 : x+y ≤ 15
    · use_tile 10 0 0 15
    by_cases hX1 : x ≤ 15
    · use_tile 4 15 15 (-15)
    by_cases hX2 : x+y ≤ 26
    · use_tile 14 15 0 11
    by_cases hX3 : x ≤ 26
    · use_tile 0 26 7 (-7)
    use_tile 16 26 0 19
  by_cases hY1 : y ≤ 11
  · by_cases hX0 : x+y ≤ 15
    · use_tile 10 0 0 15
    by_cases hX1 : x ≤ 15
    · use_tile 4 15 15 (-15)
    by_cases hX2 : x+y ≤ 26
    · use_tile 14 15 0 11
    by_cases hX3 : x ≤ 19
    · use_tile 11 19 11 (-4)
    by_cases hX4 : x+y ≤ 33
    · use_tile 1 19 7 7
    by_cases hX5 : x ≤ 26
    · use_tile 5 26 19 (-12)
    use_tile 16 26 0 19
  by_cases hY2 : y ≤ 14
  · by_cases hX0 : x+y ≤ 15
    · use_tile 10 0 0 15
    by_cases hX1 : x ≤ 15
    · use_tile 4 15 15 (-15)
    by_cases hX2 : x+y ≤ 30
    · use_tile 15 15 11 4
    by_cases hX3 : x ≤ 19
    · use_tile 3 19 14 (-3)
    by_cases hX4 : x+y ≤ 33
    · use_tile 1 19 7 7
    by_cases hX5 : x ≤ 26
    · use_tile 5 26 19 (-12)
    use_tile 16 26 0 19
  by_cases hY3 : y ≤ 15
  · by_cases hX0 : x+y ≤ 15
    · use_tile 10 0 0 15
    by_cases hX1 : x ≤ 15
    · use_tile 4 15 15 (-15)
    by_cases hX2 : x+y ≤ 30
    · use_tile 15 15 11 4
    by_cases hX3 : x ≤ 16
    · use_tile 17 16 15 (-1)
    by_cases hX4 : x+y ≤ 33
    · use_tile 8 16 14 3
    by_cases hX5 : x ≤ 26
    · use_tile 5 26 19 (-12)
    use_tile 16 26 0 19
  by_cases hY4 : y ≤ 17
  · by_cases hX0 : x+y ≤ 31
    · use_tile 12 0 15 16
    by_cases hX1 : x ≤ 16
    · use_tile 9 16 17 (-2)
    by_cases hX2 : x+y ≤ 33
    · use_tile 8 16 14 3
    by_cases hX3 : x ≤ 26
    · use_tile 5 26 19 (-12)
    use_tile 16 26 0 19
  by_cases hY5 : y ≤ 19
  · by_cases hX0 : x+y ≤ 31
    · use_tile 12 0 15 16
    by_cases hX1 : x ≤ 14
    · use_tile 6 14 31 (-14)
    by_cases hX2 : x+y ≤ 33
    · use_tile 2 14 17 2
    by_cases hX3 : x ≤ 26
    · use_tile 5 26 19 (-12)
    use_tile 16 26 0 19
  by_cases hY6 : y ≤ 31
  · by_cases hX0 : x+y ≤ 31
    · use_tile 12 0 15 16
    by_cases hX1 : x ≤ 14
    · use_tile 6 14 31 (-14)
    use_tile 7 14 19 12
  use_tile 13 0 31 14

theorem eighteen : HasPerfectDissection 18 :=
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 45) catalogue18
    (by decide) (by decide +kernel) (by decide) (by decide +kernel) cover18

/-- Page 1 of the order-19 catalogue, with outer side 108. -/
def catalogue19 : Fin 19 → Tile :=
  ![⟨0, 0, 64⟩,
    ⟨74, 17, -6⟩,
    ⟨44, 64, -44⟩,
    ⟨64, 0, 16⟩,
    ⟨80, 0, 11⟩,
    ⟨68, 40, -24⟩,
    ⟨69, 16, -5⟩,
    ⟨44, 40, 24⟩,
    ⟨74, 11, 6⟩,
    ⟨91, 0, 17⟩,
    ⟨80, 11, -11⟩,
    ⟨68, 16, 1⟩,
    ⟨68, 17, 23⟩,
    ⟨91, 17, -17⟩,
    ⟨0, 64, 44⟩,
    ⟨44, 20, 20⟩,
    ⟨69, 11, 5⟩,
    ⟨64, 20, -20⟩,
    ⟨64, 16, 4⟩]

private theorem cover19 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 108) :
    ∃ i, inside (catalogue19 i) x y := by
  by_cases hY0 : y ≤ 11
  · by_cases hX0 : x+y ≤ 64
    · use_tile 0 0 0 64
    by_cases hX1 : x ≤ 64
    · use_tile 17 64 20 (-20)
    by_cases hX2 : x+y ≤ 80
    · use_tile 3 64 0 16
    by_cases hX3 : x ≤ 80
    · use_tile 10 80 11 (-11)
    by_cases hX4 : x+y ≤ 91
    · use_tile 4 80 0 11
    by_cases hX5 : x ≤ 91
    · use_tile 13 91 17 (-17)
    use_tile 9 91 0 17
  by_cases hY1 : y ≤ 16
  · by_cases hX0 : x+y ≤ 64
    · use_tile 0 0 0 64
    by_cases hX1 : x ≤ 64
    · use_tile 17 64 20 (-20)
    by_cases hX2 : x+y ≤ 80
    · use_tile 3 64 0 16
    by_cases hX3 : x ≤ 69
    · use_tile 6 69 16 (-5)
    by_cases hX4 : x+y ≤ 85
    · use_tile 16 69 11 5
    by_cases hX5 : x ≤ 74
    · use_tile 1 74 17 (-6)
    by_cases hX6 : x+y ≤ 91
    · use_tile 8 74 11 6
    by_cases hX7 : x ≤ 91
    · use_tile 13 91 17 (-17)
    use_tile 9 91 0 17
  by_cases hY2 : y ≤ 17
  · by_cases hX0 : x+y ≤ 64
    · use_tile 0 0 0 64
    by_cases hX1 : x ≤ 64
    · use_tile 17 64 20 (-20)
    by_cases hX2 : x+y ≤ 84
    · use_tile 18 64 16 4
    by_cases hX3 : x ≤ 68
    · use_tile 5 68 40 (-24)
    by_cases hX4 : x+y ≤ 85
    · use_tile 11 68 16 1
    by_cases hX5 : x ≤ 74
    · use_tile 1 74 17 (-6)
    by_cases hX6 : x+y ≤ 91
    · use_tile 8 74 11 6
    by_cases hX7 : x ≤ 91
    · use_tile 13 91 17 (-17)
    use_tile 9 91 0 17
  by_cases hY3 : y ≤ 20
  · by_cases hX0 : x+y ≤ 64
    · use_tile 0 0 0 64
    by_cases hX1 : x ≤ 64
    · use_tile 17 64 20 (-20)
    by_cases hX2 : x+y ≤ 84
    · use_tile 18 64 16 4
    by_cases hX3 : x ≤ 68
    · use_tile 5 68 40 (-24)
    use_tile 12 68 17 23
  by_cases hY4 : y ≤ 40
  · by_cases hX0 : x+y ≤ 64
    · use_tile 0 0 0 64
    by_cases hX1 : x ≤ 44
    · use_tile 2 44 64 (-44)
    by_cases hX2 : x+y ≤ 84
    · use_tile 15 44 20 20
    by_cases hX3 : x ≤ 68
    · use_tile 5 68 40 (-24)
    use_tile 12 68 17 23
  by_cases hY5 : y ≤ 64
  · by_cases hX0 : x+y ≤ 64
    · use_tile 0 0 0 64
    by_cases hX1 : x ≤ 44
    · use_tile 2 44 64 (-44)
    use_tile 7 44 40 24
  use_tile 14 0 64 44

theorem nineteen : HasPerfectDissection 19 :=
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 108) catalogue19
    (by decide) (by decide +kernel) (by decide) (by decide +kernel) cover19

/-- Page 1 of the order-20 catalogue, with outer side 151. -/
def catalogue20 : Fin 20 → Tile :=
  ![⟨38, 0, 15⟩,
    ⟨23, 38, -23⟩,
    ⟨38, 15, -15⟩,
    ⟨66, 0, 85⟩,
    ⟨53, 0, 13⟩,
    ⟨0, 85, 66⟩,
    ⟨0, 0, 38⟩,
    ⟨47, 14, -1⟩,
    ⟨47, 38, -24⟩,
    ⟨66, 19, -19⟩,
    ⟨23, 15, 23⟩,
    ⟨66, 85, -66⟩,
    ⟨47, 19, 19⟩,
    ⟨0, 38, 47⟩,
    ⟨46, 7, 7⟩,
    ⟨53, 13, -6⟩,
    ⟨46, 15, -8⟩,
    ⟨53, 7, -7⟩,
    ⟨47, 13, 6⟩,
    ⟨46, 14, 1⟩]

private theorem cover20 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 151) :
    ∃ i, inside (catalogue20 i) x y := by
  by_cases hY0 : y ≤ 7
  · by_cases hX0 : x+y ≤ 38
    · use_tile 6 0 0 38
    by_cases hX1 : x ≤ 38
    · use_tile 2 38 15 (-15)
    by_cases hX2 : x+y ≤ 53
    · use_tile 0 38 0 15
    by_cases hX3 : x ≤ 53
    · use_tile 17 53 7 (-7)
    by_cases hX4 : x+y ≤ 66
    · use_tile 4 53 0 13
    by_cases hX5 : x ≤ 66
    · use_tile 9 66 19 (-19)
    use_tile 3 66 0 85
  by_cases hY1 : y ≤ 13
  · by_cases hX0 : x+y ≤ 38
    · use_tile 6 0 0 38
    by_cases hX1 : x ≤ 38
    · use_tile 2 38 15 (-15)
    by_cases hX2 : x+y ≤ 53
    · use_tile 0 38 0 15
    by_cases hX3 : x ≤ 46
    · use_tile 16 46 15 (-8)
    by_cases hX4 : x+y ≤ 60
    · use_tile 14 46 7 7
    by_cases hX5 : x ≤ 53
    · use_tile 15 53 13 (-6)
    by_cases hX6 : x+y ≤ 66
    · use_tile 4 53 0 13
    by_cases hX7 : x ≤ 66
    · use_tile 9 66 19 (-19)
    use_tile 3 66 0 85
  by_cases hY2 : y ≤ 14
  · by_cases hX0 : x+y ≤ 38
    · use_tile 6 0 0 38
    by_cases hX1 : x ≤ 38
    · use_tile 2 38 15 (-15)
    by_cases hX2 : x+y ≤ 53
    · use_tile 0 38 0 15
    by_cases hX3 : x ≤ 46
    · use_tile 16 46 15 (-8)
    by_cases hX4 : x+y ≤ 60
    · use_tile 14 46 7 7
    by_cases hX5 : x ≤ 47
    · use_tile 7 47 14 (-1)
    by_cases hX6 : x+y ≤ 66
    · use_tile 18 47 13 6
    by_cases hX7 : x ≤ 66
    · use_tile 9 66 19 (-19)
    use_tile 3 66 0 85
  by_cases hY3 : y ≤ 15
  · by_cases hX0 : x+y ≤ 38
    · use_tile 6 0 0 38
    by_cases hX1 : x ≤ 38
    · use_tile 2 38 15 (-15)
    by_cases hX2 : x+y ≤ 53
    · use_tile 0 38 0 15
    by_cases hX3 : x ≤ 46
    · use_tile 16 46 15 (-8)
    by_cases hX4 : x+y ≤ 61
    · use_tile 19 46 14 1
    by_cases hX5 : x ≤ 47
    · use_tile 8 47 38 (-24)
    by_cases hX6 : x+y ≤ 66
    · use_tile 18 47 13 6
    by_cases hX7 : x ≤ 66
    · use_tile 9 66 19 (-19)
    use_tile 3 66 0 85
  by_cases hY4 : y ≤ 19
  · by_cases hX0 : x+y ≤ 38
    · use_tile 6 0 0 38
    by_cases hX1 : x ≤ 23
    · use_tile 1 23 38 (-23)
    by_cases hX2 : x+y ≤ 61
    · use_tile 10 23 15 23
    by_cases hX3 : x ≤ 47
    · use_tile 8 47 38 (-24)
    by_cases hX4 : x+y ≤ 66
    · use_tile 18 47 13 6
    by_cases hX5 : x ≤ 66
    · use_tile 9 66 19 (-19)
    use_tile 3 66 0 85
  by_cases hY5 : y ≤ 38
  · by_cases hX0 : x+y ≤ 38
    · use_tile 6 0 0 38
    by_cases hX1 : x ≤ 23
    · use_tile 1 23 38 (-23)
    by_cases hX2 : x+y ≤ 61
    · use_tile 10 23 15 23
    by_cases hX3 : x ≤ 47
    · use_tile 8 47 38 (-24)
    by_cases hX4 : x+y ≤ 85
    · use_tile 12 47 19 19
    by_cases hX5 : x ≤ 66
    · use_tile 11 66 85 (-66)
    use_tile 3 66 0 85
  by_cases hY6 : y ≤ 85
  · by_cases hX0 : x+y ≤ 85
    · use_tile 13 0 38 47
    by_cases hX1 : x ≤ 66
    · use_tile 11 66 85 (-66)
    use_tile 3 66 0 85
  use_tile 5 0 85 66

theorem twenty : HasPerfectDissection 20 :=
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 151) catalogue20
    (by decide) (by decide +kernel) (by decide) (by decide +kernel) cover20

end AndersonCatalogues
