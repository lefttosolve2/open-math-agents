import PairedQuarterGrid
import TouchingPairRays

/-! The nine unequal squares in Zbigniew Moroń’s 32 by 33 rectangle give nine
pairs of tiles in a perfect equilateral dissection of side 65. In lattice
coordinates, a square with lower corner (X,Z) and side s gives the upright tile
(X,32+Z-X,s) and its full-side partner (X+s,32+Z-X,-s). The other tiles
have sides 32 and 33. See [Moroń (1925), Fig. 2](https://sbc.org.pl/Content/24643/PDF/24643.pdf#page=49).
-/

open Fig8 TriLower.LatticeTable

namespace TriLower.TwoUnmatched.Moron

local macro "use_tile " i:num a:term:arg b:term:arg d:term:arg : tactic =>
  `(tactic| exact ⟨$i, by
    change inside ⟨$a,$b,$d⟩ _ _
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith⟩)

def table : Fin 20 → Tile :=
  ![⟨0, 0, 32⟩,
    ⟨32, 0, 33⟩,
    ⟨0, 32, 18⟩,
    ⟨18, 32, -18⟩,
    ⟨18, 14, 14⟩,
    ⟨32, 14, -14⟩,
    ⟨18, 28, 4⟩,
    ⟨22, 28, -4⟩,
    ⟨22, 24, 10⟩,
    ⟨32, 24, -10⟩,
    ⟨0, 50, 15⟩,
    ⟨15, 50, -15⟩,
    ⟨15, 35, 7⟩,
    ⟨22, 35, -7⟩,
    ⟨22, 34, 1⟩,
    ⟨23, 34, -1⟩,
    ⟨23, 33, 9⟩,
    ⟨32, 33, -9⟩,
    ⟨15, 42, 8⟩,
    ⟨23, 42, -8⟩]

private theorem cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 65) :
    ∃ i, inside (table i) x y := by
  by_cases hY0 : y ≤ 14
  · by_cases hX0 : x+y ≤ 32
    · use_tile 0 0 0 32
    by_cases hX1 : x ≤ 32
    · use_tile 5 32 14 (-14)
    use_tile 1 32 0 33
  by_cases hY1 : y ≤ 24
  · by_cases hX0 : x+y ≤ 32
    · use_tile 0 0 0 32
    by_cases hX1 : x ≤ 18
    · use_tile 3 18 32 (-18)
    by_cases hX2 : x+y ≤ 46
    · use_tile 4 18 14 14
    by_cases hX3 : x ≤ 32
    · use_tile 9 32 24 (-10)
    use_tile 1 32 0 33
  by_cases hY2 : y ≤ 28
  · by_cases hX0 : x+y ≤ 32
    · use_tile 0 0 0 32
    by_cases hX1 : x ≤ 18
    · use_tile 3 18 32 (-18)
    by_cases hX2 : x+y ≤ 46
    · use_tile 4 18 14 14
    by_cases hX3 : x ≤ 22
    · use_tile 7 22 28 (-4)
    by_cases hX4 : x+y ≤ 56
    · use_tile 8 22 24 10
    by_cases hX5 : x ≤ 32
    · use_tile 17 32 33 (-9)
    use_tile 1 32 0 33
  by_cases hY3 : y ≤ 32
  · by_cases hX0 : x+y ≤ 32
    · use_tile 0 0 0 32
    by_cases hX1 : x ≤ 18
    · use_tile 3 18 32 (-18)
    by_cases hX2 : x+y ≤ 50
    · use_tile 6 18 28 4
    by_cases hX3 : x ≤ 22
    · use_tile 13 22 35 (-7)
    by_cases hX4 : x+y ≤ 56
    · use_tile 8 22 24 10
    by_cases hX5 : x ≤ 32
    · use_tile 17 32 33 (-9)
    use_tile 1 32 0 33
  by_cases hY4 : y ≤ 33
  · by_cases hX0 : x+y ≤ 50
    · use_tile 2 0 32 18
    by_cases hX1 : x ≤ 22
    · use_tile 13 22 35 (-7)
    by_cases hX2 : x+y ≤ 56
    · use_tile 8 22 24 10
    by_cases hX3 : x ≤ 32
    · use_tile 17 32 33 (-9)
    use_tile 1 32 0 33
  by_cases hY5 : y ≤ 34
  · by_cases hX0 : x+y ≤ 50
    · use_tile 2 0 32 18
    by_cases hX1 : x ≤ 22
    · use_tile 13 22 35 (-7)
    by_cases hX2 : x+y ≤ 56
    · use_tile 8 22 24 10
    by_cases hX3 : x ≤ 23
    · use_tile 15 23 34 (-1)
    use_tile 16 23 33 9
  by_cases hY6 : y ≤ 35
  · by_cases hX0 : x+y ≤ 50
    · use_tile 2 0 32 18
    by_cases hX1 : x ≤ 22
    · use_tile 13 22 35 (-7)
    by_cases hX2 : x+y ≤ 57
    · use_tile 14 22 34 1
    by_cases hX3 : x ≤ 23
    · use_tile 19 23 42 (-8)
    use_tile 16 23 33 9
  by_cases hY7 : y ≤ 42
  · by_cases hX0 : x+y ≤ 50
    · use_tile 2 0 32 18
    by_cases hX1 : x ≤ 15
    · use_tile 11 15 50 (-15)
    by_cases hX2 : x+y ≤ 57
    · use_tile 12 15 35 7
    by_cases hX3 : x ≤ 23
    · use_tile 19 23 42 (-8)
    use_tile 16 23 33 9
  by_cases hY8 : y ≤ 50
  · by_cases hX0 : x+y ≤ 50
    · use_tile 2 0 32 18
    by_cases hX1 : x ≤ 15
    · use_tile 11 15 50 (-15)
    use_tile 18 15 42 8
  use_tile 10 0 50 15

set_option maxRecDepth 10000 in
theorem certified : CertifiedTable 65 table :=
  ⟨by decide, by decide +kernel, by decide, by decide +kernel, cover⟩

private def upIndex (j : Fin 9) : Fin 20 := ⟨2+2*j.val, by omega⟩
private def downIndex (j : Fin 9) : Fin 20 := ⟨3+2*j.val, by omega⟩

def pairing : FullPairing table 0 1 (Fin 9) where
  up := upIndex
  down := downIndex
  axes := fun _ => .xw
  positive := by decide
  paired := by intro j; fin_cases j <;> rfl
  injective := by
    intro i j e
    have h := congrArg Fin.val e
    apply Fin.ext
    change 2+2*i.val = 2+2*j.val at h
    omega
  unmatched := by decide
  exhaustive := by decide +kernel

theorem widths : (Finset.univ.image fun j => (table (pairing.up j)).d) =
    ({1,4,7,8,9,10,14,15,18} : Finset ℤ) := by decide +kernel

theorem sharp_witness : ∃ T : Fin 20 → Tile, CertifiedTable 65 T ∧
    ∃ P : FullPairing T 0 1 (Fin 9), Fintype.card (Fin 9) = 9 ∧
      (T 0).d = 32 ∧ (T 1).d = 33 ∧
      (Finset.univ.image fun j => (T (P.up j)).d) = {1,4,7,8,9,10,14,15,18} :=
  ⟨table, certified, pairing, rfl, rfl, rfl, widths⟩

/-- The matched opposite-width pairs, checked independently from the explicit pairing. -/
private def sidePairs : Finset (Fin 20 × Fin 20) :=
  Finset.univ.filter fun e => 0 < (table e.1).d ∧
    (table e.1).d = -(table e.2).d ∧ ∃ r s : Fin 3, r ≠ s ∧
    TriLower.JunctionRay.corner (table e.1) r = TriLower.JunctionRay.corner (table e.2) s

private theorem sidePairs_eq : FullMatch.touchingPairs table = sidePairs := by
  ext e
  simp [FullMatch.mem_touchingPairs,FullMatch.pairs,sidePairs, and_assoc]

theorem touching_pair_count : (FullMatch.touchingPairs table).card = 9 := by
  rw [sidePairs_eq]
  decide +kernel

theorem unmatched_widths : ∀ i, (table i).d ≠ -32 ∧ (table i).d ≠ -33 := by decide +kernel

end TriLower.TwoUnmatched.Moron
