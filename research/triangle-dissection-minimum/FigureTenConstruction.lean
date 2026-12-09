import LatticeTileCertificate

/-!
# A seventeen-tile perfect equilateral dissection

The first diagram in Figure 10 of Aleš Drápal and Carlo Hämäläinen,
*An enumeration of equilateral triangle dissections* (arXiv:0910.5199),
has outer side 67 in primitive integer lattice coordinates. Each triple
gives the lattice origin of a tile and its signed side length.
-/

open OMA.S_oeis_a290653 Fig8
namespace Fig10

def first_catalogue : Fin 17 → Tile :=
  ![⟨0, 20, 8⟩,
    ⟨20, 0, 19⟩,
    ⟨20, 19, -7⟩,
    ⟨0, 28, 39⟩,
    ⟨20, 12, -12⟩,
    ⟨39, 28, -28⟩,
    ⟨11, 28, -11⟩,
    ⟨39, 0, 28⟩,
    ⟨11, 19, 9⟩,
    ⟨0, 0, 20⟩,
    ⟨11, 17, 2⟩,
    ⟨13, 12, 7⟩,
    ⟨8, 12, 5⟩,
    ⟨8, 17, 3⟩,
    ⟨13, 17, -5⟩,
    ⟨13, 19, -2⟩,
    ⟨8, 20, -8⟩]

private theorem first_cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 67) :
    ∃ i, inside (first_catalogue i) x y := by
  by_cases hY0 : y ≤ 12
  · by_cases hX0 : x+y ≤ 20
    · exact ⟨9, by change inside ⟨0,0,20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 20
    · exact ⟨4, by change inside ⟨20,12,-12⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 39
    · exact ⟨1, by change inside ⟨20,0,19⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 39
    · exact ⟨5, by change inside ⟨39,28,-28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨7, by change inside ⟨39,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY1 : y ≤ 17
  · by_cases hX0 : x+y ≤ 20
    · exact ⟨9, by change inside ⟨0,0,20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 8
    · exact ⟨16, by change inside ⟨8,20,-8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 25
    · exact ⟨12, by change inside ⟨8,12,5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 13
    · exact ⟨14, by change inside ⟨13,17,-5⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX4 : x+y ≤ 32
    · exact ⟨11, by change inside ⟨13,12,7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX5 : x ≤ 20
    · exact ⟨2, by change inside ⟨20,19,-7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX6 : x+y ≤ 39
    · exact ⟨1, by change inside ⟨20,0,19⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX7 : x ≤ 39
    · exact ⟨5, by change inside ⟨39,28,-28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨7, by change inside ⟨39,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY2 : y ≤ 19
  · by_cases hX0 : x+y ≤ 20
    · exact ⟨9, by change inside ⟨0,0,20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 8
    · exact ⟨16, by change inside ⟨8,20,-8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 28
    · exact ⟨13, by change inside ⟨8,17,3⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 11
    · exact ⟨6, by change inside ⟨11,28,-11⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX4 : x+y ≤ 30
    · exact ⟨10, by change inside ⟨11,17,2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX5 : x ≤ 13
    · exact ⟨15, by change inside ⟨13,19,-2⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX6 : x+y ≤ 32
    · exact ⟨11, by change inside ⟨13,12,7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX7 : x ≤ 20
    · exact ⟨2, by change inside ⟨20,19,-7⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX8 : x+y ≤ 39
    · exact ⟨1, by change inside ⟨20,0,19⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX9 : x ≤ 39
    · exact ⟨5, by change inside ⟨39,28,-28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨7, by change inside ⟨39,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY3 : y ≤ 20
  · by_cases hX0 : x+y ≤ 20
    · exact ⟨9, by change inside ⟨0,0,20⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 8
    · exact ⟨16, by change inside ⟨8,20,-8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 28
    · exact ⟨13, by change inside ⟨8,17,3⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 11
    · exact ⟨6, by change inside ⟨11,28,-11⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX4 : x+y ≤ 39
    · exact ⟨8, by change inside ⟨11,19,9⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX5 : x ≤ 39
    · exact ⟨5, by change inside ⟨39,28,-28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨7, by change inside ⟨39,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  by_cases hY4 : y ≤ 28
  · by_cases hX0 : x+y ≤ 28
    · exact ⟨0, by change inside ⟨0,20,8⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX1 : x ≤ 11
    · exact ⟨6, by change inside ⟨11,28,-11⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX2 : x+y ≤ 39
    · exact ⟨8, by change inside ⟨11,19,9⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    by_cases hX3 : x ≤ 39
    · exact ⟨5, by change inside ⟨39,28,-28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
    exact ⟨7, by change inside ⟨39,0,28⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩
  exact ⟨3, by change inside ⟨0,28,39⟩ x y; norm_num [inside]; (repeat' apply And.intro) <;> linarith⟩

theorem seventeen : HasPerfectDissection 17 :=
  TriLower.LatticeTable.hasPerfectDissection (by decide : 0 < 67) first_catalogue
    (by decide) (by decide +kernel) (by decide) (by decide +kernel) first_cover

end Fig10
