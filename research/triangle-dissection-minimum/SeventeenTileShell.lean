import ShellPatchCertificate

/-! An 18-tile outer arrangement. Removing row six leaves seventeen tiles of distinct signed widths. -/

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.Shell17
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def tiles : Fin 18 → Tile :=
  ![⟨0, 0, 27⟩,
    ⟨0, 27, 7⟩,
    ⟨0, 34, 47⟩,
    ⟨5, 29, 5⟩,
    ⟨5, 34, -5⟩,
    ⟨7, 20, 6⟩,
    ⟨7, 26, 3⟩,
    ⟨7, 27, -7⟩,
    ⟨7, 29, -2⟩,
    ⟨10, 26, 3⟩,
    ⟨10, 29, -3⟩,
    ⟨13, 20, 14⟩,
    ⟨13, 26, -6⟩,
    ⟨13, 34, -8⟩,
    ⟨27, 0, 20⟩,
    ⟨27, 20, -20⟩,
    ⟨47, 0, 34⟩,
    ⟨47, 34, -34⟩]

private theorem strip0 (x y : ℝ) (hx : 0≤x) (lo : 0≤y) (hi : y≤20) (endX : x+y≤81) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤27
  · refine ⟨0,?_⟩
    change inside ⟨0,0,27⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,hx,h0]
  by_cases h1 : x≤27
  · refine ⟨15,?_⟩
    change inside ⟨27,20,-20⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h0,h1]
  by_cases h2 : x+y≤47
  · refine ⟨14,?_⟩
    change inside ⟨27,0,20⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h1,h2]
  by_cases h3 : x≤47
  · refine ⟨17,?_⟩
    change inside ⟨47,34,-34⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h2,h3]
  refine ⟨16,?_⟩
  change inside ⟨47,0,34⟩ x y
  norm_num [inside]
  all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h3,endX]

private theorem strip1 (x y : ℝ) (hx : 0≤x) (lo : 20≤y) (hi : y≤26) (endX : x+y≤81) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤27
  · refine ⟨0,?_⟩
    change inside ⟨0,0,27⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,hx,h0]
  by_cases h1 : x≤7
  · refine ⟨7,?_⟩
    change inside ⟨7,27,-7⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h0,h1]
  by_cases h2 : x+y≤33
  · refine ⟨5,?_⟩
    change inside ⟨7,20,6⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h1,h2]
  by_cases h3 : x≤13
  · refine ⟨12,?_⟩
    change inside ⟨13,26,-6⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h2,h3]
  by_cases h4 : x+y≤47
  · refine ⟨11,?_⟩
    change inside ⟨13,20,14⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h3,h4]
  by_cases h5 : x≤47
  · refine ⟨17,?_⟩
    change inside ⟨47,34,-34⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h4,h5]
  refine ⟨16,?_⟩
  change inside ⟨47,0,34⟩ x y
  norm_num [inside]
  all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h5,endX]

private theorem strip2 (x y : ℝ) (hx : 0≤x) (lo : 26≤y) (hi : y≤27) (endX : x+y≤81) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤27
  · refine ⟨0,?_⟩
    change inside ⟨0,0,27⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,hx,h0]
  by_cases h1 : x≤7
  · refine ⟨7,?_⟩
    change inside ⟨7,27,-7⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h0,h1]
  by_cases h2 : x+y≤36
  · refine ⟨6,?_⟩
    change inside ⟨7,26,3⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h1,h2]
  by_cases h3 : x≤10
  · refine ⟨10,?_⟩
    change inside ⟨10,29,-3⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h2,h3]
  by_cases h4 : x+y≤39
  · refine ⟨9,?_⟩
    change inside ⟨10,26,3⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h3,h4]
  by_cases h5 : x≤13
  · refine ⟨13,?_⟩
    change inside ⟨13,34,-8⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h4,h5]
  by_cases h6 : x+y≤47
  · refine ⟨11,?_⟩
    change inside ⟨13,20,14⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h5,h6]
  by_cases h7 : x≤47
  · refine ⟨17,?_⟩
    change inside ⟨47,34,-34⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h6,h7]
  refine ⟨16,?_⟩
  change inside ⟨47,0,34⟩ x y
  norm_num [inside]
  all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h7,endX]

private theorem strip3 (x y : ℝ) (hx : 0≤x) (lo : 27≤y) (hi : y≤29) (endX : x+y≤81) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤34
  · refine ⟨1,?_⟩
    change inside ⟨0,27,7⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,hx,h0]
  by_cases h1 : x≤7
  · refine ⟨8,?_⟩
    change inside ⟨7,29,-2⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h0,h1]
  by_cases h2 : x+y≤36
  · refine ⟨6,?_⟩
    change inside ⟨7,26,3⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h1,h2]
  by_cases h3 : x≤10
  · refine ⟨10,?_⟩
    change inside ⟨10,29,-3⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h2,h3]
  by_cases h4 : x+y≤39
  · refine ⟨9,?_⟩
    change inside ⟨10,26,3⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h3,h4]
  by_cases h5 : x≤13
  · refine ⟨13,?_⟩
    change inside ⟨13,34,-8⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h4,h5]
  by_cases h6 : x+y≤47
  · refine ⟨11,?_⟩
    change inside ⟨13,20,14⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h5,h6]
  by_cases h7 : x≤47
  · refine ⟨17,?_⟩
    change inside ⟨47,34,-34⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h6,h7]
  refine ⟨16,?_⟩
  change inside ⟨47,0,34⟩ x y
  norm_num [inside]
  all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h7,endX]

private theorem strip4 (x y : ℝ) (hx : 0≤x) (lo : 29≤y) (hi : y≤34) (endX : x+y≤81) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : x+y≤34
  · refine ⟨1,?_⟩
    change inside ⟨0,27,7⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,hx,h0]
  by_cases h1 : x≤5
  · refine ⟨4,?_⟩
    change inside ⟨5,34,-5⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h0,h1]
  by_cases h2 : x+y≤39
  · refine ⟨3,?_⟩
    change inside ⟨5,29,5⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h1,h2]
  by_cases h3 : x≤13
  · refine ⟨13,?_⟩
    change inside ⟨13,34,-8⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h2,h3]
  by_cases h4 : x+y≤47
  · refine ⟨11,?_⟩
    change inside ⟨13,20,14⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h3,h4]
  by_cases h5 : x≤47
  · refine ⟨17,?_⟩
    change inside ⟨47,34,-34⟩ x y
    norm_num [inside]
    all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h4,h5]
  refine ⟨16,?_⟩
  change inside ⟨47,0,34⟩ x y
  norm_num [inside]
  all_goals (repeat' apply And.intro) <;> linarith only [lo,hi,h5,endX]

private theorem strip5 (x y : ℝ) (hx : 0≤x) (lo : 34≤y) (_hi : y≤81) (endX : x+y≤81) :
    ∃ i, inside (tiles i) x y := by
  refine ⟨2,?_⟩
  change inside ⟨0,34,47⟩ x y
  norm_num [inside]
  all_goals (repeat' apply And.intro) <;> linarith only [lo,_hi,hx,endX]

theorem cover (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hs : x+y≤81) :
    ∃ i, inside (tiles i) x y := by
  by_cases h0 : y≤20
  · apply strip0 x y hx (by linarith) h0 hs
  by_cases h1 : y≤26
  · apply strip1 x y hx (by linarith) h1 hs
  by_cases h2 : y≤27
  · apply strip2 x y hx (by linarith) h2 hs
  by_cases h3 : y≤29
  · apply strip3 x y hx (by linarith) h3 hs
  by_cases h4 : y≤34
  · apply strip4 x y hx (by linarith) h4 hs
  exact strip5 x y hx (by linarith) (by linarith) hs

theorem shell_table : ShellTable 81 tiles 6 :=
  ⟨by decide,by decide +kernel,by decide,by decide +kernel,cover⟩

end TriLower.Shell17
