import PairedQuarterGrid
import TouchingPairRays

/-! Moroń’s 32-by-33 rectangle and its transpose are scaled by 32 and 33.
Their common height is 1056 and their widths are 1024 and 1089. In triangular
coordinates they fill both residual chambers of the side-3169 board below.
The unpaired upright triangles have side lengths 2113 and 1056.
[Moroń (1925), Figure 2](https://sbc.org.pl/Content/24643/PDF/24643.pdf#page=49).
-/

open Fig8 TriLower.LatticeTable
namespace TriLower.TwoUnmatched.DoubleMoron

private structure Square where
  u : ℤ
  v : ℤ
  s : ℤ

private def squares : Fin 9 → Square :=
  ![⟨0,0,18⟩, ⟨18,0,14⟩, ⟨18,14,4⟩, ⟨22,14,10⟩, ⟨0,18,15⟩, ⟨15,18,7⟩, ⟨22,24,1⟩, ⟨23,24,9⟩, ⟨15,25,8⟩]

private def contains (q : Square) (u v : ℝ) : Prop :=
  (q.u : ℝ) ≤ u ∧ u ≤ q.u+q.s ∧ (q.v : ℝ) ≤ v ∧ v ≤ q.v+q.s

private def leftUp (q : Square) : Tile := ⟨32*q.u,2113+32*(q.v-q.u),32*q.s⟩
private def rightUp (q : Square) : Tile := ⟨2113+33*(q.u-q.v),33*q.v,33*q.s⟩

local macro "use_square " i:num a:num b:num d:num : tactic =>
  `(tactic| exact ⟨$i, by
    change contains ⟨$a,$b,$d⟩ _ _
    norm_num [contains] <;> (repeat' apply And.intro) <;> linarith⟩)

private theorem rectangle (u v : ℝ) (hu : 0≤u) (hu' : u≤32) (hv : 0≤v) (hv' : v≤33) :
    ∃ j, contains (squares j) u v := by
  by_cases hV0 : v ≤ 14
  · by_cases hU0 : u ≤ 18
    · use_square 0 0 0 18
    use_square 1 18 0 14
  by_cases hV1 : v ≤ 18
  · by_cases hU0 : u ≤ 18
    · use_square 0 0 0 18
    by_cases hU1 : u ≤ 22
    · use_square 2 18 14 4
    use_square 3 22 14 10
  by_cases hV2 : v ≤ 24
  · by_cases hU0 : u ≤ 15
    · use_square 4 0 18 15
    by_cases hU1 : u ≤ 22
    · use_square 5 15 18 7
    use_square 3 22 14 10
  by_cases hV3 : v ≤ 25
  · by_cases hU0 : u ≤ 15
    · use_square 4 0 18 15
    by_cases hU1 : u ≤ 22
    · use_square 5 15 18 7
    by_cases hU2 : u ≤ 23
    · use_square 6 22 24 1
    use_square 7 23 24 9
  by_cases hU0 : u ≤ 15
  · use_square 4 0 18 15
  by_cases hU1 : u ≤ 23
  · use_square 8 15 25 8
  use_square 7 23 24 9

def table : Fin 38 → Tile :=
  ![⟨0,0,2113⟩,
    ⟨1024,1089,1056⟩,
    ⟨0,2113,576⟩,
    ⟨576,2113,-576⟩,
    ⟨576,1537,448⟩,
    ⟨1024,1537,-448⟩,
    ⟨576,1985,128⟩,
    ⟨704,1985,-128⟩,
    ⟨704,1857,320⟩,
    ⟨1024,1857,-320⟩,
    ⟨0,2689,480⟩,
    ⟨480,2689,-480⟩,
    ⟨480,2209,224⟩,
    ⟨704,2209,-224⟩,
    ⟨704,2177,32⟩,
    ⟨736,2177,-32⟩,
    ⟨736,2145,288⟩,
    ⟨1024,2145,-288⟩,
    ⟨480,2433,256⟩,
    ⟨736,2433,-256⟩,
    ⟨2113,0,594⟩,
    ⟨2113,594,-594⟩,
    ⟨2707,0,462⟩,
    ⟨2707,462,-462⟩,
    ⟨2245,462,132⟩,
    ⟨2245,594,-132⟩,
    ⟨2377,462,330⟩,
    ⟨2377,792,-330⟩,
    ⟨1519,594,495⟩,
    ⟨1519,1089,-495⟩,
    ⟨2014,594,231⟩,
    ⟨2014,825,-231⟩,
    ⟨2047,792,33⟩,
    ⟨2047,825,-33⟩,
    ⟨2080,792,297⟩,
    ⟨2080,1089,-297⟩,
    ⟨1783,825,264⟩,
    ⟨1783,1089,-264⟩]

private def upIndex (j : Fin 18) : Fin 38 := ⟨2+2*j.val, by omega⟩
private def downIndex (j : Fin 18) : Fin 38 := ⟨3+2*j.val, by omega⟩
private def leftIndex (j : Fin 9) : Fin 18 := ⟨j.val, by omega⟩
private def rightIndex (j : Fin 9) : Fin 18 := ⟨9+j.val, by omega⟩

private theorem left_tiles (j : Fin 9) :
    table (upIndex (leftIndex j)) = leftUp (squares j) ∧
    table (downIndex (leftIndex j)) = partner .xw (leftUp (squares j)) := by
  fin_cases j <;> exact ⟨rfl,rfl⟩

private theorem right_tiles (j : Fin 9) :
    table (upIndex (rightIndex j)) = rightUp (squares j) ∧
    table (downIndex (rightIndex j)) = partner .yw (rightUp (squares j)) := by
  fin_cases j <;> exact ⟨rfl,rfl⟩

private theorem left_hit {q : Square} (sq : 0<q.s) {x y : ℝ}
    (h : contains q (x/32) ((x+y-2113)/32)) :
    inside (leftUp q) x y ∨ inside (partner .xw (leftUp q)) x y := by
  obtain ⟨xu,xu',xv,xv'⟩ := h
  have hp : 0≤32*q.s := by omega
  have hn : ¬0≤-(32*q.s) := by omega
  by_cases line : (2113:ℝ)+32*(q.v-q.u) ≤ y
  · left
    unfold inside
    rw [if_pos (show 0≤(leftUp q).d from hp)]
    simp only [leftUp]
    push_cast
    exact ⟨by linarith, line, by linarith⟩
  · right
    unfold inside
    rw [if_neg (show ¬0≤(partner .xw (leftUp q)).d from hn)]
    simp only [partner,leftUp]
    push_cast
    exact ⟨by linarith, le_of_not_ge line, by linarith⟩

private theorem right_hit {q : Square} (sq : 0<q.s) {x y : ℝ}
    (h : contains q ((x+y-2113)/33) (y/33)) :
    inside (rightUp q) x y ∨ inside (partner .yw (rightUp q)) x y := by
  obtain ⟨xu,xu',xv,xv'⟩ := h
  have hp : 0≤33*q.s := by omega
  have hn : ¬0≤-(33*q.s) := by omega
  by_cases line : (2113:ℝ)+33*(q.u-q.v) ≤ x
  · left
    unfold inside
    rw [if_pos (show 0≤(rightUp q).d from hp)]
    simp only [rightUp]
    push_cast
    exact ⟨line, by linarith, by linarith⟩
  · right
    unfold inside
    rw [if_neg (show ¬0≤(partner .yw (rightUp q)).d from hn)]
    simp only [partner,rightUp]
    push_cast
    exact ⟨le_of_not_ge line, by linarith, by linarith⟩

private theorem cover (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (sum : x+y≤3169) :
    ∃ i, inside (table i) x y := by
  by_cases low : x+y≤2113
  · exact ⟨0,by change inside ⟨0,0,2113⟩ x y; simpa [inside] using And.intro hx ⟨hy,low⟩⟩
  have pos : ∀ j, 0<(squares j).s := by decide
  by_cases left : x≤1024
  · obtain ⟨j,h⟩ := rectangle (x/32) ((x+y-2113)/32) (by linarith) (by linarith)
      (by linarith) (by linarith)
    rcases left_hit (pos j) h with g|g
    · exact ⟨_,(left_tiles j).1 ▸ g⟩
    · exact ⟨_,(left_tiles j).2 ▸ g⟩
  by_cases right : y≤1089
  · obtain ⟨j,h⟩ := rectangle ((x+y-2113)/33) (y/33) (by linarith) (by linarith)
      (by linarith) (by linarith)
    rcases right_hit (pos j) h with g|g
    · exact ⟨_,(right_tiles j).1 ▸ g⟩
    · exact ⟨_,(right_tiles j).2 ▸ g⟩
  refine ⟨1,?_⟩
  change inside ⟨1024,1089,1056⟩ x y
  norm_num [inside]
  exact ⟨by linarith,by linarith,sum⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem certified : CertifiedTable 3169 table :=
  ⟨by decide, by decide +kernel, by decide, by decide +kernel, cover⟩

def pairing : FullPairing table 0 1 (Fin 18) where
  up := upIndex
  down := downIndex
  axes := fun j => if j.val<9 then .xw else .yw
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

private def sidePairs : Finset (Fin 38 × Fin 38) :=
  Finset.univ.filter fun e => 0 < (table e.1).d ∧ (table e.1).d = -(table e.2).d ∧
    ∃ r s : Fin 3, r ≠ s ∧
      TriLower.JunctionRay.corner (table e.1) r = TriLower.JunctionRay.corner (table e.2) s

private theorem sidePairs_eq : FullMatch.touchingPairs table = sidePairs := by
  ext e
  simp [FullMatch.mem_touchingPairs,FullMatch.pairs,sidePairs,and_assoc]

theorem touching_pair_count : (FullMatch.touchingPairs table).card = 18 := by
  rw [sidePairs_eq]
  decide +kernel

theorem positive_chambers : Normalized 3169 (table 0) (table 1) ∧
    0<(table 1).a ∧ 0<(table 1).b := by unfold Normalized; decide

/-- Both positive residual chambers attain nine pairs simultaneously. -/
theorem sharp_witness : ∃ T : Fin 38 → Tile, CertifiedTable 3169 T ∧
    Nonempty (FullPairing T 0 1 (Fin 18)) ∧ (FullMatch.touchingPairs T).card=18 ∧
    Normalized 3169 (T 0) (T 1) ∧ 0<(T 1).a ∧ 0<(T 1).b :=
  ⟨table,certified,⟨pairing⟩,touching_pair_count,positive_chambers⟩

/-- An unpaired upright triangle meets the outer side strictly between its endpoints. -/
theorem unpaired_witness : ∃ (D : ℕ) (T : Fin 38 → Tile) (j : Fin 38), CertifiedTable D T ∧
    2*(FullMatch.touchingPairs T).card+2=38 ∧
    0<(T j).a ∧ 0<(T j).b ∧ (∀ z, (T z).d ≠ -(T j).d) ∧ 0<(T j).d := by
  refine ⟨3169,table,1,certified,?_,by decide,by decide,by decide +kernel,by decide⟩
  rw [touching_pair_count]

end TriLower.TwoUnmatched.DoubleMoron
