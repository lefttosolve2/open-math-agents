import LatticeVertexValence

/-! Fold an m-by-m index square across its diagonal to enumerate the m² unit triangles
of an equilateral triangular grid. -/

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.RegularGrid

abbrev Index (m : ℕ) := Fin m × Fin m

def tile {m : ℕ} (i : Index m) : Tile :=
  if i.1.val+i.2.val < m then ⟨i.1.val,i.2.val,1⟩
  else ⟨(m:ℤ)-i.1.val,(m:ℤ)-i.2.val,-1⟩

def upIndex (m a b : ℕ) (h : a+b < m) : Index m := ⟨⟨a,by omega⟩,⟨b,by omega⟩⟩
def downIndex (m a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a+b ≤ m) : Index m :=
  ⟨⟨m-a,by omega⟩,⟨m-b,by omega⟩⟩

@[simp] theorem tile_up (m a b : ℕ) (h : a+b < m) : tile (upIndex m a b h) = ⟨a,b,1⟩ := by simp [tile,upIndex,h]
@[simp] theorem tile_down (m a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a+b ≤ m) :
    tile (downIndex m a b ha hb h)=⟨a,b,-1⟩ := by
  have neg : ¬(m-a+(m-b) < m) := by omega
  simp [tile,downIndex,neg,Nat.cast_sub (show a ≤ m by omega),Nat.cast_sub (show b ≤ m by omega)]

private theorem separated {m : ℕ} (i j : Index m) (ne : i≠j) : Separated (tile i) (tile j) := by
  have diff : i.1.val≠j.1.val ∨ i.2.val≠j.2.val := by
    by_contra! s
    exact ne (Prod.ext (Fin.ext s.1) (Fin.ext s.2))
  have h1 := i.1.isLt; have h2 := i.2.isLt; have h3 := j.1.isLt; have h4 := j.2.isLt
  unfold tile
  split_ifs <;> simp only [Separated] <;> norm_num <;> omega

private theorem contained {m : ℕ} (i : Index m) {x y : ℝ} (hi : inside (tile i) x y) :
    0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ m := by
  have a : (0:ℝ) ≤ i.1.val := by positivity
  have b : (0:ℝ) ≤ i.2.val := by positivity
  have topA : (i.1.val:ℝ)+1 ≤ m := by exact_mod_cast i.1.isLt
  have topB : (i.2.val:ℝ)+1 ≤ m := by exact_mod_cast i.2.isLt
  by_cases lo : i.1.val+i.2.val < m
  · have upper : (i.1.val:ℝ)+i.2.val+1 ≤ m := by exact_mod_cast lo
    simp [tile,lo,inside] at hi
    obtain ⟨_,_,_⟩ := hi; exact ⟨by linarith,by linarith,by linarith⟩
  · have upper : (m:ℝ) ≤ i.1.val+i.2.val := by exact_mod_cast (not_lt.mp lo)
    simp [tile,lo,inside] at hi
    obtain ⟨_,_,_⟩ := hi; exact ⟨by linarith,by linarith,by linarith⟩

/-- A closed unit interval containing x with its lower endpoint strictly below x unless x=0. -/
private theorem interval {x : ℝ} (hx : 0 ≤ x) : ∃ a : ℕ, (a:ℝ) ≤ x ∧ x ≤ a+1 ∧ (0 < x → (a:ℝ) < x) := by
  by_cases zero : x=0
  · exact ⟨0,by simp [zero],by simp [zero],by simp [zero]⟩
  · have positive := lt_of_le_of_ne hx (Ne.symm zero)
    have ce : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr positive
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero ce.ne'
    have lower : (a:ℝ) < x := Nat.lt_ceil.mp (by omega : a < ⌈x⌉₊)
    exact ⟨a,lower.le,by simpa [ha] using Nat.le_ceil x,fun _ => lower⟩

private theorem cover {m : ℕ} (hm : 0 < m) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ m) :
    ∃ i : Index m, inside (tile i) x y := by
  obtain ⟨a,ax,xa,strictA⟩ := interval hx
  obtain ⟨b,by',yb,strictB⟩ := interval hy
  have low : a+b < m := by
    by_cases xx : 0 < x
    · exact_mod_cast (show (a:ℝ)+b < m by linarith [strictA xx])
    · by_cases yy : 0 < y
      · exact_mod_cast (show (a:ℝ)+b < m by linarith [strictB yy])
      · have zeroA : a=0 := by exact_mod_cast (show (a:ℝ)=0 by linarith [Nat.cast_nonneg (α:=ℝ) a])
        have zeroB : b=0 := by exact_mod_cast (show (b:ℝ)=0 by linarith [Nat.cast_nonneg (α:=ℝ) b])
        simpa [zeroA,zeroB] using hm
  by_cases below : x+y ≤ (a:ℝ)+b+1
  · exact ⟨upIndex m a b low,by simpa [inside] using And.intro ax (And.intro by' below)⟩
  · have more : a+b+1 < m := by exact_mod_cast (show (a:ℝ)+b+1 < m by linarith)
    refine ⟨downIndex m (a+1) (b+1) (by omega) (by omega) (by omega),?_⟩
    simp [inside]
    exact ⟨xa,yb,by linarith⟩

/-- The unit triangles in the grid really are a Euclidean dissection. -/
theorem physical {m : ℕ} (hm : 0 < m) :
    IsEquilateralTriangle (m:ℝ) (reg 0 0 m) ∧
    (∀ i : Index m, IsEquilateralTriangle 1 (tileRegion (tile i))) ∧
    (⋃ i : Index m,tileRegion (tile i))=reg 0 0 m ∧
    ∀ i j : Index m, i≠j → Disjoint (interior (tileRegion (tile i))) (interior (tileRegion (tile j))) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨by simpa [abs_of_pos mp] using equilateral 0 0 m mp.ne',?_,?_,?_⟩
  · intro i
    have hd : (tile i).d=1 ∨ (tile i).d= -1 := by unfold tile; split <;> simp
    rcases hd with hd|hd <;> have nz : ((tile i).d:ℝ) ≠ 0 := by simp [hd]
    all_goals simpa [tileRegion,hd] using equilateral (tile i).a (tile i).b (tile i).d nz
  · ext p
    have out : p∈reg 0 0 m ↔ 0 ≤ U p ∧ 0 ≤ V p ∧ U p+V p ≤ m := by simp [reg,mp.le]
    have mem (q : Tile) : p∈tileRegion q ↔ inside q (U p) (V p) := by simp [tileRegion,reg,inside]
    simp only [Set.mem_iUnion,mem,out]; exact ⟨fun ⟨i,h⟩ => contained i h,fun ⟨hx,hy,hs⟩ => cover hm hx hy hs⟩
  · intro i j ne
    apply reg_separated
    have z := separated i j ne
    unfold Separated at z
    exact_mod_cast z

end TriLower.RegularGrid
