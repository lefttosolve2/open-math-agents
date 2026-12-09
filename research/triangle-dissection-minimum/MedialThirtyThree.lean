import MedialPartition
import FigureNineConstruction
import UnitSlotGeometry

/-! A perfect dissection with a medial tile and exactly 33 rows, using the verified
side-39 Figure 8 and side-48 Figure 9 tables in two of the three corner triangles. -/

open Fig8 OMA.S_oeis_a290653
namespace TriLower.LatticeTable.Medial.ThirtyThree

def table (i : Fin 33) : Tile :=
  if i.val = 0 then central 624
  else if i.val = 1 then ⟨0,0,624⟩
  else if h : i.val < 17 then tileShift 624 0 (tileScale 16 (Fig8.catalogue ⟨i.val-2, by omega⟩))
  else tileShift 0 624 (tileScale 13 (Fig9.first_catalogue ⟨i.val-17, by omega⟩))

theorem central_tile : table 0 = central 624 := rfl

private def eightIndex (i : Fin 15) : Fin 33 := ⟨2+i.val, by omega⟩
private def nineIndex (i : Fin 16) : Fin 33 := ⟨17+i.val, by omega⟩

private theorem eightRow : ∀ i, table (eightIndex i) = tileShift 624 0 (tileScale 16 (Fig8.catalogue i)) :=
  by decide +kernel

private theorem nineRow : ∀ i, table (nineIndex i) = tileShift 0 624 (tileScale 13 (Fig9.first_catalogue i)) :=
  by decide +kernel

private theorem nineCover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 48) :
    ∃ i, inside (Fig9.first_catalogue i) x y := by
  have h : Pt x y ∈ reg 0 0 48 := by simpa [reg] using And.intro hx (And.intro hy hs)
  rw [← Fig9.first_perfect_table.cover] at h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  exact ⟨i, by simpa [Fig9.region,reg,inside] using hi⟩

set_option maxHeartbeats 1000000 in
theorem certificate : CertifiedTable 1248 table := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro x y hx hy hs
  norm_num at hs
  by_cases hsum : x+y ≤ 624
  · refine ⟨1, ?_⟩
    change inside ⟨0,0,624⟩ x y
    simpa [inside] using And.intro hx (And.intro hy hsum)
  by_cases hright : 624 ≤ x
  · obtain ⟨i, hi⟩ := Fig8.cover ((x-624)/16) (y/16) (by linarith) (by linarith) (by linarith)
    refine ⟨eightIndex i, ?_⟩
    rw [eightRow]
    have hc := shift_inside 624 0 (scale_inside (V := 16) (by decide) hi)
    convert hc using 1 <;> push_cast <;> ring
  by_cases htop : 624 ≤ y
  · obtain ⟨i, hi⟩ := nineCover (x/13) ((y-624)/13) (by linarith) (by linarith) (by linarith)
    refine ⟨nineIndex i, ?_⟩
    rw [nineRow]
    have hc := shift_inside 0 624 (scale_inside (V := 13) (by decide) hi)
    convert hc using 1 <;> push_cast <;> ring
  · refine ⟨0, ?_⟩
    rw [central_tile]
    norm_num [central, inside]
    exact ⟨by linarith, by linarith, by linarith⟩

end TriLower.LatticeTable.Medial.ThirtyThree

namespace TriLower.LatticeTable.Medial

private theorem midpoint_pt (a b c d : ℝ) :
    midpoint ℝ (Pt a b) (Pt c d) = Pt ((a+c)/2) ((b+d)/2) := by
  apply eq_of_U_V <;> simp [midpoint_eq_smul_add, invOf_eq_inv] <;> ring

private theorem coordinate_dist_sq (a b c d : ℝ) :
    dist (Pt a b) (Pt c d) ^ 2 = (a-c)^2+(a-c)*(b-d)+(b-d)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  change (a+b/2-(c+d/2))^2 + (Real.sqrt 3*b/2-Real.sqrt 3*d/2)^2 = _
  linear_combination ((b-d)^2/4) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

private theorem signed_region_hull (a b d : ℝ) (hd : d ≠ 0) :
    reg a b d = convexHull ℝ {Pt a b, Pt (a+d) b, Pt a (b+d)} := by
  apply Set.Subset.antisymm
  · intro p hp
    let s := (U p-a)/d
    let t := (V p-b)/d
    have hs : 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 := by
      by_cases h : 0 ≤ d
      · have hpos : 0 < d := lt_of_le_of_ne h (Ne.symm hd)
        simp [reg, h] at hp
        dsimp [s,t]
        rw [← add_div, div_le_iff₀ hpos]
        exact ⟨div_nonneg (by linarith [hp.1]) h, div_nonneg (by linarith [hp.2.1]) h,
          by linarith [hp.2.2]⟩
      · have hneg : d < 0 := lt_of_not_ge h
        simp [reg, h] at hp
        dsimp [s,t]
        rw [← add_div, div_le_iff_of_neg hneg]
        exact ⟨div_nonneg_of_nonpos (by linarith [hp.1]) hneg.le,
          div_nonneg_of_nonpos (by linarith [hp.2.1]) hneg.le,
          by linarith [hp.2.2]⟩
    apply mem_convexHull_of_exists_fintype ![1-s-t,s,t] ![Pt a b,Pt (a+d) b,Pt a (b+d)]
    · intro i
      fin_cases i <;> simp <;> linarith [hs.1, hs.2.1, hs.2.2]
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp
    · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero,
        add_zero]
      apply eq_of_U_V <;> simp [s,t] <;> field_simp <;> ring
  · apply convexHull_min _ (convex_reg a b d)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    by_cases h : 0 ≤ d <;> rcases hp with rfl|rfl|rfl <;> simp [reg,h] <;> (try constructor) <;> linarith

/-- The canonical outer region has the stated three vertices and side length. -/
theorem canonical_outer_triangle (D : ℕ) (hD : 0 < D) :
    dist (Pt 0 0) (Pt D 0) = D ∧ dist (Pt D 0) (Pt 0 D) = D ∧
    dist (Pt 0 D) (Pt 0 0) = D ∧ reg 0 0 D = convexHull ℝ {Pt 0 0, Pt D 0, Pt 0 D} := by
  have hr : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first | (apply (sq_eq_sq₀ dist_nonneg hr.le).mp; rw [coordinate_dist_sq]; ring) |
    (simpa using signed_region_hull 0 0 (D : ℝ) hr.ne')

/-- The designated medial row is exactly the hull of the three outer-side midpoints. -/
theorem central_midpoint_hull (d : ℕ) (hd : 0 < d) :
    tileRegion (central d) = convexHull ℝ
      {midpoint ℝ (Pt (2*d) 0) (Pt 0 (2*d)), midpoint ℝ (Pt 0 0) (Pt 0 (2*d)),
       midpoint ℝ (Pt 0 0) (Pt (2*d) 0)} := by
  have h : -(d : ℝ) < 0 := neg_lt_zero.mpr (by exact_mod_cast hd)
  have half (r : ℝ) : 2*r/2 = r := by ring
  simp [tileRegion, central, signed_region_hull _ _ _ h.ne, midpoint_pt, half]

theorem ThirtyThree.midpoint_tile :
    tileRegion (ThirtyThree.table 0) = convexHull ℝ
      {midpoint ℝ (Pt 1248 0) (Pt 0 1248), midpoint ℝ (Pt 0 0) (Pt 0 1248),
       midpoint ℝ (Pt 0 0) (Pt 1248 0)} := by
  rw [ThirtyThree.central_tile]
  convert central_midpoint_hull 624 (by decide) using 1
  norm_num

end TriLower.LatticeTable.Medial
