import Connectivity
import EarFace

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem full_side_on_common_line {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (dis : Disjoint (interior U) (interior V)) {x y : Plane}
    (hx : x ∈ U ∩ V) (hy : y ∈ U ∩ V) (hne : x ≠ y) :
    ∃ A ∈ U, ∃ B ∈ U, dist A B = s ∧ line[ℝ,x,y] = line[ℝ,A,B] := by
  have cv : Convex ℝ V := by
    obtain ⟨_,a,b,c,_,_,_,rfl⟩ := hV
    exact convex_convexHull _ _
  have reg : V ⊆ closure (interior V) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty hV)]
    exact subset_closure
  have d := (dis.closure_right isOpen_interior).mono_right reg
  obtain ⟨hs,P,Q,R,hPQ,hQR,hRP,hu⟩ := hU
  let b := triangleBasis (equilateral_independent hs hPQ hQR hRP)
  have hull : U = convexHull ℝ (range b) := by simpa only [b,triangleBasis_range] using hu
  let m := lineMap x y (1/2:ℝ)
  have hmV : m ∈ V := cv.segment_subset hx.2 hy.2 (lineMap_mem_segment ℝ _ _ (by norm_num))
  have hi : m ∉ interior U := fun h => disjoint_left.mp d h hmV
  have hex : ∃ i, b.coord i m ≤ 0 := by
    by_contra! h
    apply hi
    rwa [hull,b.interior_convexHull]
  obtain ⟨i,hi⟩ := hex
  have hxU := hull ▸ hx.1
  have hyU := hull ▸ hy.1
  have pos (z) (h : z ∈ convexHull ℝ (range b)) : 0 ≤ b.coord i z := by
    rw [b.convexHull_eq_nonneg_coord] at h
    exact h i
  have hx0 := pos x hxU
  have hy0 := pos y hyU
  have cm : b.coord i m = (b.coord i x + b.coord i y)/2 := by
    simp [m,apply_lineMap,lineMap_apply_ring]; ring
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i <;> decide
  have he := triangle_coordinate_face b hij hik hjk
  have on {p} (hp : p ∈ convexHull ℝ (range b)) (c : b.coord i p=0) : p ∈ line[ℝ,b j,b k] := by
    have h : p ∈ segment ℝ (b j) (b k) := he ▸ (show p ∈ _ ∩ {z | b.coord i z = 0} from ⟨hp,c⟩)
    exact (line[ℝ,b j,b k]).convex.segment_subset (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) h
  have hv (l : Fin 3) : b l ∈ U := hull ▸ subset_convexHull ℝ (range b) (mem_range_self l)
  refine ⟨b j,hv j,b k,hv k,?_,affineSpan_pair_eq_of_mem_of_mem_of_ne (on hxU (by linarith))
    (on hyU (by linarith)) hne⟩
  have ac := (dist_comm P R).trans hRP
  fin_cases j <;> fin_cases k <;> simp_all [b,dist_comm]

end TriLower
