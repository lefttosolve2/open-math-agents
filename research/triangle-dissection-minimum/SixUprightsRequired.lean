import FiveDownEdges
import FiveBoundaryProfile
import SevenBreaks

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem UpTriangle.upper_bound {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (U : UpTriangle b T) (k : Fin 3) : ∀ p∈T, b.coord k p ≤ U.a k+U.g := by
  have hh : convexHull ℝ (range U.v) ⊆ (b.coord k) ⁻¹' Iic (U.a k+U.g) := by
    apply convexHull_min _ ((convex_Iic _).affine_preimage _)
    rintro _ ⟨j,rfl⟩
    change b.coord k (U.v j) ≤ U.a k+U.g
    rw [U.coords]
    split_ifs <;> linarith [U.pos]
  exact fun p h => hh ((Set.ext_iff.mp U.hull _).mp h)

/-- A perfect equilateral tiling uses at least six tiles in the orientation of the outer triangle. -/
theorem six_uprights_required {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    6 ≤ (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card := by
  classical
  by_contra! less
  obtain ⟨G⟩ := five_boundary_config b t f T side shape cov dis per corn unique hL sides (by omega)
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  obtain ⟨idx,W,pos,_,uniq,width,all⟩ := five_boundary_profile G corn inj small per res
  have orien := orientations_of_tiling b shape cov dis (corn 0).1.ne' (corn 0).2.2
  obtain ⟨d,nu,hd⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis
    (fun i => ⟨(corn i).1,small i,(corn i).2.2⟩) G.i G.j G.ij
  obtain ⟨D⟩ := (orien d).resolve_left nu
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ d
  have dv (i) : D.v i ∈ T d := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
  have level : D.a G.k=D.g := by
    have h := D.low_coord G.k _ hd
    simp [cut_coord,G.ik.symm,G.jk.symm] at h
    have h' := sub (dv G.k)
    rw [b.convexHull_eq_nonneg_coord] at h'
    have l := h' G.k
    rw [D.coords,if_pos rfl] at l
    linarith
  have cover := down_edge_covered shape cov dis orien D G.ik.symm G.jk.symm G.ij
  obtain ⟨z,hz⟩ := mem_iUnion.mp (cover (left_mem_segment ℝ _ _))
  obtain ⟨V,vh⟩ := z.property
  obtain ⟨r,ridx⟩ := all z.val V (by rw [vh]; exact (D.upper_inside sub G.k).1)
  have wh : (W r).a G.k=D.a G.k := by
    have ww := V.lower_unique ((W r).castSet (congrArg T ridx.symm)) G.k
    exact ((UpTriangle.castSet_a ..).symm.trans ww.symm).trans vh
  have covered {x : Plane} (hx : x∈segment ℝ (D.v G.i) (D.v G.j)) : x ∈ T (idx r) := by
    obtain ⟨l,hl⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨S,sh⟩ := l.property
    exact uniq r l.val S (sh.trans wh.symm) ▸ hl
  have l := ((W r).mem_iff _).1 (covered (left_mem_segment ℝ _ _)) G.i
  have u := (W r).upper_bound G.i _ (covered (right_mem_segment ℝ _ _))
  rw [D.coords,if_pos rfl] at l
  rw [D.coords,if_neg G.ij] at u
  have w := width r
  linarith

end TriLower
