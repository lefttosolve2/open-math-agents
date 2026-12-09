import MedialMinimum
import MedialThirtyThree
import RealMarkedLatticeTable

/-! Lower and upper bounds for the minimum order of a perfect Euclidean dissection
containing the triangle formed by the three outer side midpoints. -/

open Fig8 Set OMA.S_oeis_a290653 TriLower.LatticeTable
namespace TriLower

/-- A perfect real-sided dissection with the triangle of the outer side midpoints as a tile. -/
def HasMedialPerfectDissection (n : ℕ) : Prop :=
  ∃ (L : ℝ) (A B C : Plane) (s : Fin n → ℝ) (T : Fin n → Set Plane) (j : Fin n),
    0 < L ∧ dist A B = L ∧ dist B C = L ∧ dist C A = L ∧
    (∀ i, IsEquilateralTriangle (s i) (T i)) ∧
    (⋃ i, T i) = convexHull ℝ {A,B,C} ∧
    (∀ i k, i ≠ k → Disjoint (interior (T i)) (interior (T k))) ∧
    (∀ i k, i ≠ k → ∀ v : Plane, T k ≠ (fun x => x+v) '' T i) ∧
    T j = convexHull ℝ {midpoint ℝ B C, midpoint ℝ C A, midpoint ℝ A B}

/-- The lower bound applies directly to the physical triangle and its Euclidean midpoints. -/
theorem HasMedialPerfectDissection.thirty_two_le {n : ℕ} (h : HasMedialPerfectDissection n) : 32 ≤ n := by
  obtain ⟨_,_,_,_,_,_,_,pos,ab,bc,ca,shape,cover,apart,per,med⟩ := h
  obtain ⟨_,_,_,cert,center⟩ := real_medial_table pos ab bc ca shape cover apart per med
  exact Medial.medial_order_ge_thirty_two cert center

/-- The explicit side-1248 table is a perfect physical dissection with a medial tile. -/
theorem medial_perfect_dissection_33 : HasMedialPerfectDissection 33 := by
  let T := Medial.ThirtyThree.table
  obtain ⟨_,shape,cover,apart,per⟩ := Medial.ThirtyThree.certificate.physical (by decide)
  obtain ⟨ab,bc,ca,out⟩ := Medial.canonical_outer_triangle 1248 (by decide)
  norm_num at ab bc ca out
  refine ⟨1248,Pt 0 0,Pt 1248 0,Pt 0 1248,fun i => (T i).d.natAbs,
    fun i => tileRegion (T i),0,by norm_num,ab,bc,ca,shape,cover.trans out,apart,per,?_⟩
  have swap : midpoint ℝ (Pt 0 1248) (Pt 0 0) = midpoint ℝ (Pt 0 0) (Pt 0 1248) :=
    midpoint_comm ..
  rw [swap]
  exact Medial.ThirtyThree.midpoint_tile

/-- The unconditional, kernel-checked possibilities for the minimum medial order. -/
theorem medial_minimum_candidates : IsLeast {n | HasMedialPerfectDissection n} 32 ∨
    IsLeast {n | HasMedialPerfectDissection n} 33 := by
  by_cases possible : HasMedialPerfectDissection 32
  · exact Or.inl ⟨possible,fun _ hn => hn.thirty_two_le⟩
  · refine Or.inr ⟨medial_perfect_dissection_33,?_⟩
    intro n hn
    have low := hn.thirty_two_le
    have ne : n ≠ 32 := fun heq => possible (heq ▸ hn)
    omega

/-- A shared upright width among all order-fifteen tables at each scale suffices for sharpness. -/
theorem medial_minimum_of_common_fifteen_width
    (common : ∀ d : ℕ, 0 < d → ∃ w : ℤ, ∀ U : Fin 15 → Tile,
      CertifiedTable d U → ∃ i, (U i).d = w) : IsLeast {n | HasMedialPerfectDissection n} 33 := by
  refine ⟨medial_perfect_dissection_33,?_⟩
  intro n hn
  obtain ⟨_,_,_,_,_,_,_,pos,ab,bc,ca,shape,cover,apart,per,med⟩ := hn
  obtain ⟨d,_,hd,cert,center⟩ := real_medial_table pos ab bc ca shape cover apart per med
  obtain ⟨w,hw⟩ := common d hd
  exact Medial.medial_order_ge_thirty_three_of_common_width cert center w hw

end TriLower
