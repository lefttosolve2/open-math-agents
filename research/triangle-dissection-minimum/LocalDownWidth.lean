import FiveDownEdges
import SixUprightsRequired

open Set OMA.S_oeis_a290653
namespace TriLower

theorem sole_supplier_bounds_width {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {T : Fin n → Set Plane} {side : Fin n→ℕ} (shape : ∀ z, IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (ori : ∀ z, Nonempty (UpTriangle b (T z)) ∨ Nonempty (DownTriangle b (T z)))
    {v u : Fin n} (D : DownTriangle b (T v)) (U : UpTriangle b (T u)) (k : Fin 3)
    (only : ∀ z (V : UpTriangle b (T z)), V.a k=D.a k → z=u) : D.g≤U.g := by
  obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  have cov := down_edge_covered shape cov dis ori D ki kj ij
  have incl {x} (h : x∈segment ℝ (D.v i) (D.v j)) : x∈T u := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp (cov h)
    obtain ⟨V,ve⟩ := z.property
    exact only _ V ve ▸ hz
  have l := (U.mem_iff _).1 (incl (left_mem_segment ℝ _ _)) i
  have h := U.upper_bound i _ (incl (right_mem_segment ℝ _ _))
  rw [D.coords,if_pos rfl] at l
  rw [D.coords,if_neg ij] at h
  linarith

theorem some_supplier_at_cap {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {T : Fin n → Set Plane} {side : Fin n→ℕ} (shape : ∀ z, IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (ori : ∀ z, Nonempty (UpTriangle b (T z)) ∨ Nonempty (DownTriangle b (T z)))
    {v : Fin n} (D : DownTriangle b (T v)) (k : Fin 3) :
    ∃ u, ∃ U : UpTriangle b (T u), U.a k=D.a k := by
  obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  have cov := down_edge_covered shape cov dis ori D ki kj ij
  obtain ⟨z,_⟩ := mem_iUnion.mp (cov (left_mem_segment ℝ _ _))
  exact ⟨z.val,z.property⟩

end TriLower
