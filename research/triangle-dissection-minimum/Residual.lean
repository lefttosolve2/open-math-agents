import Clip
import Adjacency
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem clipped_eq_residual {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ j, IsEquilateralTriangle (side j : ℝ) (T j))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (corn : ∀ i, 0 < t i ∧ t i ≤ 1 ∧
      T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (small : ∀ i, t i < 1) (pair : ∀ i j, i ≠ j → t i+t j ≤ 1) :
    clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val := by
  classical
  let U := ⋃ j : {j : Fin n // j ∉ range f}, T j.val
  have closedU : IsClosed U := isClosed_iUnion_of_finite fun j => equilateral_closed (shape j.val)
  have inS (j) : T j ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T j
  have strict (x : Plane) (hx : ∀ i, 0 < b.coord i x ∧ b.coord i x < 1-t i) : x ∈ U := by
    have hS : x ∈ convexHull ℝ (range b) := by
      rw [b.convexHull_eq_nonneg_coord]
      exact fun i => (hx i).1.le
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cov ▸ hS)
    have hne : j ∉ range f := by
      rintro ⟨i,rfl⟩
      exact (hx i).2.not_ge (corner_lower b i (corn i).1.le ((corn i).2.2 ▸ hj))
    exact mem_iUnion.mpr ⟨⟨j,hne⟩,hj⟩
  apply Subset.antisymm
  · intro x hx
    let total := ∑ k, (1-t k)
    have hh : 1 < total := by
      dsimp [total]; rw [Fin.sum_univ_three]
      linarith [pair 0 1 (by decide),pair 1 2 (by decide),pair 2 0 (by decide)]
    let w (k : Fin 3) := (1-t k)/total
    have hw : ∑ k, w k = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self (by linarith : total ≠ 0)
    let p := Finset.univ.affineCombination ℝ b w
    have hp (k) : 0 < b.coord k p ∧ b.coord k p < 1-t k := by
      rw [show b.coord k p = w k from b.coord_apply_combination_of_mem (Finset.mem_univ _) hw]
      exact ⟨div_pos (sub_pos.mpr (small k)) (by linarith), div_lt_self (sub_pos.mpr (small k)) hh⟩
    have seg : openSegment ℝ x p ⊆ U := by
      rw [openSegment_eq_image_lineMap]
      rintro z ⟨a,ha,rfl⟩
      apply strict
      intro k
      rw [apply_lineMap,lineMap_apply_ring]
      constructor
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2.le) (hx k).1)
          (mul_pos ha.1 (hp k).1)
      · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2.le) (sub_nonneg.mpr (hx k).2),
          mul_pos ha.1 (sub_pos.mpr (hp k).2)]
    exact (closure_minimal seg closedU) (segment_subset_closure_openSegment (left_mem_segment ..))
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    intro i
    have hS := inS j.val hj
    rw [b.convexHull_eq_nonneg_coord] at hS
    refine ⟨hS i,?_⟩
    have cd : Convex ℝ (T j.val) := by
      obtain ⟨_,p,q,r,_,_,_,he⟩ := shape j.val
      rw [he]
      exact convex_convexHull _ _
    have hi : interior (T j.val) ⊆ {z | b.coord i z ≤ 1 - t i} := by
      intro z hz
      change b.coord i z ≤ 1-t i
      by_contra! hn
      have hzi := interior_mono (inS j.val) hz
      rw [b.interior_convexHull] at hzi
      have hc : z ∈ interior (T (f i)) := by
        rw [(corn i).2.2]
        apply corner_interior b i (corn i).1
        intro k
        by_cases h : k=i
        · simpa [h] using hn
        · simpa [h] using hzi k
      exact Set.disjoint_left.mp (dis j.val (f i) (fun he => j.property ⟨i,he.symm⟩)) hz hc
    have incl := closure_minimal hi (isClosed_le (continuous_barycentric_coord b i) continuous_const)
    rw [cd.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty (shape j.val))] at incl
    exact incl (subset_closure hj)

end TriLower
