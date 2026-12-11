import ThreeBridge

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem triangle_coordinate_face (b : AffineBasis (Fin 3) ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    convexHull ℝ (range b) ∩ {x | b.coord i x = 0} = segment ℝ (b j) (b k) := by
  ext x
  have hcoord (n : Fin 3) (t : ℝ) : b.coord n (lineMap (b j) (b k) t) =
      (1-t) * (if n = j then 1 else 0) + t * (if n = k then 1 else 0) := by
    simp [apply_lineMap, lineMap_apply_ring, b.coord_apply]
  constructor
  · rintro ⟨hx,h0⟩
    change b.coord i x = 0 at h0
    rw [b.convexHull_eq_nonneg_coord] at hx
    have hsum := b.sum_coord_apply_eq_one x
    rw [Fin.sum_univ_three] at hsum
    have h : b.coord j x + b.coord k x = 1 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith
    rw [segment_eq_image_lineMap]
    refine ⟨b.coord k x, ⟨hx k, by linarith [hx j]⟩, b.ext_elem ?_⟩
    intro n
    rw [hcoord]
    have hn : n = i ∨ n = j ∨ n = k := by omega
    rcases hn with hn | hn | hn
    · rw [hn]
      simp [hij,hik,h0]
    · rw [hn]
      simp [hjk]
      linarith
    · rw [hn]
      simp [Ne.symm hjk]
  · intro hx
    refine ⟨(convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (mem_range_self j)) (subset_convexHull ℝ _ (mem_range_self k)) hx,?_⟩
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t,_,rfl⟩ := hx
    change b.coord i (lineMap (b j) (b k) t) = 0
    simp [hcoord,hij,hik]

end TriLower
