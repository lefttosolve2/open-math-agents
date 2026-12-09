import DownTriangle
open Set OMA.S_oeis_a290653
namespace TriLower

theorem DownTriangle.eq_tip_of_min {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (k : Fin 3) {p : Plane} (hp : p ∈ T)
    (hm : b.coord k p ≤ b.coord k (D.v k)) : p = D.v k := by
  let d (i : Fin 3) := b.coord i (D.v k)-b.coord i p
  have nn (i : Fin 3) : 0 ≤ d i := by
    apply sub_nonneg.mpr
    by_cases h : i=k
    · exact h ▸ hm
    · simpa [D.coords,h] using (D.mem_iff p).1 hp i
  have zero : ∑ i,d i=0 := by simp only [d,Finset.sum_sub_distrib,b.sum_coord_apply_eq_one,sub_self]
  apply b.ext_elem
  intro i
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).1 zero i (Finset.mem_univ i))).symm

theorem DownTriangle.outer_face {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (sub : T ⊆ convexHull ℝ (range b)) (k : Fin 3) :
    T ∩ {p | b.coord k p=0} ⊆ {D.v k} := by
  rintro p ⟨hp,h0⟩
  have hv : D.v k ∈ T := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self k))
  have hc := sub hv
  rw [b.convexHull_eq_nonneg_coord] at hc
  apply D.eq_tip_of_min k hp
  exact (show b.coord k p=0 from h0) ▸ hc k

end TriLower
