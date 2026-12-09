import DownTriangle

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower.DownTriangle

variable {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}

theorem width_le_cap (D : DownTriangle b T) (sub : T ⊆ convexHull ℝ (range b)) (i : Fin 3) :
    D.g ≤ D.a i := by
  have mem : D.v i ∈ T := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
  have nn := sub mem
  rw [b.convexHull_eq_nonneg_coord] at nn
  have v := nn i
  rw [D.coords] at v
  simp at v
  linarith

theorem boundary_caps (D : DownTriangle b T) (sub : T ⊆ convexHull ℝ (range b)) {z : Plane}
    (mem : z ∈ T) {i : Fin 3} (h0 : b.coord i z = 0) :
    D.a i = D.g ∧ ∀ k, k ≠ i → D.a k = b.coord k z := by
  let w (k : Fin 3) : ℝ := if k=i then D.g else 0
  have sum : ∑ k, w k = ∑ k, (D.a k - b.coord k z) := by
    rw [Finset.sum_sub_distrib,D.sum_upper,b.sum_coord_apply_eq_one]
    simp [w]
  have le (k) : w k ≤ D.a k - b.coord k z := by
    by_cases hi : k=i
    · simpa [w,hi,h0] using D.width_le_cap sub i
    · simpa [w,hi] using (D.mem_iff z).mp mem k
  have eq (k) := (Finset.sum_eq_sum_iff_of_le (fun k _ => le k)).mp sum k (Finset.mem_univ _)
  constructor
  · simpa [w,h0] using (eq i).symm
  · intro k kneq
    have v := eq k
    simp [w,kneq] at v
    linarith

theorem translate_of_equal_width {S : Set Plane} (D : DownTriangle b T) (E : DownTriangle b S)
    (eq : D.g = E.g) : ∃ w : Plane, S = (fun x => x+w) '' T := by
  let w := E.v 0 - D.v 0
  have move (i : Fin 3) (x : Plane) : b.coord i (x+w) = b.coord i x + (E.a i - D.a i) := by
    have vv := (b.coord i).map_vadd x (E.v 0 -ᵥ D.v 0)
    rw [(b.coord i).linearMap_vsub] at vv
    change b.coord i ((E.v 0-D.v 0)+x) = (b.coord i (E.v 0) - b.coord i (D.v 0))+b.coord i x at vv
    rw [show x+w = (E.v 0-D.v 0)+x by dsimp [w]; abel,vv,D.coords,E.coords,eq]
    ring
  refine ⟨w,?_⟩
  ext y
  constructor
  · intro hy
    refine ⟨y-w,(D.mem_iff _).mpr ?_,sub_add_cancel _ _⟩
    intro i
    have m := move i (y-w)
    rw [sub_add_cancel] at m
    linarith [(E.mem_iff y).mp hy i]
  · rintro ⟨x,hx,rfl⟩
    apply (E.mem_iff _).mpr
    intro i
    rw [move]
    linarith [(D.mem_iff x).mp hx i]

end TriLower.DownTriangle
