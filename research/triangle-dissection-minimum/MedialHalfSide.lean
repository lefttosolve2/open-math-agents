import MedialMinimum
import RealMarkedLatticeTable

open Set Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable

namespace TriLower
namespace DownTriangle

variable {b : AffineBasis (Fin 3) ℝ Plane} {S : Set Plane}

private theorem width_le_level (V : DownTriangle b S)
    (sub : S ⊆ convexHull ℝ (range b)) (i : Fin 3) : V.g ≤ V.a i := by
  have h := (OrientedTile.level_bounds (Sum.inr V) sub i).2.1
  change 0 ≤ V.a i + -V.g at h
  linarith

/-- An enclosed inverted triangle has normalized side at most one half. -/
theorem half_side_bound (V : DownTriangle b S) (sub : S ⊆ convexHull ℝ (range b)) :
    V.g ≤ 1/2 := by
  have total := V.sum_upper
  rw [Fin.sum_univ_three] at total
  linarith only [V.width_le_level sub 0, V.width_le_level sub 1, V.width_le_level sub 2, total]

/-- Equality in the half-side bound forces precisely the midpoint triangle. -/
theorem eq_midpoints_of_half (V : DownTriangle b S) (sub : S ⊆ convexHull ℝ (range b))
    (half : V.g = 1/2) :
    S = convexHull ℝ (range (fun r : Fin 3 => midpoint ℝ (b (r+1)) (b (r+2)))) := by
  have total := V.sum_upper
  rw [Fin.sum_univ_three] at total
  have level (i : Fin 3) : V.a i = 1/2 := by
    fin_cases i <;> dsimp <;> linarith only [V.width_le_level sub 0, V.width_le_level sub 1,
      V.width_le_level sub 2, total, half]
  have verts : V.v = fun r : Fin 3 => midpoint ℝ (b (r+1)) (b (r+2)) := by
    funext r
    apply b.ext_elem
    intro i
    rw [V.coords, level, half, AffineMap.map_midpoint, midpoint_eq_smul_add, smul_eq_mul,
      b.coord_apply, b.coord_apply, invOf_eq_inv]
    split_ifs <;> norm_num <;> revert i r <;> decide
  rw [V.hull, verts]

end DownTriangle

/-- Below order 32, every oppositely oriented tile of a perfect real equilateral dissection
has side strictly less than half the outer side, in normalized barycentric coordinates. -/
theorem inverted_side_lt_half_of_order_lt_thirty_two {n : ℕ} {A B C : Plane} {L : ℝ}
    (hL : 0 < L) (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    {s : Fin n → ℝ} {T : Fin n → Set Plane}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (cover : (⋃ i, T i) = convexHull ℝ {A,B,C})
    (apart : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i)
    {j : Fin n} (V : DownTriangle (triangleBasis (equilateral_independent hL hAB hBC hCA)) (T j))
    (small : n < 32) : V.g < 1/2 := by
  let b := triangleBasis (equilateral_independent hL hAB hBC hCA)
  have sub : T j ⊆ convexHull ℝ (range b) := by
    rw [triangleBasis_range, ← cover]
    exact subset_iUnion T j
  refine lt_of_le_of_ne (V.half_side_bound sub) ?_
  intro half
  have mid := V.eq_midpoints_of_half sub half
  change T j = convexHull ℝ (range (fun r : Fin 3 => midpoint ℝ (b (r+1)) (b (r+2)))) at mid
  rw [show (fun r : Fin 3 => midpoint ℝ (b (r+1)) (b (r+2))) =
      ![midpoint ℝ B C, midpoint ℝ C A, midpoint ℝ A B] from by funext r; fin_cases r <;> rfl] at mid
  simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] at mid
  obtain ⟨d,U,_,cert,med⟩ := real_medial_table hL hAB hBC hCA shape cover apart per mid
  exact (Nat.not_le_of_gt small) (Medial.medial_order_ge_thirty_two cert med)

end TriLower

#print axioms TriLower.DownTriangle.half_side_bound
#print axioms TriLower.DownTriangle.eq_midpoints_of_half
#print axioms TriLower.inverted_side_lt_half_of_order_lt_thirty_two
