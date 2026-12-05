import OMAStatements.S_mo_129290
import Mathlib

/-!
With `e z = dist x z - dist x y`, both `first` and `second` are sums over the neighbours `z`
of `y` of `e z` and `e z ^ 2`. In a connected graph `e z` is `-1`, `0` or `1` for a neighbour,
so `e z ^ 2 + e z` (resp. `e z ^ 2 - e z`) is twice the indicator of `e z = 1` (resp. `-1`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_129290.main := by
  intro V _ G _ hconn D A M Q x y d deg first second
  have key : ∀ z, G.Adj y z → ((G.dist x z : ℤ) - G.dist x y = -1 ∨
      (G.dist x z : ℤ) - G.dist x y = 0 ∨ (G.dist x z : ℤ) - G.dist x y = 1) := by
    intro z hz
    have h1 : G.dist x z ≤ G.dist x y + G.dist y z := hconn.dist_triangle
    have h2 : G.dist x y ≤ G.dist x z + G.dist z y := hconn.dist_triangle
    have h3 : G.dist y z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hz
    have h4 : G.dist z y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hz.symm
    omega
  have hM : M x y = ∑ z, D x z * A z y := by
    simp only [M, Matrix.mul_apply]
  have hQ : Q x y = ∑ z, D x z ^ 2 * A z y := by
    simp only [Q, Matrix.mul_apply, Matrix.map_apply]
  have hn1 : 2 * OMA.S_mo_129290.neighborCounts G x y 1
      = ∑ z, ((D x z - d) ^ 2 + (D x z - d)) * A z y := by
    rw [OMA.S_mo_129290.neighborCounts, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [D, d, A, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
    by_cases hz : G.Adj y z
    · rw [if_pos hz.symm]
      rcases key z hz with h | h | h
      · rw [h, if_neg (fun h' => by have := h'.2; omega)]
        norm_num
      · rw [h, if_neg (fun h' => by have := h'.2; omega)]
        norm_num
      · rw [h, if_pos ⟨hz, by omega⟩]
        norm_num
    · rw [if_neg (fun h' => hz h'.1), if_neg (fun h' => hz h'.symm)]
      ring
  have hn2 : 2 * OMA.S_mo_129290.neighborCounts G x y (-1)
      = ∑ z, ((D x z - d) ^ 2 - (D x z - d)) * A z y := by
    rw [OMA.S_mo_129290.neighborCounts, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [D, d, A, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
    by_cases hz : G.Adj y z
    · rw [if_pos hz.symm]
      rcases key z hz with h | h | h
      · rw [h, if_pos ⟨hz, by omega⟩]
        norm_num
      · rw [h, if_neg (fun h' => by have := h'.2; omega)]
        norm_num
      · rw [h, if_neg (fun h' => by have := h'.2; omega)]
        norm_num
    · rw [if_neg (fun h' => hz h'.1), if_neg (fun h' => hz h'.symm)]
      ring
  refine ⟨?_, ?_⟩
  · rw [hn1]
    show _ = (Q x y - 2 * d * M x y + d ^ 2 * ∑ z, A z y) + (M x y - d * ∑ z, A z y)
    rw [hQ, hM]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  · rw [hn2]
    show _ = (Q x y - 2 * d * M x y + d ^ 2 * ∑ z, A z y) - (M x y - d * ∑ z, A z y)
    rw [hQ, hM]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
