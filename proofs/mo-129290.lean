import OMAStatements.S_mo_129290

open Matrix OMA.S_mo_129290 in
theorem OMA.solution : type_of% @OMA.S_mo_129290.main := by
  intro V _ G _ hG
  dsimp only
  intro x y
  classical
  let d : ℤ := G.dist x y
  let u (z : V) : ℤ := G.dist x z
  let w (z : V) : ℤ := G.adjMatrix ℤ z y
  have step (z : V) (hz : G.Adj y z) : u z = d+1 ∨ u z = d ∨ u z = d-1 := by
    have hi := hG.dist_triangle (u := x) (v := y) (w := z)
    have hj := hG.dist_triangle (u := x) (v := z) (w := y)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hz] at hi
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hz.symm] at hj
    dsimp [u,d]
    omega
  let C (t : ℤ) := ∑ z, if G.Adj y z ∧ u z = d + t then (1:ℤ) else 0
  let m := ∑ z, u z * w z
  let q := ∑ z, (u z)^2 * w z
  let k := ∑ z, w z
  change 2*C 1 = q - 2*d*m + d^2*k + (m-d*k) ∧
    2*C (-1) = q - 2*d*m + d^2*k - (m-d*k)
  constructor <;> dsimp only [C,m,q,k] <;>
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro z _ <;> by_cases hz : G.Adj y z
  all_goals first
    | have hw : w z = 1 := by simp [w,SimpleGraph.adjMatrix_apply,hz.symm]
      rcases step z hz with h|h|h <;> simp [hz,hw,h] <;> ring_nf <;> split_ifs <;> omega
    | have hw : w z = 0 := by simp [w,SimpleGraph.adjMatrix_apply,show ¬G.Adj z y from fun h => hz h.symm]
      simp [hz,hw]
