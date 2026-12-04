import OMAStatements.S_mo_129290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129290.main := by
  intro V _ G _ hconn
  intro D A M Q x y d deg first second
  have key : ∀ z, G.Adj y z → ((G.dist x z : ℤ) = G.dist x y + 1 ∨ (G.dist x z : ℤ) = G.dist x y ∨ (G.dist x z : ℤ) = G.dist x y - 1) := by
    intro z h
    have h1 := hconn.dist_triangle (u:=x) (v:=y) (w:=z)
    have h2 := hconn.dist_triangle (u:=x) (v:=z) (w:=y)
    have e1 : G.dist y z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
    have e2 : G.dist z y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
    omega
  have hs : second + first = ∑ z, (if G.Adj y z then ((G.dist x z : ℤ) - d) ^ 2 + ((G.dist x z : ℤ) - d) else 0) := by
    simp only [second, first, M, Q, deg, D, A, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : G.Adj y z
    · simp [h, G.adj_comm z y]; ring
    · simp [h, G.adj_comm z y]
  have hd : second - first = ∑ z, (if G.Adj y z then ((G.dist x z : ℤ) - d) ^ 2 - ((G.dist x z : ℤ) - d) else 0) := by
    simp only [second, first, M, Q, deg, D, A, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : G.Adj y z
    · simp [h, G.adj_comm z y]; ring
    · simp [h, G.adj_comm z y]
  have dd : d = (G.dist x y : ℤ) := rfl
  rw [hs, hd]
  unfold OMA.S_mo_129290.neighborCounts
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : G.Adj y z
    · rcases key z h with e | e | e <;> simp [h, e, dd] <;> ring_nf <;> omega
    · simp [h]
  · refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : G.Adj y z
    · rcases key z h with e | e | e <;> simp [h, e, dd] <;> ring_nf <;> omega
    · simp [h]
