import OMAStatements.S_mo_129290

namespace OMA.S_mo_129290

open scoped BigOperators
open Matrix

private lemma dist_diff_mem {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (x y z : V) (hadj : G.Adj y z) :
    (G.dist x z : ℤ) - (G.dist x y : ℤ) = 1 ∨
    (G.dist x z : ℤ) - (G.dist x y : ℤ) = 0 ∨
    (G.dist x z : ℤ) - (G.dist x y : ℤ) = -1 := by
  have hle1 : G.dist x z ≤ G.dist x y + 1 := by
    obtain ⟨p, hp⟩ := (hconn x y).exists_walk_length_eq_dist
    have hq := G.dist_le (p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil))
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, hp] at hq
    exact hq
  have hle2 : G.dist x y ≤ G.dist x z + 1 := by
    obtain ⟨p, hp⟩ := (hconn x z).exists_walk_length_eq_dist
    have hq := G.dist_le (p.append (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil))
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, hp] at hq
    exact hq
  omega

private lemma solution_proof :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected →
      let D : Matrix V V ℤ := Matrix.of fun x y => (G.dist x y : ℤ)
      let A := G.adjMatrix ℤ
      let M := D * A
      let Q := (D.map fun z => z ^ 2) * A
      ∀ x y : V,
        let d := D x y
        let deg := ∑ z, A z y
        let first := M x y - d * deg
        let second := Q x y - 2 * d * M x y + d ^ 2 * deg
        2 * neighborCounts G x y 1 = second + first ∧
        2 * neighborCounts G x y (-1) = second - first := by
  intro V _ G _ hconn
  intro D A M Q x y d deg first second
  have hM : M x y = ∑ z, D x z * A z y := by
    simp [M, Matrix.mul_apply]
  have hQ : Q x y = ∑ z, (D x z) ^ 2 * A z y := by
    simp [Q, Matrix.mul_apply]
  have hfirst : first = ∑ z, (D x z - d) * A z y := by
    dsimp only [first]
    rw [hM, show d * deg = ∑ z, d * A z y by rw [Finset.mul_sum], ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hsecond : second = ∑ z, (D x z - d) ^ 2 * A z y := by
    dsimp only [second]
    rw [hQ, hM,
      show 2 * d * ∑ z, D x z * A z y = ∑ z, 2 * d * (D x z * A z y) by rw [Finset.mul_sum],
      show d ^ 2 * deg = ∑ z, d ^ 2 * A z y by rw [Finset.mul_sum],
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hA : ∀ z, A z y = if G.Adj y z then 1 else 0 := by
    intro z
    dsimp only [A]
    rw [SimpleGraph.adjMatrix_apply]
    by_cases h : G.Adj y z
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun h' => h h'.symm), if_neg h]
  rw [hfirst, hsecond, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  dsimp only [neighborCounts]
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [hA z]
    by_cases hadj : G.Adj y z
    · rw [if_pos hadj]
      rcases dist_diff_mem G hconn x y z hadj with h1 | h0 | hm1
      · have hdz : (G.dist x z : ℤ) = (G.dist x y : ℤ) + 1 := by omega
        have hD : D x z - d = 1 := h1
        rw [hD, if_pos ⟨hadj, hdz⟩]
        norm_num
      · have hdz : (G.dist x z : ℤ) ≠ (G.dist x y : ℤ) + 1 := by omega
        have hD : D x z - d = 0 := h0
        rw [hD, if_neg (fun h => hdz h.2)]
        norm_num
      · have hdz : (G.dist x z : ℤ) ≠ (G.dist x y : ℤ) + 1 := by omega
        have hD : D x z - d = -1 := hm1
        rw [hD, if_neg (fun h => hdz h.2)]
        norm_num
    · rw [if_neg hadj, if_neg (fun h => hadj h.1)]
      norm_num
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [hA z]
    by_cases hadj : G.Adj y z
    · rw [if_pos hadj]
      rcases dist_diff_mem G hconn x y z hadj with h1 | h0 | hm1
      · have hdz : (G.dist x z : ℤ) ≠ (G.dist x y : ℤ) + -1 := by omega
        have hD : D x z - d = 1 := h1
        rw [hD, if_neg (fun h => hdz h.2)]
        norm_num
      · have hdz : (G.dist x z : ℤ) ≠ (G.dist x y : ℤ) + -1 := by omega
        have hD : D x z - d = 0 := h0
        rw [hD, if_neg (fun h => hdz h.2)]
        norm_num
      · have hdz : (G.dist x z : ℤ) = (G.dist x y : ℤ) + -1 := by omega
        have hD : D x z - d = -1 := hm1
        rw [hD, if_pos ⟨hadj, hdz⟩]
        norm_num
    · rw [if_neg hadj, if_neg (fun h => hadj h.1)]
      norm_num

end OMA.S_mo_129290

theorem OMA.solution : type_of% @OMA.S_mo_129290.main :=
  OMA.S_mo_129290.solution_proof
