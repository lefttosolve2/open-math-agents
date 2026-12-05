import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1

import Mathlib

/-! Tripod distances in a rooted tree give the deepest-vertex center bound. -/


namespace TreeCenter

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V} {x y : V}

/-- In a tree every path has the length of a shortest walk between its endpoints. -/
theorem path_length_eq_dist (hT : T.IsTree) (P : T.Walk x y) (hP : P.IsPath) :
    P.length = T.dist x y := by
  obtain ⟨Q, hQ, hlen⟩ := hT.connected.exists_path_of_dist x y
  have heq : P = Q := (hT.existsUnique_path x y).unique hP hQ
  simpa only [heq] using hlen

private theorem drop_getVert_sub (P : T.Walk x y) {r i : ℕ} (h : r ≤ i) :
    (P.drop r).getVert (i - r) = P.getVert i := by
  rw [Walk.drop_getVert, Nat.add_sub_of_le h]

private theorem dist_getVert_le_of_le (P : T.Walk x y) {r i : ℕ} (h : r ≤ i) :
    T.dist (P.getVert r) (P.getVert i) ≤ i - r := by
  rw [← drop_getVert_sub P h]
  refine (SimpleGraph.dist_le ((P.drop r).take (i - r))).trans ?_
  rw [Walk.take_length]
  exact inf_le_left

/-- An index segment bounds graph distance on any walk, including clamped indices. -/
theorem dist_getVert_le (P : T.Walk x y) (r i : ℕ) :
    T.dist (P.getVert r) (P.getVert i) ≤ (r - i) + (i - r) := by
  by_cases h : r ≤ i
  · have hle := dist_getVert_le_of_le P h
    omega
  · rw [SimpleGraph.dist_comm]
    have hle := dist_getVert_le_of_le P (by omega : i ≤ r)
    omega

/-- The first `i` edges of a tree path are a shortest path. -/
theorem dist_start_getVert (hT : T.IsTree) (P : T.Walk x y) (hP : P.IsPath)
    (i : ℕ) (hi : i ≤ P.length) : T.dist x (P.getVert i) = i := by
  rw [← path_length_eq_dist hT (P.take i) (hP.take i), Walk.take_length]
  exact inf_eq_left.mpr hi

/-- The remaining edges of a tree path give the exact distance to its endpoint. -/
theorem dist_getVert_end (hT : T.IsTree) (P : T.Walk x y) (hP : P.IsPath) (i : ℕ) :
    T.dist (P.getVert i) y = P.length - i := by
  rw [← path_length_eq_dist hT (P.drop i) (hP.drop i), Walk.drop_length]

private theorem dist_getVert_eq_of_le (hT : T.IsTree) (P : T.Walk x y) (hP : P.IsPath)
    {r i : ℕ} (h : r ≤ i) (hi : i ≤ P.length) :
    T.dist (P.getVert r) (P.getVert i) = i - r := by
  have hlen := path_length_eq_dist hT ((P.drop r).take (i - r)) ((hP.drop r).take (i - r))
  rw [← drop_getVert_sub P h, ← hlen, Walk.take_length, Walk.drop_length]
  exact inf_eq_left.mpr (by omega)

/-- A segment of a tree path is itself shortest between the indicated vertices. -/
theorem dist_getVert_eq (hT : T.IsTree) (P : T.Walk x y) (hP : P.IsPath)
    (r i : ℕ) (hr : r ≤ P.length) (hi : i ≤ P.length) :
    T.dist (P.getVert r) (P.getVert i) = (r - i) + (i - r) := by
  by_cases h : r ≤ i
  · have heq := dist_getVert_eq_of_le hT P hP h hi
    omega
  · rw [SimpleGraph.dist_comm]
    have heq := dist_getVert_eq_of_le hT P hP (by omega : i ≤ r) hr
    omega

theorem dist_getVert_eq_natDist (hT : T.IsTree) (P : T.Walk x y) (hP : P.IsPath)
    (r i : ℕ) (hr : r ≤ P.length) (hi : i ≤ P.length) :
    T.dist (P.getVert r) (P.getVert i) = Nat.dist r i :=
  dist_getVert_eq hT P hP r i hr hi

end TreeCenter

namespace TreeCenter

open SimpleGraph

/-- The first common vertex on the route from y to the root splits the three
distances into branch lengths h, k and P.length - h. -/
theorem tripod {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {x o : V}
    (P : T.Walk x o) (hP : P.IsPath) (y : V) (r : ℕ) (_hr : r ≤ P.length) :
    ∃ h k : ℕ, h ≤ P.length ∧ T.dist x y = h + k ∧
      T.dist o y = P.length - h + k ∧
      T.dist (P.getVert r) y ≤ (r - h) + (h - r) + k := by
  classical
  obtain ⟨Q, hQlen⟩ := hT.connected.exists_walk_length_eq_dist y o
  have hQ : Q.IsPath := Q.isPath_of_length_eq_dist hQlen
  have hex : ∃ j : ℕ, j ≤ Q.length ∧ Q.getVert j ∈ P.support := by
    refine ⟨Q.length, le_rfl, ?_⟩
    rw [Walk.getVert_length]
    exact P.end_mem_support
  let k := Nat.find hex
  have hk : k ≤ Q.length ∧ Q.getVert k ∈ P.support := Nat.find_spec hex
  have hkQ : k ≤ Q.length := hk.1
  have hfirst (j : ℕ) (hj : j < k) : Q.getVert j ∉ P.support := by
    intro hmem
    have hmin : k ≤ j := Nat.find_min' hex ⟨by omega, hmem⟩
    omega
  let a := Q.getVert k
  have ha : a ∈ P.support := hk.2
  let p : T.Walk x a := P.takeUntil a ha
  let q : T.Walk y a := Q.take k
  have hp : p.IsPath := hP.takeUntil ha
  have hq : q.IsPath := hQ.take k
  have hqLen : q.length = k := by
    change (Q.take k).length = k
    rw [Walk.take_length, inf_eq_left.mpr hkQ]
  have hpLen : p.length ≤ P.length := P.length_takeUntil_le_length ha

  have htail : P.dropUntil a ha = Q.drop k :=
    (hT.existsUnique_path a o).unique (hP.dropUntil ha) (hQ.drop k)
  have htailLen : (P.dropUntil a ha).length = Q.length - k := by
    rw [htail, Walk.drop_length]
  have hsplit : p.length + (P.dropUntil a ha).length = P.length := by
    simpa only [p, Walk.length_append] using
      congrArg (fun w : T.Walk x o => w.length) (P.take_spec ha)

  have hjoin : (p.append q.reverse).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    refine ⟨hp.support_nodup, hq.reverse.support_nodup.tail, List.disjoint_left.mpr ?_⟩
    intro v hvp hvq
    have hvP : v ∈ P.support := P.support_takeUntil_subset_support ha hvp
    have hvReverse : v ∈ q.reverse.support := q.reverse.mem_support_iff.mpr (Or.inr hvq)
    have hvTake : v ∈ q.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hvReverse
    have hnotHead : a ∉ q.reverse.support.tail := by
      have hnodup : (a :: q.reverse.support.tail).Nodup := by
        rw [q.reverse.cons_tail_support]
        exact hq.reverse.support_nodup
      exact (List.nodup_cons.mp hnodup).1
    have hne : v ≠ a := fun h => hnotHead (h ▸ hvq)
    obtain ⟨j, hjVert, hjLen⟩ := Walk.mem_support_iff_exists_getVert.mp hvTake
    have hjk : j ≤ k := hqLen ▸ hjLen
    have hjQ : Q.getVert j = v := by
      change (Q.take k).getVert j = v at hjVert
      rwa [Walk.take_getVert, inf_eq_right.mpr hjk] at hjVert
    have hjNe : j ≠ k := by
      intro hj
      exact hne (by simpa only [hj, a] using hjQ.symm)
    exact hfirst j (lt_of_le_of_ne hjk hjNe) (hjQ.symm ▸ hvP)

  have hxy : T.dist x y = p.length + k := by
    rw [← path_length_eq_dist hT (p.append q.reverse) hjoin, Walk.length_append,
      Walk.length_reverse, hqLen]
  have hay : T.dist a y = k := calc
    T.dist a y = T.dist y a := SimpleGraph.dist_comm
    _ = q.length := (path_length_eq_dist hT q hq).symm
    _ = k := hqLen
  refine ⟨p.length, k, hpLen, hxy, ?_, ?_⟩
  · rw [SimpleGraph.dist_comm, ← hQlen]
    omega
  · have hza := dist_getVert_le P r p.length
    have hget : P.getVert p.length = a :=
      Walk.getVert_length_takeUntil (p := P) ha
    rw [hget] at hza
    have ht : T.dist (P.getVert r) y ≤ T.dist (P.getVert r) a + T.dist a y :=
      hT.connected.dist_triangle
    exact ht.trans (Nat.add_le_add hza hay.le)

end TreeCenter

namespace TreeCenter

/-- Choose the ancestor of `x` at distance `r`, stopping at the root if necessary. -/
theorem radius_center {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (o x : V) (r : ℕ) :
    ∃ z : V, ∀ y : V,
      T.dist o y ≤ T.dist o x → T.dist x y ≤ 2 * r → T.dist z y ≤ r := by
  by_cases hroot : T.dist o x ≤ r
  · exact ⟨o, fun _ hy _ => hy.trans hroot⟩
  obtain ⟨P, hP, hPx⟩ := hT.connected.exists_path_of_dist x o
  have hdepth : P.length = T.dist o x :=
    hPx.trans (SimpleGraph.dist_comm (G := T) (u := x) (v := o))
  have hr : r ≤ P.length := by omega
  refine ⟨P.getVert r, ?_⟩
  intro y hy hxy
  obtain ⟨h, k, hle, hxEq, hoEq, hz⟩ := tripod hT P hP y r hr
  have hbranch : k ≤ h := by omega
  omega

end TreeCenter

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1.H1 := by
  intro V _ T hT o x r
  exact TreeCenter.radius_center hT o x r
