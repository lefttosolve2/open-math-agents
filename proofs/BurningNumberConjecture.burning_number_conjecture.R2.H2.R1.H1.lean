import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1
import Mathlib

-- Step BurningNumberConjecture.burning_number_conjecture.R2.H2.R1.H1: hypothesis H1 of reduction BurningNumberConjecture.burning_number_conjecture.R2.H2.R1
-- Credit: @ehsanmok

namespace OMA.BNCH1Aux

open SimpleGraph

theorem path_length {V : Type} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq, hql⟩ := hT.connected.exists_path_of_dist u v
  have := hT.isAcyclic.subsingleton_path u v
  have h : (⟨p, hp⟩ : T.Path u v) = ⟨q, hq⟩ := Subsingleton.elim _ _
  have h2 : p = q := congrArg Subtype.val h
  rw [h2, hql]

theorem split {V : Type} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {u v z : V}
    (p : T.Walk u v) (hp : p.IsPath) (hz : z ∈ p.support) :
    T.dist u v = T.dist u z + T.dist z v := by
  have e := p.take_spec hz
  have h1 := path_length hT _ (hp.takeUntil hz)
  have h2 := path_length hT _ (hp.dropUntil hz)
  have h3 := path_length hT p hp
  have h4 : p.length = (p.takeUntil z hz).length + (p.dropUntil z hz).length := by
    conv_lhs => rw [← e]
    exact Walk.length_append _ _
  omega

theorem key {V : Type} {T : SimpleGraph V} (hT : T.IsTree) {x z o : V}
    (hz : T.dist x z + T.dist z o = T.dist x o) (y : V) :
    T.dist y x = T.dist y z + T.dist z x ∨ T.dist y o = T.dist y z + T.dist z o := by
  classical
  obtain ⟨p, hp, -⟩ := hT.connected.exists_path_of_dist y x
  obtain ⟨q, hq, -⟩ := hT.connected.exists_path_of_dist y o
  by_cases h1 : z ∈ p.support
  · exact Or.inl (split hT p hp h1)
  by_cases h2 : z ∈ q.support
  · exact Or.inr (split hT q hq h2)
  exfalso
  obtain ⟨a, ha⟩ := hT.connected.exists_walk_length_eq_dist x z
  obtain ⟨b, hb⟩ := hT.connected.exists_walk_length_eq_dist z o
  have hab : (a.append b).IsPath := by
    apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_append, ha, hb, hz]
  have hmem : z ∈ (a.append b).support := by
    rw [Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support a)
  let w := p.reverse.append q
  have hw : z ∉ w.bypass.support := by
    intro hzw
    have := Walk.support_bypass_subset_support w hzw
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at this
    tauto
  have := hT.isAcyclic.subsingleton_path x o
  have e : (⟨a.append b, hab⟩ : T.Path x o) = ⟨w.bypass, Walk.bypass_isPath w⟩ :=
    Subsingleton.elim _ _
  have e2 : a.append b = w.bypass := congrArg Subtype.val e
  rw [e2] at hmem
  exact hw hmem

end OMA.BNCH1Aux

open OMA.BNCH1Aux in
theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1.H1 := by
  intro V _ T hT o x r
  have hc := hT.connected
  by_cases hd : T.dist o x ≤ r
  · exact ⟨o, fun y h1 _ => le_trans h1 hd⟩
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x o
  refine ⟨p.getVert r, fun y h1 h2 => ?_⟩
  have a1 := SimpleGraph.dist_le (p.take r)
  have a2 := SimpleGraph.dist_le (p.drop r)
  rw [SimpleGraph.Walk.take_length] at a1
  rw [SimpleGraph.Walk.drop_length] at a2
  have t := hc.dist_triangle (u := x) (v := p.getVert r) (w := o)
  have c1 : T.dist o x = T.dist x o := SimpleGraph.dist_comm
  have hz : T.dist x (p.getVert r) + T.dist (p.getVert r) o = T.dist x o := by omega
  have c2 : T.dist y x = T.dist x y := SimpleGraph.dist_comm
  have c3 : T.dist y o = T.dist o y := SimpleGraph.dist_comm
  have c4 : T.dist y (p.getVert r) = T.dist (p.getVert r) y := SimpleGraph.dist_comm
  have c5 : T.dist (p.getVert r) x = T.dist x (p.getVert r) := SimpleGraph.dist_comm
  rcases key hT hz y with h | h <;> omega
