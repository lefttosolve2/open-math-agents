import OMAStatements.S_mo_338642
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

-- Problem: Γ-pivot vertices in a finite tree (MathOverflow 338642)
-- Credit: @yhay81
-- Γ maps pivots to pivots. Take pivots a ≠ b at maximal distance d, the path P from b to a,
-- and γ ∈ Γ fixing b and moving the second vertex of P. In a tree, P reversed followed by γ P
-- is a path from a to γ a, so the pivots a, γ a are at distance 2d > d.

namespace OMA.P338642

open OMA.S_mo_338642 SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

theorem common_snd (hT : G.IsAcyclic) {v x y z : V} (P : G.Walk v x) (Q : G.Walk v y)
    (hP : P.IsPath) (hQ : Q.IsPath) (hz : z ≠ v) (hzP : z ∈ P.support) (hzQ : z ∈ Q.support) :
    P.snd = Q.snd := by
  have h := (hT.subsingleton_path v z).elim ⟨P.takeUntil z hzP, hP.takeUntil hzP⟩
    ⟨Q.takeUntil z hzQ, hQ.takeUntil hzQ⟩
  have h' : P.takeUntil z hzP = Q.takeUntil z hzQ := congrArg Subtype.val h
  rw [← Walk.snd_takeUntil hz P hzP, ← Walk.snd_takeUntil hz Q hzQ, h']

theorem join_path (hT : G.IsAcyclic) {v x y : V} (P : G.Walk v x) (Q : G.Walk v y)
    (hP : P.IsPath) (hQ : Q.IsPath) (hne : P.snd ≠ Q.snd) : (P.reverse.append Q).IsPath := by
  rw [hT.isPath_iff_isTrail, Walk.isTrail_append]
  refine ⟨hP.reverse.isTrail, hQ.isTrail, ?_⟩
  intro e he1 he2
  rw [Walk.edges_reverse, List.mem_reverse] at he1
  induction e using Sym2.ind with
  | h a b =>
    have hab : G.Adj a b := P.adj_of_mem_edges he1
    by_cases ha : a = v
    · have hb : b ≠ v := by
        rintro rfl; subst ha; exact G.irrefl hab
      exact hne (common_snd hT P Q hP hQ hb (P.snd_mem_support_of_mem_edges he1)
        (Q.snd_mem_support_of_mem_edges he2))
    · exact hne (common_snd hT P Q hP hQ ha (P.fst_mem_support_of_mem_edges he1)
        (Q.fst_mem_support_of_mem_edges he2))

theorem path_len (hT : G.IsTree) {a b : V} (W : G.Walk a b) (hW : W.IsPath) :
    W.length = G.dist a b := by
  obtain ⟨w0, hw0⟩ := hT.connected.exists_walk_length_eq_dist a b
  have := (hT.isAcyclic.subsingleton_path a b).elim ⟨W, hW⟩
    ⟨w0, Walk.isPath_of_length_eq_dist w0 hw0⟩
  rw [show W = w0 from congrArg Subtype.val this, hw0]

theorem pivot_map {Γ : Subgroup (G ≃g G)} {u : V} (hu : IsPivot G Γ u) {γ : G ≃g G}
    (hγ : γ ∈ Γ) : IsPivot G Γ (γ u) := by
  intro w hw
  have hw' : G.Adj u (γ⁻¹ w) := by
    have := (γ⁻¹).map_rel_iff.2 hw
    simpa using this
  obtain ⟨δ, hδ, hδu, hδw⟩ := hu _ hw'
  refine ⟨γ * δ * γ⁻¹, Γ.mul_mem (Γ.mul_mem hγ hδ) (Γ.inv_mem hγ), ?_, ?_⟩
  · simp [RelIso.mul_apply, hδu]
  · intro h
    apply hδw
    have := congrArg (fun t => γ⁻¹ t) h
    simpa [RelIso.mul_apply] using this

end OMA.P338642

open OMA.S_mo_338642 OMA.P338642 SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_338642.main := by
  intro V _ G hT Γ u v hu hv
  classical
  by_contra huv
  let S := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : V × V => IsPivot G Γ p.1 ∧ IsPivot G Γ p.2)
  have hS : (u, v) ∈ S := by simp [S, hu, hv]
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := S.exists_max_image (fun p => G.dist p.1 p.2) ⟨_, hS⟩
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab
  obtain ⟨ha, hb⟩ := hab
  have hd : 0 < G.dist a b :=
    lt_of_lt_of_le (hT.connected.pos_dist_of_ne huv) (hmax _ hS)
  obtain ⟨P, hPl⟩ := hT.connected.exists_walk_length_eq_dist b a
  rw [dist_comm] at hPl
  have hP : P.IsPath := Walk.isPath_of_length_eq_dist P (by rw [hPl, dist_comm])
  have hPn : ¬ P.Nil := by
    rw [Walk.nil_iff_length_eq]; omega
  obtain ⟨γ, hγ, hγb, hγp⟩ := hb P.snd (Walk.adj_snd hPn)
  let Q : G.Walk b (γ a) := (P.map γ.toHom).copy hγb rfl
  have hQ : Q.IsPath := by
    simp only [Q, Walk.isPath_copy]
    exact hP.map γ.injective
  have hQs : Q.snd = γ P.snd := by
    simp [Q, Walk.snd, Walk.getVert_map]
  have hW := join_path hT.isAcyclic P Q hP hQ (by rw [hQs]; exact fun h => hγp h.symm)
  have hlen := path_len hT _ hW
  simp only [Walk.length_append, Walk.length_reverse, Q, Walk.length_copy,
    Walk.length_map] at hlen
  have hmem : (a, γ a) ∈ S := by
    simp [S, ha, pivot_map ha hγ]
  have := hmax _ hmem
  simp only at this
  omega
