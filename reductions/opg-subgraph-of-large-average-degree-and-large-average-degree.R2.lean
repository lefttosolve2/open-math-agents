import OMAStatements.S_opg_subgraph_of_large_average_degree_and_large_average_degree

/-!
The integer density inequality needs a positive vertex count. The original
real inequality excludes the empty graph as long as the threshold is positive.
A single edge handles target degree one, and the whole graph handles girth
bounds below three. The remaining obligations split at girth bound five.
-/

namespace OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2

open SimpleGraph

private def LargeGirthSubgraph {V : Type} (G : SimpleGraph V) (g k : ℕ) : Prop :=
  ∃ H : G.Subgraph, H.verts.Nonempty ∧
    k * H.verts.ncard ≤ 2 * H.edgeSet.ncard ∧ (g : ℕ∞) < H.coe.egirth

private def IntegerBound (g k : ℕ) : Prop :=
  ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 0 < Fintype.card V →
    d * Fintype.card V ≤ 2 * G.edgeSet.ncard → LargeGirthSubgraph G g k

private theorem easy_girth (g k : ℕ) (hg : g < 3) : IntegerBound g k := by
  refine ⟨k, ?_⟩
  intro V _ G hV hd
  have hne : Nonempty V := Fintype.card_pos_iff.mp hV
  refine ⟨⊤, Set.univ_nonempty, ?_, ?_⟩
  · change k * Set.univ.ncard ≤ 2 * G.edgeSet.ncard
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hd
  · exact (ENat.natCast_lt_natCast.mpr hg).trans_le SimpleGraph.three_le_egirth

private theorem one_edge_acyclic {V : Type} [Fintype V] (G : SimpleGraph V) {v w : V}
    (hvw : G.Adj v w) : (G.subgraphOfAdj hvw).coe.IsAcyclic := by
  classical
  let H := G.subgraphOfAdj hvw
  have hcard : Fintype.card H.verts = 2 := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.ncard_coe]
    exact Set.ncard_pair hvw.ne
  intro x p hp
  obtain ⟨ht, hlen⟩ := Walk.isCycle_iff_isPath_tail_and_le_length.mp hp
  have hshort := ht.length_lt
  rw [hcard, Walk.length_tail] at hshort
  omega

private theorem easy_degree (g : ℕ) : IntegerBound g 1 := by
  refine ⟨1, ?_⟩
  intro V _ G hV hd
  have he : G.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨e, he⟩ := he
  obtain ⟨⟨v, w⟩, rfl⟩ := Sym2.mk_surjective e
  have hvw := G.mem_edgeSet.mp he
  refine ⟨G.subgraphOfAdj hvw, ⟨v, by simp⟩, ?_, ?_⟩
  · rw [G.subgraphOfAdj_verts hvw, G.edgeSet_subgraphOfAdj hvw, Set.ncard_pair hvw.ne,
      Set.ncard_singleton]
  · rw [SimpleGraph.egirth_eq_top.mpr (one_edge_acyclic G hvw)]
    exact ENat.natCast_lt_top g

/-- Integer density for the remaining low girth bounds. -/
def H1 : Prop := ∀ g k : ℕ, 3 ≤ g → g ≤ 5 → 2 ≤ k → IntegerBound g k

/-- Integer density for girth bounds at least six. -/
def H2 : Prop := ∀ g k : ℕ, 6 ≤ g → 2 ≤ k → IntegerBound g k

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_subgraph_of_large_average_degree_and_large_average_degree.main := by
  intro moderate large g k hg hk
  have hcore : IntegerBound g k := by
    by_cases h₁ : k = 1
    · subst k
      exact easy_degree g
    by_cases h₃ : g < 3
    · exact easy_girth g k h₃
    by_cases h₅ : g ≤ 5
    · exact moderate g k (by omega) h₅ (by omega)
    · exact large g k (by omega) (by omega)
  obtain ⟨d, hd⟩ := hcore
  refine ⟨max d 1, ?_⟩
  intro V _ G hG
  have hV : 0 < Fintype.card V := by
    by_contra! hV
    have hzero : Fintype.card V = 0 := by omega
    rw [hzero, Nat.cast_zero, div_zero] at hG
    have hpos : (0 : ℝ) < (max d 1 : ℕ) := by
      exact_mod_cast (show 0 < max d 1 by omega)
    exact (not_le_of_gt hpos) hG
  have hV' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hd' : (max d 1) * Fintype.card V ≤ 2 * G.edgeSet.ncard := by
    exact_mod_cast (le_div_iff₀ hV').mp hG
  obtain ⟨H, hH, hcount, hgirth⟩ := hd V G hV ((Nat.mul_le_mul_right _ (le_max_left d 1)).trans hd')
  have hH' : (0 : ℝ) < H.verts.ncard := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hH
  refine ⟨H, hH, (le_div_iff₀ hH').mpr ?_, hgirth⟩
  exact_mod_cast hcount

end OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2
