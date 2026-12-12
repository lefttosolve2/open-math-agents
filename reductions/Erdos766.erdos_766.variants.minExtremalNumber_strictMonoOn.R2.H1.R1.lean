import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2

/- Lower minimizers and the families of host graphs attaining their extrema.
Credit: @billylubanski. -/
namespace OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H1_R1

open SimpleGraph Filter Erdos766Minimum Erdos766
open scoped SimpleGraph

/-- When the exchanged edges meet, ask for the same extremal hosts.
Only the lower edge count l is minimized. -/
def H1 : Prop := ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l →
    l+1 < k^2/4 → l+1 ≤ 2*k-3 → ∀ F : SimpleGraph (Fin k),
    F.edgeSet.ncard = l+1 → F.IsBipartite →
    let D := fun e : F.edgeSet => F.deleteEdges {e.val}
    let X := fun e => {G : SimpleGraph (Fin n) |
      (D e).Free G ∧ G.edgeSet.ncard = extremalNumber n (D e)}
    ∀ e f : F.edgeSet, F.lineGraph.Adj e f →
      minExtremalNumber n k l = extremalNumber n (D e) →
      minExtremalNumber n k l = extremalNumber n (D f) → X e = X f

/-- Across different edge components, one-way inclusion in either
direction suffices. The forbidden graphs themselves need not be isomorphic. -/
def H2 : Prop := ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l →
    l+1 < k^2/4 → l+1 ≤ 2*k-3 → ∀ F : SimpleGraph (Fin k),
    F.edgeSet.ncard = l+1 → F.IsBipartite →
    let D := fun e : F.edgeSet => F.deleteEdges {e.val}
    let X := fun e => {G : SimpleGraph (Fin n) |
      (D e).Free G ∧ G.edgeSet.ncard = extremalNumber n (D e)}
    ∀ e f : F.edgeSet, ¬ F.lineGraph.Reachable e f →
      minExtremalNumber n k l = extremalNumber n (D e) →
      minExtremalNumber n k l = extremalNumber n (D f) → X e ⊆ X f ∨ X f ⊆ X e

/-- Select a common host by minimizing the size of its family. -/
theorem common {ι Ω : Type*} [Finite ι] [Nonempty ι] [Finite Ω]
    (L : SimpleGraph ι) (X : ι → Set Ω) (hne : ∀ e, (X e).Nonempty)
    (adj : ∀ e f, L.Adj e f → X e = X f)
    (apart : ∀ e f, ¬ L.Reachable e f → X e ⊆ X f ∨ X f ⊆ X e) :
    ∃ G, ∀ e, G ∈ X e := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨e,_,hmin⟩ := Finset.univ.exists_min_image (fun i => (X i).ncard)
    Finset.univ_nonempty
  obtain ⟨G,hG⟩ := hne e
  refine ⟨G,?_⟩
  intro f
  by_cases h : L.Reachable e f
  · have heq : X e = X f := by
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | tail _ edge ih => exact ih.trans (adj _ _ edge)
    exact heq ▸ hG
  · rcases apart e f h with sub | sub
    · exact sub hG
    · rw [Set.eq_of_subset_of_ncard_le sub (hmin f (Finset.mem_univ _))]
      exact hG

theorem main : H1 → H2 →
    OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2.H1 := by
  classical
  intro localEq apart k
  by_cases hk : k = 0
  · subst k
    exact Eventually.of_forall fun n l _ h _ => False.elim (by norm_num at h)
  filter_upwards [localEq k,apart k,eventually_ge_atTop k,
    eventually_minimizer_bipartite k (Nat.pos_of_ne_zero hk)] with n hadj hsep hkn hbip
  intro l hl hcap hs
  obtain ⟨T,hT,_⟩ := exists_bipartite_of_edge_count_le (show l ≤ k^2/4 by omega)
  obtain ⟨A,hA,hmin⟩ := exists_minimizer (n := n) ⟨T,hT⟩
  refine ⟨A,hA,hbip l (by omega) A hmin,?_⟩
  intro F hF hb
  by_contra! hle
  let D := fun e : F.edgeSet => F.deleteEdges {e.val}
  let X := fun e => {G : SimpleGraph (Fin n) |
    (D e).Free G ∧ G.edgeSet.ncard = extremalNumber n (D e)}
  have count (e : F.edgeSet) : (D e).edgeSet.ncard = l := by
    dsimp [D]
    rw [edgeSet_deleteEdges,Set.ncard_sdiff_singleton_of_mem e.property,hF]
    omega
  have plateau (e : F.edgeSet) : minExtremalNumber n k l = extremalNumber n (D e) := by
    apply le_antisymm (minExtremalNumber_le n _ (count e))
    rw [hmin]
    have hsub : D e ≤ F := F.deleteEdges_le _
    exact_mod_cast ((IsContained.of_le hsub).extremalNumber_le (n := n)).trans hle
  have nonempty (e : F.edgeSet) : (X e).Nonempty := by
    have hn : D e ≠ ⊥ := by
      intro he
      have := count e
      simp [he] at this
      omega
    obtain ⟨G,hdec,hmax⟩ := exists_isExtremal_free (V := Fin n) hn
    let _ : DecidableRel G.Adj := hdec
    refine ⟨G,hmax.prop,?_⟩
    simpa [← Set.ncard_coe_finset] using (isExtremal_free_iff.mp hmax).2
  have he : F.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨e,he⟩ := he
  let e₀ : F.edgeSet := ⟨e,he⟩
  let _ : Nonempty F.edgeSet := ⟨e₀⟩
  obtain ⟨G,hG⟩ := common F.lineGraph X nonempty
    (fun e f h => hadj l hl hcap hs F hF hb e f h (plateau e) (plateau f))
    (fun e f h => hsep l hl hcap hs F hF hb e f h (plateau e) (plateau f))
  have hgap := extremalNumber_gt_of_all_deletions_free hkn F G e₀ (fun e => (hG e).1)
  have heq : extremalNumber n A = extremalNumber n (D e₀) := by
    exact_mod_cast hmin.symm.trans (plateau e₀)
  rw [(hG e₀).2, ← heq] at hgap
  exact hgap.not_ge hle

end OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H1_R1

