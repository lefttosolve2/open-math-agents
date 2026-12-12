import OMAReductions.R_arxiv_1807_04826_R1_H4_R1

/-!
# Partial cover from a maximum matching

Credit: @tyagishubham177
The matching and cover extrema are attained by the parent reduction's
matching_attained and cover_attained lemmas.
-/

open Finset
open OMA.S_arxiv_1807_04826 OMA.R_arxiv_1807_04826_R1

theorem OMA.solution : OMA.R_arxiv_1807_04826_R1_H4_R1.H1 := by
  classical
  intro r k E hk size
  obtain ⟨M, hm, hmcard⟩ := matching_attained E
  have enough : nu E - k ≤ M.card := by omega
  obtain ⟨N, sub, hn⟩ := exists_subset_card_eq enough
  let S := N.biUnion id
  let F := E.filter (fun e => Disjoint e S)
  have subF : F ⊆ E := filter_subset _ _
  have inside : ∀ e ∈ N, e ⊆ S := by
    intro e he x hx
    exact mem_biUnion.mpr ⟨e, he, hx⟩
  have cost : S.card ≤ r * (nu E - k) := by
    calc
      (N.biUnion id).card ≤ ∑ e ∈ N, (id e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ N, r := sum_le_sum fun e he => (size e (hm.1 (sub he))).2
      _ = r * (nu E - k) := by simp [hn, Nat.mul_comm]
  refine ⟨F, subF, ?_, ?_⟩
  · obtain ⟨P, hp, hpcard⟩ := matching_attained F
    have cross : ∀ e ∈ P, ∀ f ∈ N, Disjoint e f := by
      intro e he f hf
      have hd : Disjoint e S := (mem_filter.mp (hp.1 he)).2
      exact Finset.disjoint_left.mpr fun _ hx hy =>
        Finset.disjoint_left.mp hd hx (inside f hf hy)
    have separate : Disjoint P N := by
      refine Finset.disjoint_left.mpr ?_
      intro e he hf
      obtain ⟨x, hx⟩ := (size e (hm.1 (sub hf))).1
      exact Finset.disjoint_left.mp (cross e he e hf) hx hx
    have big : (P ∪ N).card ≤ nu E := by
      apply card_le_nu
      constructor
      · intro e he
        exact (mem_union.mp he).elim (fun h => subF (hp.1 h)) (fun h => hm.1 (sub h))
      · intro e he f hf hne
        change Disjoint e f
        simp only [Finset.mem_coe, Finset.mem_union] at he hf
        rcases he with he | he <;> rcases hf with hf | hf
        · exact hp.2 he hf hne
        · exact cross e he f hf
        · exact (cross f hf e he).symm
        · exact hm.2 (sub he) (sub hf) hne
    rw [card_union_of_disjoint separate] at big
    omega
  · obtain ⟨T, ht, htcard⟩ := cover_attained F fun e he => (size e (subF he)).1
    have joined : tau E ≤ (S ∪ T).card := by
      apply tau_le_cover
      intro e he
      by_cases hd : Disjoint e S
      · obtain ⟨x, hx, hxe⟩ := ht e (mem_filter.mpr ⟨he, hd⟩)
        exact ⟨x, mem_union.mpr (Or.inr hx), hxe⟩
      · obtain ⟨x, hxe, hx⟩ := Finset.not_disjoint_iff.mp hd
        exact ⟨x, mem_union.mpr (Or.inl hx), hxe⟩
    exact joined.trans ((card_union_le S T).trans (Nat.add_le_add cost htcard.le))
