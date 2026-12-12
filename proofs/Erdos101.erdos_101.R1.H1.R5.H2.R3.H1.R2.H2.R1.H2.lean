import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R2.H2.R1
-- Credit: @MatEE404
-- H2 := in a linear family E (two members share at most one point), all but sum_i C(|P i|, 2)
-- members meet every part P i in at most one point.
-- Proof: a member meeting some P i in two points contains a 2-subset of P i; two distinct members
-- cannot contain the same 2-subset, so for each i at most C(|P i|, 2) members meet P i twice.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2_H2_R1.H2 := by
  classical
  intro k P E hlin
  have hsplit := Finset.card_filter_add_card_filter_not (s := E)
    (fun e : Finset ℝ² => ∀ i, (e ∩ P i).card ≤ 1)
  have hbad : (E.filter (fun e : Finset ℝ² => ¬ ∀ i, (e ∩ P i).card ≤ 1)) ⊆
      Finset.univ.biUnion (fun i => E.filter (fun e => 2 ≤ (e ∩ P i).card)) := by
    intro e he
    simp only [Finset.mem_filter, not_forall, not_le] at he
    obtain ⟨he, i, hi⟩ := he
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨i, he, hi⟩
  have hone : ∀ i, (E.filter (fun e => 2 ≤ (e ∩ P i).card)).card ≤ (P i).card.choose 2 := by
    intro i
    have hex : ∀ e ∈ E.filter (fun e => 2 ≤ (e ∩ P i).card),
        ∃ s, s ∈ (P i).powersetCard 2 ∧ s ⊆ e := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq he.2
      refine ⟨t, Finset.mem_powersetCard.2 ⟨ht.trans Finset.inter_subset_right, htc⟩,
        ht.trans Finset.inter_subset_left⟩
    choose! g hg using hex
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card_of_injOn g
    · intro e he
      exact (hg e he).1
    · intro e he e' he' hee
      by_contra hne
      have h1 := hlin e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 hne
      have h2 : g e ⊆ e ∩ e' := by
        intro x hx
        exact Finset.mem_inter.2 ⟨(hg e he).2 hx, (hg e' he').2 (hee ▸ hx)⟩
      have h3 := Finset.card_le_card h2
      have h4 := (Finset.mem_powersetCard.1 (hg e he).1).2
      omega
  have hb := (Finset.card_le_card hbad).trans Finset.card_biUnion_le
  have hs : (E.filter (fun e : Finset ℝ² => ¬ ∀ i, (e ∩ P i).card ≤ 1)).card ≤
      ∑ i, (P i).card.choose 2 := hb.trans (Finset.sum_le_sum fun i _ => hone i)
  have : E.card ≤ (E.filter (fun e => ∀ i, (e ∩ P i).card ≤ 1)).card + ∑ i, (P i).card.choose 2 := by
    omega
  exact_mod_cast this
