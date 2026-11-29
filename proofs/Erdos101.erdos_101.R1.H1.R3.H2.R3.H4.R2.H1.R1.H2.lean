import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R2.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R2.H1.R1
-- Credit: @joffewilliam
-- Keep the points whose fibre has at most two elements. Counting fibres of size three, of which
-- there are at most as many as there are small fibres, shows that a quarter of W survives.

open EuclideanGeometry
open scoped Classical

namespace OMA.ScoutFibreTwo

lemma fibres {α β : Type*} [DecidableEq α] [DecidableEq β] (W : Finset α) (f : α → β)
    (h3 : ∀ L ∈ W.image f, (W.filter (fun p => f p = L)).card ≤ 3)
    (h2 : W.card ≤ 2 * (W.image f).card) :
    W.card ≤ 4 * (W.filter (fun p => (W.filter (fun r => f r = f p)).card ≤ 2)).card := by
  set W' := W.filter (fun p => (W.filter (fun r => f r = f p)).card ≤ 2) with hW'
  set P := W.image f with hP
  set small := P.filter (fun L => (W.filter (fun p => f p = L)).card ≤ 2) with hsmall
  set big := P.filter (fun L => ¬ (W.filter (fun p => f p = L)).card ≤ 2) with hbig
  have hsplit : small.card + big.card = P.card := Finset.card_filter_add_card_filter_not _
  have hsW : small.card ≤ W'.card := by
    have hsub : small ⊆ W'.image f := by
      intro L hL
      obtain ⟨hLP, hc⟩ := Finset.mem_filter.1 hL
      obtain ⟨p, hp, hpL⟩ := Finset.mem_image.1 hLP
      refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, ?_⟩, hpL⟩
      rw [hpL]
      exact hc
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hbig3 : 3 * big.card + W'.card ≤ W.card := by
    have hsplitW : W'.card + (W.filter (fun p =>
        ¬ (W.filter (fun r => f r = f p)).card ≤ 2)).card = W.card :=
      Finset.card_filter_add_card_filter_not _
    have hsub : big.biUnion (fun L => W.filter (fun p => f p = L))
        ⊆ W.filter (fun p => ¬ (W.filter (fun r => f r = f p)).card ≤ 2) := by
      intro p hp
      obtain ⟨L, hL, hp⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨hpW, hpL⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_filter.2 ⟨hpW, ?_⟩
      rw [hpL]
      exact (Finset.mem_filter.1 hL).2
    have hdisj : (big : Set β).PairwiseDisjoint (fun L => W.filter (fun p => f p = L)) := by
      intro L _ M _ hne
      refine Finset.disjoint_left.2 fun p hpL hpM => hne ?_
      exact (Finset.mem_filter.1 hpL).2.symm.trans (Finset.mem_filter.1 hpM).2
    have hc3 : ∀ L ∈ big, (W.filter (fun p => f p = L)).card = 3 := by
      intro L hL
      obtain ⟨hLP, hc⟩ := Finset.mem_filter.1 hL
      have := h3 L hLP
      omega
    have h := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hc3, Finset.sum_const, smul_eq_mul] at h
    omega
  omega

end OMA.ScoutFibreTwo

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1.H2 := by
  intro W q P h3 h2 W'
  have hq : W.card ≤ 4 * W'.card := by
    have h := OMA.ScoutFibreTwo.fibres W (fun p => line[ℝ, q, p])
      (fun L hL => by
        refine le_trans (le_of_eq ?_) (h3 L (by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hL
          exact Finset.mem_image.2 ⟨p, hp, rfl⟩))
        exact congrArg Finset.card (Finset.ext fun p => by
          simp only [Finset.mem_filter]))
      (le_trans h2 (le_of_eq (congrArg (fun s : Finset (AffineSubspace ℝ ℝ²) => 2 * s.card)
        (Finset.ext fun L => by simp only [P, Finset.mem_image]))))
    refine le_trans h (le_of_eq (congrArg (fun s : Finset ℝ² => 4 * s.card) (Finset.ext fun p => ?_)))
    simp only [W', Finset.mem_filter]
  refine ⟨hq, fun L hL => ?_⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hL
  obtain ⟨hpW, hp2⟩ := Finset.mem_filter.1 hp
  refine le_trans (Finset.card_le_card fun r hr => ?_) hp2
  obtain ⟨hr, hrL⟩ := Finset.mem_filter.1 hr
  exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).1, hrL⟩
