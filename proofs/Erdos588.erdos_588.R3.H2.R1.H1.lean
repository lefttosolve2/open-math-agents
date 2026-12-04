import OMAReductions.R_Erdos588_erdos_588_R3_H2_R1
-- Step Erdos588.erdos_588.R3.H2.R1.H1: hypothesis H1 of reduction Erdos588.erdos_588.R3.H2.R1
-- Credit: @ehsanmok

/-!
k-point version of the unordered-pair charging argument `clean_bound` in
reductions/Erdos101.erdos_101.R3.H2.R2.lean (by Mark Marosi), adapted from four-point
lines to k-point lines for every k ≥ 4. It uses the finiteness, line-cardinality and
join lemmas of the parent reduction file.
-/

namespace OMA.R_Erdos588_erdos_588_R3_H2_R1

open EuclideanGeometry
open scoped Classical

theorem clean_bound_k : H1 := by
  intro k hk T G U clean
  let J := fun X : Finset ℝ² =>
    ((X : Finset ℝ²).powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
  let rich := (four_finite k T).toFinset
  have cover : rich ⊆ J G ∪ J U := by
    intro L hL
    have mem := (four_finite k T).mem_toFinset.mp hL
    by_cases h : L ∈ J G
    · exact Finset.mem_union_left _ h
    · apply Finset.mem_union_right
      let F := T.filter (fun p => p ∈ L)
      have size : F.card = k := four_card mem
      have few : ¬ 3 ≤ (F.filter fun p => p ∉ U).card := by
        intro H
        obtain ⟨a, ha, b, hb, hab, he⟩ := clean L mem H
        exact h (join_mem ha hb hab he)
      have sum := Finset.card_filter_add_card_filter_not (s := F) (p := fun p => p ∉ U)
      have two : 1 < (F.filter fun p => ¬ p ∉ U).card := by omega
      obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp two
      obtain ⟨haF, hag⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbF, hbg⟩ := Finset.mem_filter.mp hb
      obtain ⟨_, haL⟩ := Finset.mem_filter.mp haF
      obtain ⟨_, hbL⟩ := Finset.mem_filter.mp hbF
      apply join_mem (not_not.mp hag) (not_not.mp hbg) hne
      obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := mem
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hne
  rw [Set.ncard_eq_toFinset_card _ (four_finite k T)]
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add (joins_card _) (joins_card _)))

end OMA.R_Erdos588_erdos_588_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R3_H2_R1.H1 :=
  OMA.R_Erdos588_erdos_588_R3_H2_R1.clean_bound_k
