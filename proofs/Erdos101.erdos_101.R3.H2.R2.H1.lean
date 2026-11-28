import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2
import Mathlib

/-!
# Unordered-pair charging bound for `Erdos101.erdos_101.R3.H2.R2.H1`

Each four-point line of `T` either contains at least three points outside `U` (hence is spanned
by a pair of distinct points in `G`) or contains at least two points of `U` (hence is spanned by
a pair of distinct points in `U`), bounding the total count by `G.card.choose 2 + U.card.choose 2`.
-/

open EuclideanGeometry
open scoped Classical

private lemma four_lines_finite' (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points_card' {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma pair_spans_card_le (X : Finset ℝ²) :
    (((X : Finset ℝ²).powersetCard 2).image
      (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))).card ≤ X.card.choose 2 :=
  Finset.card_image_le.trans (by simp)

private lemma mem_pair_spans {X : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {a b : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b)
    (hab : line[ℝ, a, b] = L) :
    L ∈ ((X : Finset ℝ²).powersetCard 2).image
      (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²)) := by
  refine Finset.mem_image.mpr ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · simp [hne]
  · simpa using hab

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2.H1 := by
  intro T G U clean
  let J := fun X : Finset ℝ² =>
    ((X : Finset ℝ²).powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
  let rich := (four_lines_finite' T).toFinset
  have cover : rich ⊆ J G ∪ J U := by
    intro L hL
    have mem := (four_lines_finite' T).mem_toFinset.mp hL
    by_cases h : L ∈ J G
    · exact Finset.mem_union_left _ h
    · apply Finset.mem_union_right
      let F := T.filter (fun p => p ∈ L)
      have size : F.card = 4 := four_points_card' mem
      have few : ¬ 3 ≤ (F.filter fun p => p ∉ U).card := by
        intro H
        obtain ⟨a, ha, b, hb, hab, he⟩ := clean L mem H
        exact h (mem_pair_spans ha hb hab he)
      have sum := Finset.card_filter_add_card_filter_not (s := F) (p := fun p => p ∉ U)
      have two : 1 < (F.filter fun p => ¬ p ∉ U).card := by omega
      obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp two
      obtain ⟨haF, hag⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbF, hbg⟩ := Finset.mem_filter.mp hb
      obtain ⟨_, haL⟩ := Finset.mem_filter.mp haF
      obtain ⟨_, hbL⟩ := Finset.mem_filter.mp hbF
      apply mem_pair_spans (not_not.mp hag) (not_not.mp hbg) hne
      obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := mem
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hne
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite' T)]
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add (pair_spans_card_le _) (pair_spans_card_le _)))
