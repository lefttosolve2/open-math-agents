import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H1
-- Credit: @trnorga

import Mathlib

-- line_eq_of_two_pts and card_inter_eq_four are reproduced from @DPS0340's merged proof of
-- Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R2.H1.

namespace OMA.HD

open EuclideanGeometry Finset
open scoped Classical

lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

lemma card_inter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard


lemma deg_le {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (p : ℝ²) :
    (B.filter (fun L => p ∈ L)).card ≤ S.card := by
  have hex : ∀ L ∈ B.filter (fun L => p ∈ L), ∃ q ∈ S, q ∈ L ∧ q ≠ p := by
    intro L hL
    have h4 := card_inter_eq_four (hB L (mem_filter.1 hL).1)
    have : ((S.filter (fun x => x ∈ L)).erase p).Nonempty := by
      rw [← card_pos]; have := pred_card_le_card_erase (s := S.filter (fun x => x ∈ L)) (a := p); omega
    obtain ⟨q, hq⟩ := this
    obtain ⟨hqp, hq⟩ := mem_erase.1 hq
    exact ⟨q, (mem_filter.1 hq).1, (mem_filter.1 hq).2, hqp⟩
  choose! f hf using hex
  refine card_le_card_of_injOn f (fun L hL => (hf L hL).1) ?_
  intro L1 h1 L2 h2 he
  have a1 := hf L1 h1; have a2 := hf L2 h2
  rw [Finset.mem_coe] at h1 h2
  exact line_eq_of_two_pts (hB L1 (mem_filter.1 h1).1) (hB L2 (mem_filter.1 h2).1)
    (Ne.symm a1.2.2) (mem_filter.1 h1).2 a1.2.1 (mem_filter.1 h2).2 (he ▸ a2.2.1)

end OMA.HD

open EuclideanGeometry Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H1 := by
  intro η hη S W0 W1 W2 W3 hW0 _ _ _ _ _ _ _ _ _ B' hB' hL
  have hB4 : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L h => (hL L h).1
  set deg : ℝ² → ℕ := fun p => (B'.filter (fun L => p ∈ L)).card with hdeg
  set W0' := W0.filter (fun p => (η / 2) * (S.card : ℝ) ≤ deg p) with hW0'
  set B'' := B'.filter (fun L => ∃ p ∈ W0', p ∈ L) with hB''
  have hone : ∀ L ∈ B', ∃ p ∈ W0, p ∈ L := fun L h => by
    have := (hL L h).2.1
    obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < (W0.filter (fun p => p ∈ L)).card)
    exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
  have hfil : ∀ p ∈ W0', B''.filter (fun L => p ∈ L) = B'.filter (fun L => p ∈ L) := by
    intro p hp; ext L
    simp only [mem_filter, hB'']
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, p, hp, h2⟩, h2⟩
  -- lines lost
  have hlost : (B'.filter (fun L => L ∉ B'')).card ≤ ((W0.filter (fun p => p ∉ W0')).biUnion
      (fun p => B'.filter (fun L => p ∈ L))).card := by
    refine card_le_card fun L hL' => ?_
    obtain ⟨hLB, hLn⟩ := mem_filter.1 hL'
    obtain ⟨p, hp, hpL⟩ := hone L hLB
    refine mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, fun hp' => hLn (mem_filter.2 ⟨hLB, p, hp', hpL⟩)⟩,
      mem_filter.2 ⟨hLB, hpL⟩⟩
  have hlostR : ((B'.filter (fun L => L ∉ B'')).card : ℝ) ≤ (S.card : ℝ) * ((η / 2) * S.card) := by
    have h1 := hlost.trans card_biUnion_le
    have h2 : (∑ p ∈ W0.filter (fun p => p ∉ W0'), ((B'.filter (fun L => p ∈ L)).card : ℝ)) ≤
        ∑ p ∈ W0.filter (fun p => p ∉ W0'), (η / 2) * (S.card : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      have : ¬ ((η / 2) * (S.card : ℝ) ≤ deg p) := fun h => hp2 (mem_filter.2 ⟨hp1, h⟩)
      push Not at this; exact this.le
    rw [sum_const, nsmul_eq_mul] at h2
    have h3 : ((W0.filter (fun p => p ∉ W0')).card : ℝ) ≤ S.card := by
      exact_mod_cast (card_le_card (filter_subset _ _)).trans (card_le_card hW0)
    have h1R : ((B'.filter (fun L => L ∉ B'')).card : ℝ) ≤
        ∑ p ∈ W0.filter (fun p => p ∉ W0'), ((B'.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (η / 2) * S.card)
    linarith
  have hsplit := card_filter_add_card_filter_not (s := B') (fun L => L ∈ B'')
  have hB''eq : B'.filter (fun L => L ∈ B'') = B'' := by
    ext L; simp only [mem_filter]; constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨(mem_filter.1 h).1, h⟩
  rw [hB''eq] at hsplit
  have hB''card : (η / 2) * (S.card : ℝ) ^ 2 ≤ B''.card := by
    have : (B'.card : ℝ) = B''.card + (B'.filter (fun L => L ∉ B'')).card := by
      rw [← hsplit]; push_cast; ring
    nlinarith
  refine ⟨W0', filter_subset _ _, B'', filter_subset _ _, ?_, hB''card, ?_, ?_⟩
  · -- many surviving points
    have hcov : B'' ⊆ W0'.biUnion (fun p => B''.filter (fun L => p ∈ L)) := fun L hL' => by
      obtain ⟨_, p, hp, hpL⟩ := mem_filter.1 hL'
      exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hL', hpL⟩⟩
    have h1 : (B''.card : ℝ) ≤ (W0'.card : ℝ) * S.card := by
      have := (card_le_card hcov).trans card_biUnion_le
      have h2 : ∑ p ∈ W0', (B''.filter (fun L => p ∈ L)).card ≤ ∑ _p ∈ W0', S.card :=
        sum_le_sum fun p _ => OMA.HD.deg_le (fun L h => hB4 L (mem_filter.1 h).1) p
      rw [sum_const, smul_eq_mul] at h2
      exact_mod_cast this.trans h2
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]; simp
    · have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hpos
      by_contra hlt
      push Not at hlt
      have := mul_lt_mul_of_pos_right hlt hSpos
      nlinarith
  · intro L hL'
    obtain ⟨hLB, p, hp, hpL⟩ := mem_filter.1 hL'
    have h1 := (hL L hLB).2.1
    have hsub : W0'.filter (fun q => q ∈ L) ⊆ W0.filter (fun q => q ∈ L) :=
      filter_subset_filter _ (filter_subset _ _)
    have h2 := card_le_card hsub
    have h3 : 0 < (W0'.filter (fun q => q ∈ L)).card := card_pos.2 ⟨p, mem_filter.2 ⟨hp, hpL⟩⟩
    omega
  · intro p hp
    rw [hfil p hp]
    exact (mem_filter.1 hp).2
