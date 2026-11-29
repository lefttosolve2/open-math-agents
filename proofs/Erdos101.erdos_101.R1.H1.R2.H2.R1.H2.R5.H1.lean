import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5
-- Credit: @k-sandhu

namespace Erdos101R5H1

open EuclideanGeometry
open scoped Classical

private lemma line_eq_of_mem_linesWithPointsFor {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    L = affineSpan ℝ ({p, q} : Set ℝ²) := by
  rcases hL.1 with ⟨a, _, b, _, _, hEq⟩
  first | subst hEq | (have hEq' := hEq.symm; subst hEq')
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq).symm

end Erdos101R5H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H1
  intro η hη S W0 W1 W2 W3 hW0 hW1 _hW2 _hW3 hD01 _hD02 _hD03 _hD12 _hD13 _hD23 B' hB'card hB'
  let W0' : Finset ℝ² :=
    W0.filter (fun p => (η / 2) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ))
  let B'' : Finset (AffineSubspace ℝ ℝ²) :=
    B'.filter (fun L => ∃ p ∈ W0', p ∈ L)
  have hW0'_sub : W0' ⊆ W0 := Finset.filter_subset _ W0
  have hB''_sub : B'' ⊆ B' := Finset.filter_subset _ B'
  have hW0_uniq : ∀ L ∈ B', ∀ p₁ ∈ W0, p₁ ∈ L → ∀ p₂ ∈ W0, p₂ ∈ L → p₁ = p₂ := by
    intro L hL p₁ hp₁ h1L p₂ hp₂ h2L
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hB' L hL).2.1
    have h1 : p₁ ∈ ({q} : Finset ℝ²) := hq ▸ Finset.mem_filter.mpr ⟨hp₁, h1L⟩
    have h2 : p₂ ∈ ({q} : Finset ℝ²) := hq ▸ Finset.mem_filter.mpr ⟨hp₂, h2L⟩
    rw [Finset.mem_singleton] at h1 h2
    exact h1.trans h2.symm
  have hW0_exists : ∀ L ∈ B', ∃ p ∈ W0, p ∈ L := by
    intro L hL
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hB' L hL).2.1
    have hmem : q ∈ W0.filter (fun p => p ∈ L) := by
      rw [hq]
      exact Finset.mem_singleton_self q
    exact ⟨q, (Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩
  have hW1_exists : ∀ L ∈ B', ∃ q ∈ W1, q ∈ L := by
    intro L hL
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hB' L hL).2.2.1
    have hmem : q ∈ W1.filter (fun p => p ∈ L) := by
      rw [hq]
      exact Finset.mem_singleton_self q
    exact ⟨q, (Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩
  have hB''_card : (η / 2) * (S.card : ℝ) ^ 2 ≤ (B''.card : ℝ) := by
    have hdiff_sub : B' \ B'' ⊆ (W0 \ W0').biUnion (fun p => B'.filter (fun L => p ∈ L)) := by
      intro L hL
      rw [Finset.mem_sdiff] at hL
      obtain ⟨p, hpW0, hpL⟩ := hW0_exists L hL.1
      have hp_not : p ∉ W0' := fun hpW0' =>
        hL.2 (Finset.mem_filter.mpr ⟨hL.1, p, hpW0', hpL⟩)
      exact Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_sdiff.mpr ⟨hpW0, hp_not⟩, Finset.mem_filter.mpr ⟨hL.1, hpL⟩⟩
    have hdiff_nat : (B' \ B'').card ≤ ∑ p ∈ W0 \ W0', (B'.filter (fun L => p ∈ L)).card :=
      (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
    have hdiff_real :
        ((B' \ B'').card : ℝ) ≤ ∑ p ∈ W0 \ W0', ((B'.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast hdiff_nat
    have hsum_le :
        ∑ p ∈ W0 \ W0', ((B'.filter (fun L => p ∈ L)).card : ℝ) ≤
          ((W0 \ W0').card : ℝ) * ((η / 2) * (S.card : ℝ)) := by
      calc ∑ p ∈ W0 \ W0', ((B'.filter (fun L => p ∈ L)).card : ℝ)
          ≤ ∑ _p ∈ W0 \ W0', (η / 2) * (S.card : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            rw [Finset.mem_sdiff] at hp
            have hnot : ¬ ((η / 2) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) :=
              fun hle => hp.2 (Finset.mem_filter.mpr ⟨hp.1, hle⟩)
            linarith
        _ = ((W0 \ W0').card : ℝ) * ((η / 2) * (S.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_sdiff_le : ((W0 \ W0').card : ℝ) ≤ (S.card : ℝ) := by
      have hsub : W0 \ W0' ⊆ S := (Finset.sdiff_subset).trans hW0
      exact_mod_cast Finset.card_le_card hsub
    have hdiff_bound : ((B' \ B'').card : ℝ) ≤ (η / 2) * (S.card : ℝ) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (η / 2) * (S.card : ℝ) := by positivity
      calc ((B' \ B'').card : ℝ)
          ≤ ((W0 \ W0').card : ℝ) * ((η / 2) * (S.card : ℝ)) := hdiff_real.trans hsum_le
        _ ≤ (S.card : ℝ) * ((η / 2) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_sdiff_le hnn
        _ = (η / 2) * (S.card : ℝ) ^ 2 := by ring
    have hpart : ((B' \ B'').card : ℝ) + (B''.card : ℝ) = (B'.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hB''_sub
    linarith
  have hW0'_card : (η / 2) * (S.card : ℝ) ≤ (W0'.card : ℝ) := by
    by_cases hS0 : S.card = 0
    · rw [hS0]
      simp
    · have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
      have hB''_cov : B'' ⊆ W0'.biUnion (fun p => B''.filter (fun L => p ∈ L)) := by
        intro L hL
        obtain ⟨_, p, hpW0', hpL⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_biUnion.mpr ⟨p, hpW0', Finset.mem_filter.mpr ⟨hL, hpL⟩⟩
      have hdeg_le : ∀ p ∈ W0', (B''.filter (fun L => p ∈ L)).card ≤ S.card := by
        intro p hp
        have hpW0 : p ∈ W0 := hW0'_sub hp
        let pickQ : AffineSubspace ℝ ℝ² → ℝ² :=
          fun L => if h : ∃ q ∈ W1, q ∈ L then h.choose else 0
        have hmaps : Set.MapsTo pickQ ((B''.filter (fun L => p ∈ L)) : Set (AffineSubspace ℝ ℝ²))
            (W1 : Set ℝ²) := by
          intro L hL
          rw [Finset.mem_coe, Finset.mem_filter] at hL
          have hex : ∃ q ∈ W1, q ∈ L := hW1_exists L (hB''_sub hL.1)
          simp only [pickQ, dif_pos hex, Finset.mem_coe]
          exact hex.choose_spec.1
        have hinj : Set.InjOn pickQ ((B''.filter (fun L => p ∈ L)) : Set (AffineSubspace ℝ ℝ²)) := by
          intro L₁ hL₁ L₂ hL₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hL₁ hL₂
          have hex₁ : ∃ q ∈ W1, q ∈ L₁ := hW1_exists L₁ (hB''_sub hL₁.1)
          have hex₂ : ∃ q ∈ W1, q ∈ L₂ := hW1_exists L₂ (hB''_sub hL₂.1)
          simp only [pickQ, dif_pos hex₁, dif_pos hex₂] at heq
          set q := hex₁.choose
          have hqW1 : q ∈ W1 := hex₁.choose_spec.1
          have hqL₁ : q ∈ L₁ := hex₁.choose_spec.2
          have hqL₂ : q ∈ L₂ := heq ▸ hex₂.choose_spec.2
          have hpq : p ≠ q := fun h =>
            Finset.disjoint_left.mp hD01 hpW0 (h ▸ hqW1)
          have h1 := Erdos101R5H1.line_eq_of_mem_linesWithPointsFor
            (hB' L₁ (hB''_sub hL₁.1)).1 hL₁.2 hqL₁ hpq
          have h2 := Erdos101R5H1.line_eq_of_mem_linesWithPointsFor
            (hB' L₂ (hB''_sub hL₂.1)).1 hL₂.2 hqL₂ hpq
          exact h1.trans h2.symm
        calc (B''.filter (fun L => p ∈ L)).card
            ≤ W1.card := Finset.card_le_card_of_injOn pickQ hmaps hinj
          _ ≤ S.card := Finset.card_le_card hW1
      have hB''_nat : B''.card ≤ W0'.card * S.card := by
        calc B''.card
            ≤ ∑ p ∈ W0', (B''.filter (fun L => p ∈ L)).card :=
              (Finset.card_le_card hB''_cov).trans Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ W0', S.card := Finset.sum_le_sum hdeg_le
          _ = W0'.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
      have hB''_real : (B''.card : ℝ) ≤ (W0'.card : ℝ) * (S.card : ℝ) := by
        exact_mod_cast hB''_nat
      nlinarith
  refine ⟨W0', hW0'_sub, B'', hB''_sub, hW0'_card, hB''_card, ?_, ?_⟩
  · intro L hL
    obtain ⟨hLB', p₀, hp₀W0', hp₀L⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_eq_one]
    refine ⟨p₀, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hpW0', hpL⟩
      exact hW0_uniq L hLB' p (hW0'_sub hpW0') hpL p₀ (hW0'_sub hp₀W0') hp₀L
    · rintro rfl
      exact ⟨hp₀W0', hp₀L⟩
  · intro p hp
    have hfilt : B''.filter (fun L => p ∈ L) = B'.filter (fun L => p ∈ L) := by
      ext L
      simp only [B'', Finset.mem_filter]
      constructor
      · rintro ⟨⟨hLB', _⟩, hpL⟩
        exact ⟨hLB', hpL⟩
      · rintro ⟨hLB', hpL⟩
        exact ⟨⟨hLB', p, hp, hpL⟩, hpL⟩
    rw [hfilt]
    exact (Finset.mem_filter.mp hp).2
