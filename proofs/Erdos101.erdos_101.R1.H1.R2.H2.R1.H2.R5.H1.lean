import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H1
-- Credit: @Lexovian

private lemma line_eq_of_mem_pair {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    L = line[ℝ, a, b] := by
  obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := hL
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab).symm

open Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H1 := by
  intro η hη S W0 W1 W2 W3 hW0S hW1S _ _ h01 _ _ _ _ _ B' hB'_card hB'
  let deg : EuclideanSpace ℝ (Fin 2) → ℕ := fun p => (B'.filter (fun L => p ∈ L)).card
  let W0' : Finset (EuclideanSpace ℝ (Fin 2)) :=
    W0.filter (fun p => (η / 2) * (S.card : ℝ) ≤ (deg p : ℝ))
  let B'' : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
    B'.filter (fun L => ∃ p ∈ W0', p ∈ L)
  have hW0'_sub : W0' ⊆ W0 := Finset.filter_subset _ _
  have hB''_sub : B'' ⊆ B' := Finset.filter_subset _ _
  have h_uniq : ∀ L ∈ B'', (W0'.filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    have hLB' := (Finset.mem_filter.mp hL).1
    obtain ⟨p₀, hp₀W0', hp₀L⟩ := (Finset.mem_filter.mp hL).2
    have hpos : 1 ≤ (W0'.filter (fun p => p ∈ L)).card :=
      Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀W0', hp₀L⟩⟩
    have hle : (W0'.filter (fun p => p ∈ L)).card ≤ (W0.filter (fun p => p ∈ L)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hW0'_sub)
    have heq1 := (hB' L hLB').2.1
    omega
  have h_pdeg_eq : ∀ p ∈ W0', B''.filter (fun L => p ∈ L) = B'.filter (fun L => p ∈ L) := by
    intro p hp
    ext L
    simp only [B'', Finset.mem_filter]
    constructor
    · rintro ⟨⟨hLB', _⟩, hpL⟩
      exact ⟨hLB', hpL⟩
    · rintro ⟨hLB', hpL⟩
      exact ⟨⟨hLB', ⟨p, hp, hpL⟩⟩, hpL⟩
  have h_min_deg : ∀ p ∈ W0', (η / 2) * (S.card : ℝ) ≤ ((B''.filter (fun L => p ∈ L)).card : ℝ) := by
    intro p hp
    rw [h_pdeg_eq p hp]
    exact (Finset.mem_filter.mp hp).2
  have h_bad_sub : B' \ B'' ⊆ (W0 \ W0').biUnion (fun p => B'.filter (fun L => p ∈ L)) := by
    intro L hL
    rw [Finset.mem_sdiff] at hL
    have hLB' := hL.1
    have hnot : ¬ ∃ p ∈ W0', p ∈ L := fun hex => hL.2 (Finset.mem_filter.mpr ⟨hLB', hex⟩)
    have hc1 := (hB' L hLB').2.1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (W0.filter (fun p => p ∈ L)).card)
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_sdiff.mpr ⟨hp.1, ?_⟩, Finset.mem_filter.mpr ⟨hLB', hp.2⟩⟩
    intro hpW0'
    exact hnot ⟨p, hpW0', hp.2⟩
  have h_bad_card : ((B' \ B'').card : ℝ) ≤ (η / 2) * (S.card : ℝ) ^ 2 := by
    have h1 : (B' \ B'').card ≤ ∑ p ∈ W0 \ W0', deg p :=
      (Finset.card_le_card h_bad_sub).trans Finset.card_biUnion_le
    have h1R : ((B' \ B'').card : ℝ) ≤ ∑ p ∈ W0 \ W0', (deg p : ℝ) := by exact_mod_cast h1
    have h2R : ∑ p ∈ W0 \ W0', (deg p : ℝ) ≤ ∑ _p ∈ W0 \ W0', (η / 2) * (S.card : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hnot : ¬ (η / 2) * (S.card : ℝ) ≤ (deg p : ℝ) :=
        fun hge => hp.2 (Finset.mem_filter.mpr ⟨hp.1, hge⟩)
      linarith
    have h3R : ∑ _p ∈ W0 \ W0', (η / 2) * (S.card : ℝ) = ((W0 \ W0').card : ℝ) * ((η / 2) * (S.card : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hW_le_S : (W0 \ W0').card ≤ S.card :=
      Finset.card_le_card (Finset.sdiff_subset.trans hW0S)
    have hW_le_SR : ((W0 \ W0').card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hW_le_S
    have hnonneg : 0 ≤ (η / 2) * (S.card : ℝ) := by positivity
    nlinarith
  have hB''_card : (η / 2) * (S.card : ℝ) ^ 2 ≤ (B''.card : ℝ) := by
    have hsplit : B'.card ≤ B''.card + (B' \ B'').card := by
      have hu : B' ⊆ B'' ∪ (B' \ B'') := by
        intro L hL
        by_cases h : L ∈ B''
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hL, h⟩)
      exact (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have hsplitR : (B'.card : ℝ) ≤ (B''.card : ℝ) + ((B' \ B'').card : ℝ) := by exact_mod_cast hsplit
    linarith
  have h_deg_ub : ∀ p ∈ W0', deg p ≤ S.card := by
    intro p hp
    have hpW0 : p ∈ W0 := hW0'_sub hp
    have hex : ∀ L, L ∈ B'.filter (fun L => p ∈ L) → ∃ q ∈ W1, q ∈ L := by
      intro L hL
      have hLB' := (Finset.mem_filter.mp hL).1
      have hc1 := (hB' L hLB').2.2.1
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (W1.filter (fun q => q ∈ L)).card)
      exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
    let f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun L => if h : L ∈ B'.filter (fun L => p ∈ L) then Classical.choose (hex L h) else p
    have hf_maps : ∀ L ∈ B'.filter (fun L => p ∈ L), f L ∈ W1 := by
      intro L hL
      simp only [f, dif_pos hL]
      exact (Classical.choose_spec (hex L hL)).1
    have hf_inj : Set.InjOn f (B'.filter (fun L => p ∈ L) : Set _) := by
      intro L₁ hL₁ L₂ hL₂ hfeq
      rw [Finset.mem_coe] at hL₁ hL₂
      have hspec₁ := Classical.choose_spec (hex L₁ hL₁)
      have hspec₂ := Classical.choose_spec (hex L₂ hL₂)
      have hqeq : Classical.choose (hex L₁ hL₁) = Classical.choose (hex L₂ hL₂) := by
        dsimp only [f] at hfeq
        rw [dif_pos hL₁, dif_pos hL₂] at hfeq
        exact hfeq
      have hpne : p ≠ Classical.choose (hex L₁ hL₁) := by
        intro heq
        exact Finset.disjoint_left.mp h01 hpW0 (heq ▸ hspec₁.1)
      have heq1 := line_eq_of_mem_pair (hB' L₁ (Finset.mem_filter.mp hL₁).1).1
        (Finset.mem_filter.mp hL₁).2 hspec₁.2 hpne
      have heq2 := line_eq_of_mem_pair (hB' L₂ (Finset.mem_filter.mp hL₂).1).1
        (Finset.mem_filter.mp hL₂).2 (hqeq ▸ hspec₂.2) hpne
      exact heq1.trans heq2.symm
    have hleW1 : deg p ≤ W1.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
    exact hleW1.trans (Finset.card_le_card hW1S)
  have hW0'_card : (η / 2) * (S.card : ℝ) ≤ (W0'.card : ℝ) := by
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
      have hsub2 : B'' ⊆ W0'.biUnion (fun p => B'.filter (fun L => p ∈ L)) := by
        intro L hL
        obtain ⟨hLB', p, hpW0', hpL⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_biUnion.mpr ⟨p, hpW0', Finset.mem_filter.mpr ⟨hLB', hpL⟩⟩
      have h1 : B''.card ≤ ∑ p ∈ W0', deg p :=
        (Finset.card_le_card hsub2).trans Finset.card_biUnion_le
      have h2 : ∑ p ∈ W0', deg p ≤ ∑ _p ∈ W0', S.card := Finset.sum_le_sum h_deg_ub
      have h3 : B''.card ≤ W0'.card * S.card := by
        simpa [Finset.sum_const, smul_eq_mul] using h1.trans h2
      have h3R : (B''.card : ℝ) ≤ (W0'.card : ℝ) * (S.card : ℝ) := by exact_mod_cast h3
      nlinarith
  refine ⟨W0', hW0'_sub, B'', hB''_sub, ?_, ?_, ?_, ?_⟩
  · convert hW0'_card
  · convert hB''_card
  · intro L hL
    convert h_uniq L hL
  · intro p hp
    convert h_min_deg p hp
