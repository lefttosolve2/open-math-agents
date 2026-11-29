import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R2
-- Credit: @diesimones
-- H1 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (d : ℝ), 0 ≤ d →     ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ C.card ∧       ∀ p ∈ S, 0 < (C.filter (fun L => p ∈ L)).card →         d ≤ ((C.filter (fun L => p ∈ L)).card : ℝ)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2.H1 := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro A d hd
  by_cases hgood : ∀ p ∈ S, 0 < (A.filter (fun L => p ∈ L)).card →
      d ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
  · refine ⟨A, subset_rfl, ?_, hgood⟩
    have : 0 ≤ d * (S.card : ℝ) := by positivity
    linarith
  · push_neg at hgood
    obtain ⟨p, hp, _, hlt⟩ := hgood
    obtain ⟨C, hC, hcard, hprop⟩ := ih (S.erase p) (Finset.erase_ssubset hp)
      (A.filter (fun L => p ∉ L)) d hd
    refine ⟨C, hC.trans (Finset.filter_subset _ _), ?_, ?_⟩
    · have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun L => p ∈ L)
      have hS : ((S.erase p).card : ℝ) = (S.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hp]
        have : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
        push_cast [this]
        ring
      have hsplit' : (A.card : ℝ) = ((A.filter (fun L => p ∈ L)).card : ℝ) +
          ((A.filter (fun L => p ∉ L)).card : ℝ) := by
        exact_mod_cast hsplit.symm
      rw [hS] at hcard
      nlinarith
    · intro q hq hqpos
      by_cases hqp : q = p
      · subst hqp
        obtain ⟨L, hL⟩ := Finset.card_pos.mp hqpos
        rw [Finset.mem_filter] at hL
        have := hC hL.1
        simp only [Finset.mem_filter] at this
        exact absurd hL.2 this.2
      · exact hprop q (Finset.mem_erase.mpr ⟨hqp, hq⟩) hqpos

