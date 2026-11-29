import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R4
-- Credit: @diesimones
-- H1 := ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),     ∃ A' ⊆ A,       (A.card : ℝ) ≤ (A'.card : ℝ) + δ * (n : ℝ) * (S.card : ℝ) ∧       ∀ p ∈ S, (∃ L ∈ A', p ∈ L) → δ * (n : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4.H1 := by
  classical
  intro δ hδ n S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro A
  by_cases hgood : ∀ p ∈ S, (∃ L ∈ A, p ∈ L) → δ * (n : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
  · refine ⟨A, subset_rfl, ?_, hgood⟩
    have : 0 ≤ δ * (n : ℝ) * (S.card : ℝ) := by positivity
    linarith
  · push_neg at hgood
    obtain ⟨p, hp, _, hlt⟩ := hgood
    obtain ⟨A', hA', hcard, hprop⟩ := ih (S.erase p) (Finset.erase_ssubset hp)
      (A.filter (fun L => p ∉ L))
    refine ⟨A', hA'.trans (Finset.filter_subset _ _), ?_, ?_⟩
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
    · intro q hq hqL
      by_cases hqp : q = p
      · subst hqp
        obtain ⟨L, hL, hqL'⟩ := hqL
        have := hA' hL
        simp only [Finset.mem_filter] at this
        exact absurd hqL' this.2
      · exact hprop q (Finset.mem_erase.mpr ⟨hqp, hq⟩) hqL
