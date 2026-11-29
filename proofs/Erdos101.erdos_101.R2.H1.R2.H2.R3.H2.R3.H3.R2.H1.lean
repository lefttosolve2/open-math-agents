import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2.H1 := by
  intro S A d hd
  suffices ∀ n : ℕ, ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      S.card = n →
      ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ (C.card : ℝ) ∧
        ∀ p ∈ S, 0 < (C.filter (fun L => p ∈ L)).card →
          d ≤ ((C.filter (fun L => p ∈ L)).card : ℝ) by
    exact this S.card S A rfl
  intro n
  induction n with
  | zero =>
    intro S A hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    exact ⟨A, Finset.Subset.refl _, by simp, by simp⟩
  | succ n ih =>
    intro S A hS
    by_cases hbad : ∃ p ∈ S, 0 < (A.filter (fun L => p ∈ L)).card ∧
        ((A.filter (fun L => p ∈ L)).card : ℝ) < d
    · obtain ⟨p, hpS, _, hlt⟩ := hbad
      let S' := S.erase p
      let A' := A.filter (fun L => p ∉ L)
      have hS' : S'.card = n := by rw [Finset.card_erase_of_mem hpS, hS]; omega
      obtain ⟨C, hCA', hCcard, hCdeg⟩ := ih S' A' hS'
      refine ⟨C, hCA'.trans (Finset.filter_subset _ _), ?_, ?_⟩
      · have hpart : A.card = A'.card + (A.filter (fun L => p ∈ L)).card := by
          have := Finset.card_filter_add_card_filter_not (s := A) (p := fun L => p ∈ L)
          dsimp [A']
          omega
        have hpartR : (A.card : ℝ) = (A'.card : ℝ) + ((A.filter (fun L => p ∈ L)).card : ℝ) := by
          exact_mod_cast hpart
        have hSR : (S.card : ℝ) = (S'.card : ℝ) + 1 := by
          rw [hS, hS']; push_cast; ring
        rw [hSR]; linarith
      · intro q hqS hqpos
        by_cases hqp : q = p
        · subst hqp
          exfalso
          rcases Finset.card_pos.mp hqpos with ⟨L, hL⟩
          obtain ⟨hLC, hqL⟩ := Finset.mem_filter.mp hL
          exact (Finset.mem_filter.mp (hCA' hLC)).2 hqL
        · exact hCdeg q (Finset.mem_erase.mpr ⟨hqp, hqS⟩) hqpos
    · push_neg at hbad
      refine ⟨A, Finset.Subset.refl _, ?_, fun p hp hpos => hbad p hp hpos⟩
      have : 0 ≤ d * (S.card : ℝ) := mul_nonneg hd (Nat.cast_nonneg _)
      linarith
