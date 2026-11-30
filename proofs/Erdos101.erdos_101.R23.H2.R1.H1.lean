import OMAReductions.R_Erdos101_erdos_101_R23_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R23.H2.R1.H1: pruning low-degree points keeps half of the rich lines.

/-!
Repeatedly delete a point of degree below `(η/2)|P|` together with the lines through it. Each
deletion removes fewer than `(η/2)|P|` lines and there are at most `|P|` deletions, so at least
`η|P|^2 - (η/2)|P|^2` lines survive. The induction is on the number of remaining points.
-/

open scoped Classical BigOperators Finset

namespace E101R23H2R1H1

theorem prune (η : ℝ) (hη : 0 < η) (P L : Finset (ℝ × ℝ))
    (hL : η * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ)) :
    ∀ n : ℕ, ∀ U A : Finset (ℝ × ℝ), U.card = n → U ⊆ P → A ⊆ L →
      (∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      (L.card : ℝ) - (η / 2) * (P.card : ℝ) * ((P.card : ℝ) - (U.card : ℝ)) ≤ (A.card : ℝ) →
      ∃ U A : Finset (ℝ × ℝ),
        U ⊆ P ∧ A ⊆ L ∧
        (η / 2) * (P.card : ℝ) ^ 2 ≤ (A.card : ℝ) ∧
        (∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
        (∀ p ∈ U, (η / 2) * (P.card : ℝ) ≤
          ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U A hn hUP hAL hA hcount
  by_cases hall : ∀ p ∈ U, (η / 2) * (P.card : ℝ) ≤
      ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ)
  · refine ⟨U, A, hUP, hAL, ?_, hA, hall⟩
    have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have hm : 0 ≤ (η / 2) * (P.card : ℝ) * (U.card : ℝ) := by positivity
    nlinarith
  · push Not at hall
    obtain ⟨p, hpU, hp⟩ := hall
    have hU'card : (U.erase p).card + 1 = U.card := Finset.card_erase_add_one hpU
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := A) (fun l : ℝ × ℝ => p.2 = l.1 * p.1 + l.2)
    refine ih (U.erase p).card (by omega) (U.erase p)
      (A.filter (fun l => ¬ (p.2 = l.1 * p.1 + l.2))) rfl
      ((Finset.erase_subset p U).trans hUP) ((Finset.filter_subset _ _).trans hAL) ?_ ?_
    · intro l hl
      rw [Finset.mem_filter] at hl
      have e : (U.erase p).filter (fun q => q.2 = l.1 * q.1 + l.2)
          = U.filter (fun q => q.2 = l.1 * q.1 + l.2) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hq⟩, h⟩; exact ⟨hq, h⟩
        · rintro ⟨hq, h⟩
          refine ⟨⟨?_, hq⟩, h⟩
          rintro rfl; exact hl.2 h
      rw [e]; exact hA l hl.1
    · have h1 : ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ)
          + ((A.filter (fun l => ¬ (p.2 = l.1 * p.1 + l.2))).card : ℝ) = A.card := by
        exact_mod_cast hsplit
      have h2 : ((U.erase p).card : ℝ) + 1 = U.card := by exact_mod_cast hU'card
      have h3 : (η / 2) * (P.card : ℝ) * (U.card : ℝ)
          = (η / 2) * (P.card : ℝ) * ((U.erase p).card : ℝ) + (η / 2) * (P.card : ℝ) := by
        rw [← h2]; ring
      nlinarith

end E101R23H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R23_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R23_H2_R1.H1
  intro η hη P L hL4 hL
  refine E101R23H2R1H1.prune η hη P L hL P.card P L rfl (le_refl _) (le_refl _) hL4 ?_
  simp
