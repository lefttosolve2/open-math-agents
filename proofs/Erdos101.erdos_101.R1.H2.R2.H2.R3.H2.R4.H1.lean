import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R4

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R4
-- Credit: @joffewilliam
-- Delete a point of low degree together with its lines and induct on the point set: each
-- deletion removes fewer than δ n lines, and there are at most |S| deletions.

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R4.H1 := by
  intro δ _ n S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro A
    by_cases hgood : ∀ p ∈ S, (∃ L ∈ A, p ∈ L) →
        δ * (n : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
    · refine ⟨A, Finset.Subset.refl A, ?_, hgood⟩
      have : 0 ≤ δ * (n : ℝ) * (S.card : ℝ) := by positivity
      linarith
    · obtain ⟨p, hp⟩ := not_forall.1 hgood
      obtain ⟨hpS, hp⟩ := Classical.not_imp.1 hp
      obtain ⟨_, hlow⟩ := Classical.not_imp.1 hp
      have hlow' : ((A.filter (fun L => p ∈ L)).card : ℝ) < δ * (n : ℝ) := not_le.1 hlow
      obtain ⟨A', hsub, hloss, hdeg⟩ :=
        ih (S.erase p) (Finset.erase_ssubset hpS) (A.filter (fun L => p ∉ L))
      refine ⟨A', hsub.trans (Finset.filter_subset _ _), ?_, ?_⟩
      · have hsplit : (A.filter (fun L => p ∈ L)).card + (A.filter (fun L => p ∉ L)).card
            = A.card := Finset.card_filter_add_card_filter_not _
        have hsplit' : ((A.filter (fun L => p ∈ L)).card : ℝ)
            + ((A.filter (fun L => p ∉ L)).card : ℝ) = (A.card : ℝ) := by
          exact_mod_cast hsplit
        have hS : ((S.erase p).card : ℝ) + 1 = (S.card : ℝ) := by
          exact_mod_cast Finset.card_erase_add_one hpS
        have e : δ * (n : ℝ) * (S.card : ℝ)
            = δ * (n : ℝ) * ((S.erase p).card : ℝ) + δ * (n : ℝ) := by
          rw [← hS]
          ring
        linarith
      · intro q hq hact
        by_cases hqp : q = p
        · obtain ⟨L, hL, hqL⟩ := hact
          exact absurd (hqp ▸ hqL) (Finset.mem_filter.1 (hsub hL)).2
        · exact hdeg q (Finset.mem_erase.2 ⟨hqp, hq⟩) hact
