import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3_H2_R1
import Mathlib
namespace OMAProof91904H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3_H2_R1.H1 := by
  intro V
  classical
  induction V using Finset.strongInduction with
  | H V ih =>
  intro E k n hsupp hdeg
  rcases V.eq_empty_or_nonempty with hV | hV
  · have hE : E = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro L hL
      obtain ⟨p, hp, -⟩ := hsupp L hL
      rw [hV] at hp
      exact Finset.notMem_empty p hp
    simp [hE]
  · obtain ⟨p, hpV, hp⟩ := hdeg V (subset_refl V) hV E (subset_refl E) (fun L _ q hq _ => hq)
    let E' := E.filter (fun L => p ∉ L)
    have hlt : V.erase p ⊂ V := Finset.erase_ssubset hpV
    have hsupp' : ∀ L ∈ E', ∃ q ∈ V.erase p, q ∈ L := by
      intro L hL
      obtain ⟨hLE, hpL⟩ := Finset.mem_filter.mp hL
      obtain ⟨q, hq, hqL⟩ := hsupp L hLE
      exact ⟨q, Finset.mem_erase.mpr ⟨fun h => hpL (h ▸ hqL), hq⟩, hqL⟩
    have hdeg' : ∀ W ⊆ V.erase p, W.Nonempty →
        ∀ F ⊆ E', (∀ L ∈ F, ∀ q ∈ V.erase p, q ∈ L → q ∈ W) →
        ∃ q ∈ W, k * (F.filter (fun L => q ∈ L)).card ≤ n := by
      intro W hW hWne F hF hFW
      refine hdeg W (hW.trans (Finset.erase_subset p V)) hWne F
        (hF.trans (Finset.filter_subset _ _)) ?_
      intro L hL q hq hqL
      have hpL : p ∉ L := (Finset.mem_filter.mp (hF hL)).2
      exact hFW L hL q (Finset.mem_erase.mpr ⟨fun h => hpL (h ▸ hqL), hq⟩) hqL
    have hrec := ih (V.erase p) hlt E' k n hsupp' hdeg'
    have hsplit := Finset.card_filter_add_card_filter_not (s := E) (fun L => p ∈ L)
    have hcV := Finset.card_erase_add_one hpV
    have : k * E.card = k * (E.filter (fun L => p ∈ L)).card + k * E'.card := by
      rw [← hsplit, mul_add]
    rw [this]
    calc k * (E.filter (fun L => p ∈ L)).card + k * E'.card ≤ n + (V.erase p).card * n :=
          Nat.add_le_add hp hrec
      _ = V.card * n := by rw [← hcV]; ring

end OMAProof91904H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3_H2_R1.H1 := OMAProof91904H1.main
