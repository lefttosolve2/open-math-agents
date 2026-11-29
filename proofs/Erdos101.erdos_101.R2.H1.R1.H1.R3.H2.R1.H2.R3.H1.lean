import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R3
-- Credit: @joffewilliam
-- Take the subfamily maximising (number of lines) - c |W| * (number of points of W it covers).

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3.H1 := by
  intro W A c hc
  set cov : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² :=
    fun B => W.filter (fun p => ∃ L ∈ B, p ∈ L) with hcov
  have hk : (0 : ℝ) ≤ c * (W.card : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
  obtain ⟨B, hB, hmax⟩ := A.powerset.exists_max_image
    (fun B => (B.card : ℝ) - c * (W.card : ℝ) * ((cov B).card : ℝ))
    ⟨∅, Finset.empty_mem_powerset A⟩
  have hBA : B ⊆ A := Finset.mem_powerset.1 hB
  refine ⟨B, hBA, ?_, ?_⟩
  · have h := hmax A (Finset.mem_powerset_self A)
    have h1: ((cov A).card : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ W)
    have h2 := mul_le_mul_of_nonneg_left h1 hk
    have h3 : (0 : ℝ) ≤ c * (W.card : ℝ) * ((cov B).card : ℝ) :=
      mul_nonneg hk (Nat.cast_nonneg _)
    have e : c * (W.card : ℝ) * (W.card : ℝ) = c * (W.card : ℝ) ^ 2 := by ring
    linarith
  · intro L hL p hp hpL
    by_contra hlt
    rw [not_le] at hlt
    set V := B.filter (fun M => p ∉ M) with hV
    have hsplit : (B.filter (fun M => p ∈ M)).card + V.card = B.card :=
      Finset.card_filter_add_card_filter_not _
    have hsplitR : ((B.filter (fun M => p ∈ M)).card : ℝ) + (V.card : ℝ) = (B.card : ℝ) := by
      exact_mod_cast hsplit
    have hpB : p ∈ cov B := Finset.mem_filter.2 ⟨hp, L, hL, hpL⟩
    have hsub : cov V ⊆ (cov B).erase p := by
      intro q hq
      obtain ⟨hqW, M, hM, hqM⟩ := Finset.mem_filter.1 hq
      obtain ⟨hMB, hpM⟩ := Finset.mem_filter.1 hM
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hqW, M, hMB, hqM⟩⟩
      rintro rfl
      exact hpM hqM
    have hcard : (cov V).card + 1 ≤ (cov B).card := by
      have h := Finset.card_le_card hsub
      have h' := Finset.card_erase_add_one hpB
      omega
    have hcardR : ((cov V).card : ℝ) + 1 ≤ ((cov B).card : ℝ) := by exact_mod_cast hcard
    have h4 := mul_le_mul_of_nonneg_left hcardR hk
    have h5 := hmax V (Finset.mem_powerset.2 ((Finset.filter_subset _ _).trans hBA))
    nlinarith
