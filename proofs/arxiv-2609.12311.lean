import OMAStatements.S_arxiv_2609_12311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12311.main := by
  intro E V _ _ R coord coord_inj inverted add_mem smul_mem signs W _ _ A totalDegree ground shift cutoff
    nice inhabitedCutoff v hv hnv
  obtain ⟨r, hr, rfl⟩ := hv
  obtain ⟨s, hs, hsv⟩ := hnv
  have hw : r + s ∈ R := add_mem hr hs
  have hAw : A (r + s) = 0 := by rw [map_add, hsv, add_neg_cancel]
  have hw0 : r + s = 0 := by
    obtain ⟨s0, hs0R, hs0c⟩ := inhabitedCutoff
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 nice
    by_contra hne
    have hpos : 0 < ‖r + s‖ := norm_pos_iff.2 hne
    set t : ℝ := (C + ‖s0‖ + 1) / ‖r + s‖ with ht_def
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC s0 ⟨hs0R, hs0c⟩)
    have ht : 0 ≤ t := by positivity
    have hmem : s0 + t • (r + s) ∈ {s : V | s - ground ∈ R ∧ totalDegree (A s) + shift ≤ cutoff} := by
      refine ⟨?_, ?_⟩
      · have : s0 + t • (r + s) - ground = (s0 - ground) + t • (r + s) := by abel
        rw [this]
        exact add_mem hs0R (smul_mem t ht hw)
      · rw [map_add, map_smul, hAw, smul_zero, add_zero]
        exact hs0c
    have h1 := hC _ hmem
    have h2 : ‖t • (r + s)‖ = C + ‖s0‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht, ht_def, div_mul_cancel₀ _ hpos.ne']
    have h3 : ‖t • (r + s)‖ ≤ ‖s0 + t • (r + s)‖ + ‖s0‖ := by
      have := norm_sub_le (s0 + t • (r + s)) s0
      simpa using this
    linarith
  have hsr : s = -r := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hw0
  subst hsr
  have hc : coord r = 0 := by
    funext e
    have h1 := signs r hr e
    have h2 := signs (-r) hs e
    rw [map_neg] at h2
    simp only [Pi.neg_apply] at h2
    split_ifs at h1 h2 <;> simp only [Pi.zero_apply] <;> linarith
  have : r = 0 := coord_inj (by rw [hc, map_zero])
  rw [this, map_zero]
