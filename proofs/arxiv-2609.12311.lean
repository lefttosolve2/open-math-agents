import OMAStatements.S_arxiv_2609_12311
import Mathlib.Analysis.Normed.Group.Bounded

open OMA.S_arxiv_2609_12311

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12311.main := by
  intro E V _ _ R coord coord_inj inverted add_mem smul_mem signs W _ _ A totalDegree ground shift
    cutoff nice inh
  rintro v ⟨r, hr, rfl⟩ ⟨s, hs, hsv⟩
  have hu : A (r + s) = 0 := by rw [map_add, hsv]; abel
  obtain ⟨s0, hs0R, hs0d⟩ := inh
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp nice
  have hs0C : ‖s0‖ ≤ C := hC s0 ⟨hs0R, hs0d⟩
  have hmem : ∀ t : ℝ, 0 ≤ t → ‖s0 + t • (r + s)‖ ≤ C := by
    intro t ht
    apply hC
    refine ⟨?_, ?_⟩
    · have he : s0 + t • (r + s) - ground = (s0 - ground) + t • (r + s) := by abel
      rw [he]
      exact add_mem hs0R (smul_mem t ht (add_mem hr hs))
    · rw [map_add, map_smul, hu, smul_zero, add_zero]
      exact hs0d
  have hu0 : r + s = 0 := by
    by_contra hne
    have hpos : 0 < ‖r + s‖ := norm_pos_iff.mpr hne
    have ht0 : 0 ≤ (C + ‖s0‖ + 1) / ‖r + s‖ :=
      div_nonneg (by linarith [norm_nonneg s0]) hpos.le
    have h1 := hmem _ ht0
    have h2 : ‖((C + ‖s0‖ + 1) / ‖r + s‖) • (r + s)‖ = C + ‖s0‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hpos.ne']
    have h3 := norm_sub_le (s0 + ((C + ‖s0‖ + 1) / ‖r + s‖) • (r + s)) s0
    rw [add_sub_cancel_left, h2] at h3
    linarith
  have hs' : s = -r := by
    calc s = (r + s) - r := by abel
      _ = -r := by rw [hu0, zero_sub]
  have hr0 : r = 0 := by
    apply coord_inj
    rw [map_zero]
    funext e
    have h1 := signs r hr e
    have h2 := signs s hs e
    rw [hs', map_neg] at h2
    simp only [Pi.zero_apply]
    by_cases h : inverted e = true
    · simp only [h, if_true, Pi.neg_apply] at h1 h2
      linarith
    · simp only [h, Pi.neg_apply] at h1 h2
      simp at h1 h2
      linarith
  rw [hr0, map_zero]
