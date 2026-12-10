import OMAStatements.S_arxiv_2609_12311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12311.main := by
  intro E V _ _ R coord coord_inj inverted add_mem smul_mem signs W _ _ A totalDegree ground
    shift cutoff nice inh v hv hnv
  obtain ⟨r1, hr1, rfl⟩ := hv
  obtain ⟨r2, hr2, hr2v⟩ := hnv
  obtain ⟨s0, hs0R, hs0c⟩ := inh
  have hsum : r1 + r2 ∈ R := add_mem hr1 hr2
  have hA : A (r1 + r2) = 0 := by rw [map_add, hr2v, add_neg_cancel]
  -- the whole ray `s0 + t (r1 + r2)` lies in the bounded set
  have hray : ∀ t : ℝ, 0 ≤ t → s0 + t • (r1 + r2) ∈
      {s : V | s - ground ∈ R ∧ totalDegree (A s) + shift ≤ cutoff} := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have : s0 + t • (r1 + r2) - ground = (s0 - ground) + t • (r1 + r2) := by abel
      rw [this]
      exact add_mem hs0R (smul_mem t ht hsum)
    · rw [map_add, map_smul, hA, smul_zero, add_zero]
      exact hs0c
  have hzero : r1 + r2 = 0 := by
    by_contra hne
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp nice
    have hpos : 0 < ‖r1 + r2‖ := norm_pos_iff.mpr hne
    set t : ℝ := (C + ‖s0‖ + 1) / ‖r1 + r2‖ with ht
    have ht0 : 0 ≤ t := by
      have := (norm_nonneg s0)
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (hray 0 le_rfl))
      positivity
    have h1 := hC _ (hray t ht0)
    have h2 : ‖t • (r1 + r2)‖ ≤ ‖s0 + t • (r1 + r2)‖ + ‖s0‖ := by
      have := norm_sub_le (s0 + t • (r1 + r2)) s0
      simpa [add_sub_cancel_left] using this
    rw [norm_smul, Real.norm_of_nonneg ht0, ht, div_mul_cancel₀ _ hpos.ne'] at h2
    linarith
  have hr2' : r2 = -r1 := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hzero
  have hc : coord r1 = 0 := by
    funext e
    have h1 := signs r1 hr1 e
    have h2 := signs r2 hr2 e
    rw [hr2', map_neg, Pi.neg_apply] at h2
    show coord r1 e = 0
    split_ifs at h1 h2 <;> linarith
  have : r1 = 0 := coord_inj (by rw [hc, map_zero])
  rw [this, map_zero]
