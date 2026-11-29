import OMAStatements.S_mo_177396
import Mathlib

open OMA.S_mo_177396

theorem OMA.solution : type_of% @OMA.S_mo_177396.main := by
  intro z
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    push_neg at h
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually_gt_atTop C).exists
    have := hC n
    rw [norm_pow] at this
    linarith
  · intro h
    exact ⟨1, fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h⟩
