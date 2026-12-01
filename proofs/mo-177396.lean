import OMAStatements.S_mo_177396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_177396.main := by
  intro z
  constructor
  · rintro ⟨C, hC⟩
    by_contra! hz
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hz
    exact (not_lt_of_ge (by simpa only [norm_pow] using hC n)) hn
  · intro hz
    refine ⟨1, fun n => ?_⟩
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz