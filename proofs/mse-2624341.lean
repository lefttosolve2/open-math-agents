import OMAStatements.S_mse_2624341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2624341.main := by
  have e : {p : ℝ × ℝ | p.1 * p.2 = 1 ∧ 0 < p.1} = {p : ℝ × ℝ | p.1 * p.2 = 1} ∩ {p : ℝ × ℝ | 0 ≤ p.1} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.le⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, lt_of_le_of_ne h2 ?_⟩
      intro h
      rw [← h, zero_mul] at h1
      exact zero_ne_one h1
  rw [e]
  exact (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter (isClosed_le continuous_const continuous_fst)
