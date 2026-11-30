import OMAStatements.S_arxiv_2403_11242
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_11242.main := by
  intro εinf ωp ω₀ hε hp _
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, OMA.S_arxiv_2403_11242.losslessPermittivity]
  have hp2 : 0 < ωp ^ 2 := by positivity
  constructor
  · rintro ⟨hω, hne, h⟩
    have hd : ω₀ ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hne
    have h1 : 1 + ωp ^ 2 / (ω₀ ^ 2 - ω ^ 2) = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hε.ne'
      · exact h
    have h2 : ω₀ ^ 2 - ω ^ 2 + ωp ^ 2 = 0 := by
      field_simp at h1
      linarith
    have h3 : ω ^ 2 = ωp ^ 2 + ω₀ ^ 2 := by linarith
    rw [← h3, Real.sqrt_sq hω.le]
  · rintro rfl
    have hS : 0 ≤ ωp ^ 2 + ω₀ ^ 2 := by positivity
    have hsq : Real.sqrt (ωp ^ 2 + ω₀ ^ 2) ^ 2 = ωp ^ 2 + ω₀ ^ 2 := Real.sq_sqrt hS
    have hdiff : ω₀ ^ 2 - Real.sqrt (ωp ^ 2 + ω₀ ^ 2) ^ 2 = -ωp ^ 2 := by rw [hsq]; ring
    refine ⟨Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
    · intro h
      linarith
    · rw [hdiff, div_neg, div_self hp2.ne']
      ring
