import OMAStatements.S_mo_185646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185646.main := by
  classical
  intro K _ d n f s t
  constructor
  · rintro ⟨hst, hf⟩
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
      by_contra h
      push Not at h
      exact hst (funext h)
    have hne : s i - t i ≠ 0 := sub_ne_zero.2 hi
    refine ⟨fun k => if k = i then (s i - t i)⁻¹ else 0, hf, ?_⟩
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp [hne]
  · rintro ⟨u, hf, hu⟩
    refine ⟨fun h => ?_, hf⟩
    subst h
    simp at hu
