import OMAStatements.S_mo_300271
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_300271.main := by
  intro n d hn hd
  refine ⟨⊥, OMA.S_mo_300271.representatives n d, le_rfl, ?_, ?_, ?_⟩
  · rintro A ⟨r, s, t, rfl, hr, hrt, hp, -⟩
    refine ⟨?_, hp⟩
    simp [OMA.S_mo_300271.triangle, Matrix.det_fin_two, hrt]
  · intro A hA g hg
    rw [Subgroup.mem_bot] at hg
    subst hg
    simpa using hA
  · intro A hA
    refine ⟨A, ⟨hA, 1, Subgroup.one_mem _, by simp⟩, ?_⟩
    rintro R ⟨-, g, hg, rfl⟩
    rw [Subgroup.mem_bot] at hg
    subst hg
    simp
