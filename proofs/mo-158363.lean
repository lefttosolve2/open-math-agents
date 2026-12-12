import OMAStatements.S_mo_158363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_158363.main := by
  intro R M _ _ _ hf P Q hP hproj hc
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hproj
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hsp : s ⟨p, hpP⟩ ≠ 0 := by
    intro h
    have := congrArg (fun f => f ⟨p, hpP⟩) hs
    simp [h] at this
    exact hp0 (by simpa using congrArg Subtype.val this.symm)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hsp
  have := congrArg (fun f => f (⟨p, hpP⟩ : P).1) (hf ((Finsupp.lapply i).comp (s.comp (Submodule.linearProjOfIsCompl P Q hc))))
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.zero_apply] at this
  have e : (Submodule.linearProjOfIsCompl P Q hc) p = ⟨p, hpP⟩ :=
    Submodule.linearProjOfIsCompl_apply_left hc ⟨p, hpP⟩
  rw [e] at this
  exact hi (by simpa using this)
