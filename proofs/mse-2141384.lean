import OMAStatements.S_mse_2141384
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2141384.main := by
  intro V _ _ _ T hT
  refine ⟨fun hinj => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    apply hinj
    apply hinj
    apply hinj
    rw [hT v]
    simp
  · intro v a b c hv h
    have e1 := congrArg (fun w => T (T w)) h
    simp only [map_add, map_smul, hT, smul_zero, add_zero, map_zero] at e1
    have ha : a = 0 := (smul_eq_zero.mp e1).resolve_right hv
    subst ha
    have e2 := congrArg T h
    simp only [map_add, map_smul, hT, zero_smul, zero_add, smul_zero, add_zero, map_zero] at e2
    have hb : b = 0 := (smul_eq_zero.mp e2).resolve_right hv
    subst hb
    simp only [zero_smul, zero_add] at h
    exact ⟨rfl, rfl, (smul_eq_zero.mp h).resolve_right hv⟩
