import OMAStatements.S_mo_479648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479648.main := by
  refine ⟨?_, ?_⟩
  · intro W _ V hV
    constructor
    · intro h w
      by_cases hw : V w
      · exact Or.inl hw
      · exact Or.inr fun v hv hVv => hw ((h w v hv).mpr hVv)
    · intro h u v huv
      refine ⟨hV u v huv, fun hv => ?_⟩
      rcases h u with hu | hu
      · exact hu
      · exact absurd hv (hu v huv)
  · refine ⟨Bool, inferInstance, fun b => b = true, ?_, false, ?_⟩
    · intro u v huv hu
      subst hu
      exact top_le_iff.mp huv
    · rintro (h | h)
      · exact Bool.false_ne_true h
      · exact h true (by decide) rfl
