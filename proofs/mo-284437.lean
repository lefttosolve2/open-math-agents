import OMAStatements.S_mo_284437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284437.main := by
  refine ⟨Empty, fun a b => a * b, fun p _ _ => p.elim, id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb
      exact ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
    · grind
    · intro a ha b hb c hc d hd hac hbd
      exact mul_le_mul hac hbd hb.1 hc.1
    · grind
    · simp
  · exact (continuous_fst.mul continuous_snd).continuousOn
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp
  · intro u
    exact (u 0).elim
  · exact ⟨1 / 2, by norm_num, by norm_num, fun p => p.elim⟩
  · simp
