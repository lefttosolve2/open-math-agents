import OMAStatements.S_mo_290345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290345.main := by
  intro n hn
  refine ⟨fun z => ∏ i, z i, by fun_prop, ⟨0, 1, ?_⟩, fun r hr => ?_⟩
  · simp only [Pi.zero_apply, Pi.one_apply, Finset.prod_const_one]
    rw [Finset.prod_eq_zero (i := ⟨0, hn⟩) (Finset.mem_univ _) rfl]
    exact zero_ne_one
  · ext z
    refine ⟨fun h => h.1, fun hz => ⟨hz, fun w hw => ?_⟩⟩
    rw [norm_prod, norm_prod]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => (hw i).trans (hz i).ge)
