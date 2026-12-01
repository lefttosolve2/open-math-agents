import OMAReductions.R_Erdos826_erdos_826_R2
import Mathlib

-- READY step Erdos826.erdos_826.R2.H1 | PR 114927 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos826_erdos_826_R2.H1 := by
  rintro ⟨C, hC, hS⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  exact Set.Infinite.mono (fun n hn k hk => by exact_mod_cast hn k hk) hS
