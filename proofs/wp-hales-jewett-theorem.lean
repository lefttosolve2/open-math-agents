import OMAStatements.S_wp_hales_jewett_theorem

open Combinatorics

theorem OMA.solution : type_of% @OMA.S_wp_hales_jewett_theorem.main := by
  intro n
  obtain ⟨ι, hfin, hι⟩ := Line.exists_mono_in_high_dimension (Fin n) Bool
  refine ⟨Fintype.card ι, fun C => ?_⟩
  let e := Fintype.equivFin ι
  obtain ⟨l, c, hl⟩ := hι (fun v => C (v ∘ e.symm))
  refine ⟨⟨l.idxFun ∘ e.symm, ?_⟩, c, ?_⟩
  · obtain ⟨i, hi⟩ := l.proper
    exact ⟨e i, by simpa [e] using hi⟩
  · intro x
    exact hl x
