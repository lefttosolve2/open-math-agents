import OMAStatements.S_mo_238476
open OMA.S_mo_238476

theorem OMA.solution : type_of% @OMA.S_mo_238476.main := by
  constructor
  · have hc : IsClosed {p : V × V × V | p.2.2 2 = 0} := by
      exact isClosed_eq ((continuous_apply 2).comp (continuous_snd.comp continuous_snd)) continuous_const
    apply closure_minimal _ hc
    intro p hp
    have hle : Submodule.span ℂ ({p.1, p.2.1} : Set V) ≤ (LinearMap.proj 2).ker := by
      apply Submodule.span_le.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · simpa using hp.1
      · simpa using hp.2.1
    exact hle hp.2.2
  · refine ⟨Pi.single 2 1, ?_⟩
    simp