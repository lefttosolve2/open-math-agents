import OMAStatements.S_mo_416771
open OMA.S_mo_416771

theorem OMA.solution : type_of% @OMA.S_mo_416771.main := by
  intro α _ _ a b ha hab
  have hb : b ⊔ a = b := sup_eq_left.mpr hab.le
  refine ⟨fun x => x ⊔ a, ?_, fun _ => rfl, ?_, hb, ?_, ?_⟩
  · first
    | exact?
    | intro d hd hdir c hc
      constructor
      · rintro _ ⟨x, hx, rfl⟩
        exact sup_le_sup_right (hc.1 hx) a
      · intro y hy
        apply sup_le
        · apply hc.2
          intro x hx
          exact le_trans le_sup_left (hy ⟨x, hx, rfl⟩)
        · obtain ⟨x, hx⟩ := hd
          exact le_trans le_sup_right (hy ⟨x, hx, rfl⟩)
    | unfold ScottContinuous
      trace_state
  · simpa using ha.ne'
  · refine ⟨⊥, b, ?_⟩
    simpa [hb] using hab.ne
  · exact ⟨⊥, by simpa using ha.ne'⟩
