import OMAStatements.S_mo_236562

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C hz hcomp hfixed p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have heq : p = c := by
      calc
        p = F (-t+t) p := by simp [hz]
        _ = F (-t) (F t p) := hcomp _ _ _
        _ = F (-t) c := by rw [ht]
        _ = c := hfixed c hc _
    simpa [heq] using hc
  · intro hp
    exact ⟨p, hp, 0, hz p⟩