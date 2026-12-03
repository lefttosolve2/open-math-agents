import OMAStatements.S_mo_236562

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hadd hfix p
  constructor
  · rintro ⟨c, hc, t, hft⟩
    have hp : p = c := by
      calc
        p = F 0 p := (h0 p).symm
        _ = F (-t + t) p := by rw [neg_add_cancel]
        _ = F (-t) (F t p) := hadd (-t) t p
        _ = F (-t) c := by rw [hft]
        _ = c := hfix c hc (-t)
    rw [hp]
    exact hc
  · intro hp
    exact ⟨p, hp, 0, h0 p⟩
