import OMAStatements.S_mo_236562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hadd hfix p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have hpc : p = c := by
      calc p = F (-t + t) p := by rw [neg_add_cancel, h0]
        _ = F (-t) (F t p) := hadd _ _ _
        _ = c := by rw [ht, hfix c hc]
    rw [hpc]
    exact hc
  · intro hp
    exact ⟨p, hp, 0, h0 p⟩
