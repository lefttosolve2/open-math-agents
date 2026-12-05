import OMAStatements.S_mo_236562
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hadd hC p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have : p = F (-t) c := by rw [← ht, ← hadd, neg_add_cancel, h0]
    rw [this, hC c hc]; exact hc
  · intro hp; exact ⟨p, hp, 0, h0 p⟩
