import OMAStatements.S_mo_59994
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_59994.main := by
  constructor
  · intro U X sub move n
    constructor
    · intro h a ha
      obtain ⟨N,hN⟩ := move a ha
      have e := h _ (hN N le_rfl)
      have f := h _ (hN (N+1) (by omega))
      rw [Nat.succ_mul] at f
      simpa using Nat.dvd_sub f e
    · exact fun h m hm => h m (sub hm)
  · intro A B C D T _ j r u x h obs a
    obtain ⟨c,hc⟩ := obs (j a)
    exact ⟨r c,by rwa [h]⟩
