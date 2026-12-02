import OMAStatements.S_mo_426988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hp hc a
  constructor
  · rintro ⟨t, ht, hh⟩
    exact (hp t ht).2.1 a hh
  · rintro ⟨t, ht, hh⟩
    obtain ⟨r, hr, hsub⟩ := hc t ht
    exact ⟨r, hr, fun l hl => hh l (hsub hl)⟩
