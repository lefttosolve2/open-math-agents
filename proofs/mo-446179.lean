import OMAStatements.S_mo_446179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := by
  intro p q r s
  constructor
  · constructor
    · intro hd
      have hp := hd 1 0 0 1
      have hq := hd 0 1 1 0
      norm_num at hp hq
      constructor <;> linarith
    · rintro ⟨hp, hq⟩
      intro a b c d
      subst p
      subst q
      ext <;> ring
  · constructor
    · intro a b
      constructor
      · intro h
        have h1 := h 1 0
        have h2 := h 0 1
        norm_num at h1 h2
        constructor <;> linarith
      · rintro ⟨ha, hb⟩
        subst a
        subst b
        intro c d
        ring
    · intro a b
      ring
