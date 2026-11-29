import OMAStatements.S_mo_121037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_121037.main := by
  intro n hn
  ext x
  simp only [Finset.mem_sub, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, rfl⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    rcases le_total 0 x with hx | hx
    · exact ⟨x + 1, ⟨by omega, by omega⟩, 1, ⟨by omega, by omega⟩, by ring⟩
    · exact ⟨1, ⟨by omega, by omega⟩, 1 - x, ⟨by omega, by omega⟩, by ring⟩
