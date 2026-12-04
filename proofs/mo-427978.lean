import OMAStatements.S_mo_427978
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  choose a ha using fun i =>
    intermediate_value_Icc zero_le_one hf ⟨(hlo i).le, (hhi i).le⟩
  have hmono : StrictMono a := by
    intro i j hij
    by_contra hcon
    rw [not_lt] at hcon
    have h := hm (ha j).1 (ha i).1 hcon
    rw [(ha i).2, (ha j).2] at h
    exact absurd (hc hij) (not_lt.mpr h)
  exact ⟨a, ha, hmono⟩
