import OMAStatements.S_mo_431170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  constructor
  · rintro ⟨x, y, h⟩
    apply (Int.gcd_dvd_iff (a := (a : ℤ)) (b := (b : ℤ)) (n := c)).2
    exact ⟨x, y, by simpa [eq_comm] using h⟩
  · intro h
    obtain ⟨x, y, hh⟩ :=
      (Int.gcd_dvd_iff (a := (a : ℤ)) (b := (b : ℤ)) (n := c)).1 h
    refine ⟨x, y, ?_⟩
    simpa [eq_comm] using hh
