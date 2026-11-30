import OMAStatements.S_mo_136886
import Mathlib

/-!
# A product is `z`-smooth exactly when both factors are

A prime dividing a factor divides the product; a prime dividing the product divides a factor.
-/

open OMA.S_mo_136886 in
theorem OMA.solution : type_of% @OMA.S_mo_136886.main := by
  intro z a b
  constructor
  · intro h
    exact ⟨fun p hp hpa => h p hp (Dvd.dvd.mul_right hpa b),
      fun p hp hpb => h p hp (Dvd.dvd.mul_left hpb a)⟩
  · rintro ⟨ha, hb⟩ p hp hpab
    rcases (Nat.Prime.dvd_mul hp).mp hpab with h | h
    · exact ha p hp h
    · exact hb p hp h
