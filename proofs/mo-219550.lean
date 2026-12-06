import OMAStatements.S_mo_219550
import Mathlib

/-!
If d is even and 3 does not divide d, then 3 divides 5+d or 7+d, which are both
at least 6, so one of them is not prime. Hence 3 and 2 divide d, so 6 divides d.
The primality of 11, 13, 17 is checked by norm_num.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro d hd h5 h7
  obtain ⟨k, hk⟩ := hd
  have h3 : d % 3 = 0 := by
    rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with h | h | h
    · exact h
    · have : 3 ∣ 5 + d := by omega
      rcases h5.eq_one_or_self_of_dvd 3 this with h' | h' <;> omega
    · have : 3 ∣ 7 + d := by omega
      rcases h7.eq_one_or_self_of_dvd 3 this with h' | h' <;> omega
  omega
