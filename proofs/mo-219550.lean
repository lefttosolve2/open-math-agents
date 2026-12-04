import OMAStatements.S_mo_219550
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨fun d hd h5 h7 => ?_, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨k, hk⟩ := hd
  have h3 : d % 3 = 0 := by
    by_contra h
    have : d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases this with h1 | h1
    · have h33 : 3 ∣ 5 + d := by omega
      have := Nat.Prime.eq_one_or_self_of_dvd h5 3 h33
      omega
    · have h33 : 3 ∣ 7 + d := by omega
      have := Nat.Prime.eq_one_or_self_of_dvd h7 3 h33
      omega
  omega
