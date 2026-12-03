import OMAStatements.S_mo_219550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro d hd h5 h7
  obtain ⟨m, hm⟩ := hd
  have h3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases h3 with h | h | h
  · omega
  · have hdv : 3 ∣ 5 + d := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h5).mp hdv
    omega
  · have hdv : 3 ∣ 7 + d := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h7).mp hdv
    omega
