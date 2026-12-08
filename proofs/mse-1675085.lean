import OMAStatements.S_mse_1675085
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1675085.main := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨2, n - 2, Nat.prime_two, by omega, ?_, by omega⟩
    intro hp
    have := hp.eq_one_or_self_of_dvd 2 ⟨k - 1, by omega⟩
    omega
  · refine ⟨3, n - 3, Nat.prime_three, by omega, ?_, by omega⟩
    intro hp
    have := hp.eq_one_or_self_of_dvd 2 ⟨k - 1, by omega⟩
    omega
