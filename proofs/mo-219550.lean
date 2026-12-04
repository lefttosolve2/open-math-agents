import OMAStatements.S_mo_219550
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨fun d hd h5 h7 => ?_, by norm_num, by norm_num, by norm_num⟩
  have h2 : 2 ∣ d := even_iff_two_dvd.mp hd
  have h3 : 3 ∣ d := by
    by_contra hn
    have : d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases this with h | h
    · have h' : 3 ∣ 5 + d := by omega
      rcases h5.eq_one_or_self_of_dvd 3 h' with h'' | h'' <;> omega
    · have h' : 3 ∣ 7 + d := by omega
      rcases h7.eq_one_or_self_of_dvd 3 h' with h'' | h'' <;> omega
  omega
