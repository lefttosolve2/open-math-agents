import OMAReductions.R_oeis_a234429_R1_H3_R1
import Mathlib

open OMA.S_oeis_a234429

theorem OMA.solution : OMA.R_oeis_a234429_R1_H3_R1.H1 := by
  intro m h0 h1 hN
  interval_cases m <;> (first
    | omega
    | exact ⟨13, by norm_num, by decide +kernel⟩
    | exact ⟨67, by norm_num, by decide +kernel⟩
    | exact ⟨167, by norm_num, by decide +kernel⟩
    | exact ⟨887, by norm_num, by decide +kernel⟩
    | exact ⟨5477, by norm_num, by decide +kernel⟩
    | exact ⟨8167, by norm_num, by decide +kernel⟩
    | exact ⟨70583, by norm_num, by decide +kernel⟩
    | exact ⟨160583, by norm_num, by decide +kernel⟩
    | exact ⟨298327, by norm_num, by decide +kernel⟩
    | exact ⟨2447437, by norm_num, by decide +kernel⟩
    | exact ⟨4468333, by norm_num, by decide +kernel⟩
    | exact ⟨26457133, by norm_num, by decide +kernel⟩
)
