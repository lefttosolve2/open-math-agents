import OMAReductions.R_oeis_a037020_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a037020.R1.H2.R1.H1: each even 1000 < n ≤ 1150 as q + r with distinct primes
-- (norm_num); odd n excluded by the evenness hypothesis.

theorem OMA.solution : OMA.R_oeis_a037020_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a037020_R1_H2_R1.H1
  intro n h1 h2 he
  interval_cases n
  · exact absurd he (by decide)
  · exact ⟨5, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
