import OMAReductions.R_mo_87393_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_mo_87393_R1.H1 := by
  unfold OMA.R_mo_87393_R1.H1
  rintro ⟨C, h⟩
  refine ⟨(C : ℝ) + 1, by positivity, fun N => ?_⟩
  have h1 : (OMA.S_mo_87393.count N : ℝ) ≤ (C : ℝ) ^ N := by exact_mod_cast h N
  have h2 : (C : ℝ) ^ N ≤ ((C : ℝ) + 1) ^ N :=
    pow_le_pow_left₀ (Nat.cast_nonneg C) (by linarith) N
  linarith
