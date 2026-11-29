import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2
import Mathlib

open Filter
open scoped Nat.Prime

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hcore (m + 1) (Nat.succ_pos m)] with x hx
  obtain ⟨y, hy, hb⟩ := hx
  refine ⟨y, hy, ?_⟩
  have hk0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkε : 1 < ((m : ℝ) + 1) * ε := by
    have := (div_lt_iff₀ hk0).mp hm
    linarith
  have hb' : ((m : ℝ) + 1) * (π x : ℝ) < ((m : ℝ) + 1) * (π y : ℝ) + (π (x - y) : ℝ) := by
    exact_mod_cast hb
  have hP0 : (0 : ℝ) ≤ (π (x - y) : ℝ) := Nat.cast_nonneg _
  have h1 : ((m : ℝ) + 1) * (π x : ℝ) < ((m : ℝ) + 1) * ((π y : ℝ) + ε * (π (x - y) : ℝ)) := by
    nlinarith
  exact lt_of_mul_lt_mul_left h1 hk0.le
