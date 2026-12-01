import OMAReductions.R_Erdos423_erdos_423_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos423_erdos_423_R2.H1 := by
  intro hcore a ha
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  obtain ⟨N, hN⟩ := hcore a ha m
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have h1' : ((m : ℝ) + 1) * a n ≤ ((m : ℝ) + 2) * n := by exact_mod_cast h1
  have h2' : (m : ℝ) * n ≤ ((m : ℝ) + 1) * a n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hmc : 1 < ((m : ℝ) + 1) * c := by
    have := (div_lt_iff₀ hc).mp hm
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hn0, abs_le]
  constructor <;> nlinarith
