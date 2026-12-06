import OMAReductions.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1
import Mathlib

namespace OpgHypercubeCrR1H2R1H1

open Filter OMA.S_opg_the_crossing_number_of_the_hypercube

private theorem solve_H1 : OMA.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let k : ℕ := m + 1
  have hk_pos : 1 ≤ k := Nat.succ_pos m
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_lt : (1 : ℝ) / (k : ℝ) < ε := by simpa [k] using hm
  obtain ⟨D, hD⟩ := hcore k hk_pos
  rw [eventually_atTop]
  refine ⟨D, fun d hd => ?_⟩
  have hnat := hD d hd
  have hreal : 5 * (k : ℝ) * (4 : ℝ) ^ d ≤
      32 * ((k : ℝ) * (cr (hypercube d) : ℝ) + (4 : ℝ) ^ d) := by
    have h1 : ((5 * k * 4 ^ d : ℕ) : ℝ) ≤ ((32 * (k * cr (hypercube d) + 4 ^ d) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at h1
    exact h1
  have hstep1 : (5 / 32 - 1 / (k : ℝ)) * (4 : ℝ) ^ d ≤ (cr (hypercube d) : ℝ) := by
    have h1 : (5 / 32 - 1 / (k : ℝ)) * (4 : ℝ) ^ d * (32 * (k : ℝ)) ≤
        (cr (hypercube d) : ℝ) * (32 * (k : ℝ)) := by
      have hid : (5 / 32 - 1 / (k : ℝ)) * (4 : ℝ) ^ d * (32 * (k : ℝ)) =
          5 * (k : ℝ) * (4 : ℝ) ^ d - 32 * (4 : ℝ) ^ d := by
        field_simp [hk_rpos.ne']
      rw [hid]
      linarith
    exact le_of_mul_le_mul_right h1 (by positivity : (0 : ℝ) < 32 * (k : ℝ))
  have hstep2 : (5 / 32 - ε) * (4 : ℝ) ^ d ≤ (5 / 32 - 1 / (k : ℝ)) * (4 : ℝ) ^ d :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact le_trans hstep2 hstep1

end OpgHypercubeCrR1H2R1H1

theorem OMA.solution : OMA.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1.H1 :=
  OpgHypercubeCrR1H2R1H1.solve_H1
