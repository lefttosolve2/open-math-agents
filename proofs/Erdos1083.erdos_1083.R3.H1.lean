import OMAReductions.R_Erdos1083_erdos_1083_R3
import Mathlib

open Filter Asymptotics
open scoped EuclideanGeometry Topology

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R3.H1 := by
  intro hcore d hd
  set D : ℕ → ℕ := fun n => minimalDistinctDistances (ℝ^d) n with hDdef
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨fun n => (2 : ℝ) / d - Real.log (D n) / Real.log n, ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff,
      Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hcore d hd j
    refine ⟨max N 2, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n (le_of_max_le_left hn)
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hDR : (1 : ℝ) ≤ D n := by exact_mod_cast h1
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    -- logs of the integer bounds
    have l2 : ((d : ℝ) * ((j : ℝ) + 1)) * Real.log (D n) ≤
        (2 * ((j : ℝ) + 1) + d) * Real.log n := by
      have a : ((D n : ℝ)) ^ (d * (j + 1)) ≤ (n : ℝ) ^ (2 * (j + 1) + d) := by exact_mod_cast h2
      have b := Real.log_le_log (by positivity) a
      rw [Real.log_pow, Real.log_pow] at b
      push_cast at b
      linarith
    have l3 : (2 * ((j : ℝ) + 1)) * Real.log n ≤
        ((d : ℝ) * ((j : ℝ) + 1)) * Real.log (D n) + d * Real.log n := by
      have a : (n : ℝ) ^ (2 * (j + 1)) ≤ ((D n : ℝ)) ^ (d * (j + 1)) * (n : ℝ) ^ d := by
        exact_mod_cast h3
      have b := Real.log_le_log (by positivity) a
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow] at b
      push_cast at b
      linarith
    have hK : (0 : ℝ) < (d : ℝ) * ((j : ℝ) + 1) * Real.log n := by positivity
    rw [Real.dist_eq, sub_zero, abs_lt]
    have hr : Real.log (D n) / Real.log n =
        ((d : ℝ) * ((j : ℝ) + 1)) * Real.log (D n) / ((d : ℝ) * ((j : ℝ) + 1) * Real.log n) := by
      field_simp
    have hupper : Real.log (D n) / Real.log n ≤ 2 / d + 1 / ((j : ℝ) + 1) := by
      rw [hr, div_le_iff₀ hK]
      have e : (2 / (d : ℝ) + 1 / ((j : ℝ) + 1)) * ((d : ℝ) * ((j : ℝ) + 1) * Real.log n) =
          (2 * ((j : ℝ) + 1) + d) * Real.log n := by
        field_simp
      rw [e]
      exact l2
    have hlower : 2 / d - 1 / ((j : ℝ) + 1) ≤ Real.log (D n) / Real.log n := by
      rw [hr, le_div_iff₀ hK]
      have e : (2 / (d : ℝ) - 1 / ((j : ℝ) + 1)) * ((d : ℝ) * ((j : ℝ) + 1) * Real.log n) =
          (2 * ((j : ℝ) + 1)) * Real.log n - d * Real.log n := by
        field_simp
      rw [e]
      linarith
    constructor <;> linarith
  · rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := hcore d hd 0
    refine ⟨max N 2, fun n hn => ?_⟩
    obtain ⟨h1, -, -⟩ := hN n (le_of_max_le_left hn)
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hDR : (0 : ℝ) < D n := by exact_mod_cast h1
    show (D n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ((2 : ℝ) / d - Real.log (D n) / Real.log n))
    rw [sub_sub_cancel, Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hln.ne',
      Real.exp_log hDR]
