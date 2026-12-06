import OMAReductions.R_Erdos544_erdos_544_parts_ii_R2
import Mathlib

namespace Erdos544Part2R2H1

open Filter Asymptotics

private theorem solve_H1 : OMA.R_Erdos544_erdos_544_parts_ii_R2.H1 := by
  intro hcore
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := hcore (m + 1)
  rw [eventually_atTop]
  refine ⟨N, fun k hk => ?_⟩
  have hint := hN k hk
  have hreal : ((m : ℝ) + 1) * |(SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) -
      (SimpleGraph.classicalRamsey 3 k : ℝ)| ≤ (k : ℝ) := by
    have h1 : ((((m + 1 : ℕ) : ℤ) * |(SimpleGraph.classicalRamsey 3 (k + 1) : ℤ) -
        (SimpleGraph.classicalRamsey 3 k : ℤ)| : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := by
      exact_mod_cast hint
    push_cast at h1
    exact h1
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have hle : |(SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) - (SimpleGraph.classicalRamsey 3 k : ℝ)| ≤
      (1 / ((m : ℝ) + 1)) * (k : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hm1_pos]
    linarith
  have hmul : (1 / ((m : ℝ) + 1)) * (k : ℝ) ≤ c * (k : ℝ) :=
    mul_le_mul_of_nonneg_right (le_of_lt hm) (Nat.cast_nonneg k)
  linarith

end Erdos544Part2R2H1

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R2.H1 :=
  Erdos544Part2R2H1.solve_H1
