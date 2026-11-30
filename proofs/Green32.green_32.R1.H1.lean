import OMAReductions.R_Green32_green_32_R1
import Mathlib

-- READY step Green32.green_32.R1.H1 | PR 115553 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s10x

lemma gap_eq (p : ℕ) (hp : 0 < p) :
    ⌊100 * (p : ℝ) / Real.sqrt p⌋₊ = Nat.sqrt (10000 * p) := by
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have h1 : 100 * (p : ℝ) / Real.sqrt p = Real.sqrt ((10000 * p : ℕ) : ℝ) := by
    have e : ((10000 * p : ℕ) : ℝ) = 100 ^ 2 * (p : ℝ) := by push_cast; ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    field_simp
    rw [sq, Real.mul_self_sqrt (by positivity)]
  rw [h1, Real.nat_floor_real_sqrt_eq_nat_sqrt]

end LB3s10x

open Filter in
theorem OMA.solution : OMA.R_Green32_green_32_R1.H1 := by
  intro h
  filter_upwards [h, eventually_gt_atTop 10000] with p hp hbig hprime
  have hp0 : 0 < p := by omega
  have hbig' : (10000 : ℝ) < p := by exact_mod_cast hbig
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · have : (1 : ℝ) < p := by linarith
    exact (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  · intro A hA
    rw [LB3s10x.gap_eq p hp0]
    apply hp hprime A
    rw [hA, Real.nat_floor_real_sqrt_eq_nat_sqrt]
