import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H2_R1
import Mathlib

/-! Adding the summable tail correction makes the normalized sequence antitone. -/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1.H1 := by
  intro s C h
  let g (n : ℕ) : ℝ := ((s n : ℝ) + C) / 2 ^ n
  have hm : Antitone g := by
    apply antitone_nat_of_succ_le
    intro n
    have hcast : (s (n+1) : ℝ) ≤ 2 * (s n : ℝ) + C := by exact_mod_cast h n
    dsimp [g]
    rw [pow_succ]
    have hp : 0 < (2 : ℝ)^n := by positivity
    apply (div_le_div_iff₀ (mul_pos hp (by norm_num)) hp).mpr
    exact mul_le_mul_of_nonneg_right (show (s (n+1) : ℝ) + C ≤ ((s n : ℝ) + C) * 2 by linarith) hp.le |>.trans_eq (by ring)
  have hlow : BddBelow (Set.range g) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    dsimp [g]
    positivity
  have hl := tendsto_atTop_ciInf hm hlow
  have hz : Tendsto (fun n : ℕ => (C : ℝ) * ((1/2 : ℝ)^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
      (show (1/2 : ℝ) < 1 by norm_num)).const_mul (C : ℝ)
  refine ⟨⨅ n, g n, ?_⟩
  have heq : (fun n : ℕ => g n - (C : ℝ) * ((1/2 : ℝ)^n)) = (fun n : ℕ => (s n : ℝ) / 2 ^ n) := by
    funext n
    simp [g, div_eq_mul_inv, inv_pow] <;> ring
  simpa only [sub_zero, heq] using hl.sub hz
