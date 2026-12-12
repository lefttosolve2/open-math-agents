import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Prove the gamma bound and isolate the model length and Gauss series finite part. -/

-- Reduction Erdos114.erdos_114.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H3.R1 of step Erdos114.erdos_114.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H3
-- Credit: @tsik2011-dev

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

open Real Filter Set Polynomial Erdos114


/-- Symmetric beta lower bound via log-convexity and Legendre duplication. -/
theorem symmetric_gamma {b : ℝ} (hb : 0 < b) (hu : b ≤ 1 / 2) :
    π * Gamma (2 * b) ≤ Gamma b ^ 2 := by
  let t := (1 / 2 : ℝ) / (1 - b)
  have hd : 0 < 1 - b := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith))
  have he : t * (1 - b) = 1 / 2 := div_mul_cancel₀ _ hd.ne'
  have h := convexOn_log_Gamma.2 (Set.mem_Ioi.mpr hb) (Set.mem_Ioi.mpr zero_lt_one)
    ht ht' (by ring)
  have k := convexOn_log_Gamma.2 (Set.mem_Ioi.mpr hb) (Set.mem_Ioi.mpr zero_lt_one)
    ht' ht (by ring)
  simp only [smul_eq_mul, Function.comp_apply, Gamma_one, log_one, mul_zero, add_zero] at h k
  rw [show t * b + (1 - t) * 1 = 1 / 2 by linarith, Gamma_one_half_eq] at h
  rw [show (1 - t) * b + t * 1 = b + 1 / 2 by linarith] at k
  have hratio : √π * Gamma (b + 1 / 2) ≤ Gamma b := by
    apply (log_le_log_iff (by positivity) (Gamma_pos_of_pos hb)).mp
    rw [log_mul (by positivity) (by positivity)]
    linarith
  have hp : 1 ≤ (2 : ℝ) ^ (1 - 2 * b) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  calc
    _ ≤ π * Gamma (2 * b) * (2 : ℝ) ^ (1 - 2 * b) :=
      le_mul_of_one_le_right (by positivity) hp
    _ = Gamma b * (√π * Gamma (b + 1 / 2)) := by
      rw [← mul_left_comm (√π) (Gamma b), Gamma_mul_Gamma_add_half_of_pos hb]
      linear_combination -Gamma (2 * b) * (2 : ℝ) ^ (1 - 2 * b) * Real.sq_sqrt pi_pos.le
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left hratio (Gamma_pos_of_pos hb).le

theorem gamma_bound (n : ℕ) (hn : 2 ≤ n) :
    -(Gamma (-(1 / (n : ℝ))) / Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ (n : ℝ) / π := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hx : 0 < 1 / (n : ℝ) := by positivity
  have hlt : 1 / (n : ℝ) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hb : 0 < (1 - 1 / (n : ℝ)) / 2 := by linarith
  have h := symmetric_gamma hb (by linarith)
  rw [show 2 * ((1 - 1 / (n : ℝ)) / 2) = -(1 / (n : ℝ)) + 1 by ring,
    Gamma_add_one (neg_ne_zero.mpr hx.ne')] at h
  rw [← neg_div, div_le_div_iff₀ (by positivity) pi_pos]
  convert mul_le_mul_of_nonneg_left h hp.le using 1
  field_simp


/-- The length of the model curve, expressed in gamma functions. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2;
    (lemniscateLength (X ^ n - 1)).toReal = 2 * π * (Gamma x / Gamma a ^ 2)

/-- Constant term after subtracting the singular term in the Gauss connection formula. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2; let b : ℝ := (1 - x) / 2;
    Tendsto (fun u : ℝ =>
      (∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * u ^ j) -
        (1 - u) ^ (-x) * (Gamma x / Gamma a ^ 2))
      (nhdsWithin 1 (Iio 1)) (nhds (Gamma (-x) / Gamma b ^ 2))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2
  refine ⟨?_, gamma_bound⟩
  intro n hn
  have h := (h2 n hn).const_mul (-2 * π)
  dsimp only at h ⊢
  rw [h1 n hn]
  convert h using 2
  · ring
  · ring

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
