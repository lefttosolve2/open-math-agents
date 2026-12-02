import OMAReductions.R_Erdos660_erdos_660_R2
import Mathlib

open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos660_erdos_660_R2.H1 := by
  intro h2 ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [h2 k] with n hn P hP hV
  have hR : (k : ℝ) * (n : ℝ) ≤ 2 * ((k : ℝ) + 1) * (distinctDistances P : ℝ) := by
    exact_mod_cast hn P hP hV
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : (1 - ε) * ((n : ℝ) / 2) ≤ (1 - 1 / ((k : ℝ) + 1)) * ((n : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e : (1 - 1 / ((k : ℝ) + 1)) * ((n : ℝ) / 2) = ((k : ℝ) * (n : ℝ)) / (2 * ((k : ℝ) + 1)) := by
    field_simp <;> ring
  have h3 : ((k : ℝ) * (n : ℝ)) / (2 * ((k : ℝ) + 1)) ≤ (distinctDistances P : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith
