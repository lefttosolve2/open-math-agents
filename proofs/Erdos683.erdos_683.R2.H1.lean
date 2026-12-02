import OMAReductions.R_Erdos683_erdos_683_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos683_erdos_683_R2.H1 := by
  unfold OMA.R_Erdos683_erdos_683_R2.H1
  rintro ⟨m, hm, h⟩
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), by positivity, fun n k hnk => ?_⟩
  rcases h n k hnk with h1 | h2
  · have h1' : ((n - k + 1 : ℕ) : ℝ) ≤ (Erdos683.P n k : ℝ) := by exact_mod_cast h1
    exact le_trans (min_le_left _ _) h1'
  · refine le_trans (min_le_right _ _) ?_
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hP0 : (0 : ℝ) ≤ (Erdos683.P n k : ℝ) := Nat.cast_nonneg _
    have hb : (k : ℝ) ^ (m + 1) ≤ (Erdos683.P n k : ℝ) ^ m := by exact_mod_cast h2
    have e : (k : ℝ) ^ (1 + 1 / (m : ℝ)) = ((k : ℝ) ^ (m + 1)) ^ ((m : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast (k : ℝ) (m + 1), ← Real.rpow_mul hk0]
      congr 1
      push_cast
      field_simp <;> ring
    rw [e]
    calc ((k : ℝ) ^ (m + 1)) ^ ((m : ℝ))⁻¹ ≤ ((Erdos683.P n k : ℝ) ^ m) ^ ((m : ℝ))⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg hk0 _) hb (by positivity)
      _ = (Erdos683.P n k : ℝ) := Real.pow_rpow_inv_natCast hP0 (by omega)
