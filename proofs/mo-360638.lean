import OMAStatements.S_mo_360638
import Mathlib

namespace OMA.S_mo_360638

lemma step_bound {a x : ℝ} (ha : 0 < a) :
    |step a x| ≤ a * |x| := by
  rw [step]
  split
  · simp
    positivity
  · simp [abs_mul, abs_of_pos ha]

lemma orbit_bound {a x : ℝ} (ha : 0 < a) :
    ∀ n : ℕ, |orbit a x n| ≤ a^n * |x| := by
  intro n
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
      rw [orbit]
      calc
        |step a (orbit a x n)| ≤ a * |orbit a x n| := step_bound ha
        _ ≤ a * (a^n * |x|) := mul_le_mul_of_nonneg_left ih (le_of_lt ha)
        _ = a^(n+1) * |x| := by ring

end OMA.S_mo_360638

open OMA.S_mo_360638

theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha hlt
  refine ⟨orbit_bound ha, ?_⟩
  have hs : Summable (fun n : ℕ => a^n) :=
    summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_pos ha] using hlt)
  have hp : Filter.Tendsto (fun n : ℕ => a^n) Filter.atTop (nhds 0) := hs.tendsto_atTop_zero
  have hprod : Filter.Tendsto (fun n : ℕ => a^n * |x|) Filter.atTop (nhds 0) := by
    simpa using hp.mul_const |x|
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero'
  · filter_upwards [] with n
    exact abs_nonneg _
  · filter_upwards [] with n
    exact orbit_bound ha n
  exact hprod
