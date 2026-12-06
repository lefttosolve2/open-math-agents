import OMAStatements.S_mse_2155034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2155034.main := by
  intro a h1 hr
  have hfac : ∀ k : ℕ, (0 : ℝ) ≤ 1 - 1 / 2 ^ (k + 1) := by
    intro k
    have : (1 : ℝ) / 2 ^ (k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    linarith
  have hpos : ∀ k, 0 ≤ a (k + 1) := by
    intro k
    induction k with
    | zero =>
      show (0 : ℝ) ≤ a 1
      rw [h1]
      norm_num
    | succ k ih =>
      rw [hr (k + 1) (by omega)]
      exact mul_nonneg (hfac k) ih
  have hanti : Antitone (fun k => a (k + 1)) := by
    apply antitone_nat_of_succ_le
    intro k
    show a (k + 1 + 1) ≤ a (k + 1)
    rw [hr (k + 1) (by omega)]
    have h2 : (0 : ℝ) ≤ 1 / 2 ^ (k + 1) := by positivity
    nlinarith [hpos k, mul_nonneg h2 (hpos k)]
  have hL : Filter.Tendsto (fun k => a (k + 1)) Filter.atTop (nhds (⨅ k, a (k + 1))) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact hpos k⟩
  exact ⟨_, (Filter.tendsto_add_atTop_iff_nat 1).mp hL⟩
