import OMAStatements.S_mo_289493
import Mathlib
open Filter MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289493.main) := by
  intro H
  obtain ⟨ω, l, hl⟩ := (H Unit ℝ Unit (fun _ => .id ℝ ℝ) (fun _ => 1) (by simp) (fun u v h => congrFun h ()) (.dirac ()) (.const ℕ _ le_rfl) (fun n _ => (2 : ℝ) ^ n) 0 1 id ⟨1, .id⟩ (fun _ => one_pos) (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const) (fun _ => integrable_zero ..) (fun _ => by simp) (fun _ => ae_of_all _ fun _ => by simp [pow_succ]; ring)).exists
  exact not_tendsto_atTop_of_tendsto_nhds hl (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
