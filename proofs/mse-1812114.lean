import OMAStatements.S_mse_1812114
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1812114.main := by
  intro f hf hne x hx
  have hg : Continuous (fun t => f t - t) := hf.sub continuous_id
  have h0 : (0 : ℝ) ∈ Set.uIcc (f x - x) (f (f x) - f x) := by
    rw [hx, Set.mem_uIcc]
    rcases le_total 0 (f x - x) with h | h
    · right
      constructor <;> linarith
    · left
      constructor <;> linarith
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (a := x) (b := f x) hg.continuousOn h0
  exact hne c (sub_eq_zero.mp hc)
