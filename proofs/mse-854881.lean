import OMAStatements.S_mse_854881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_854881.main := by
  intro a b
  have hc : Continuous (fun x : ℝ => (x - a) ^ 2 * (x - b) ^ 2 + x) := by fun_prop
  have hm : (a + b) / 2 ∈ Set.uIcc a b := by
    rw [Set.mem_uIcc]
    rcases le_total a b with h | h
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := a) (b := b) hc.continuousOn (by simpa using hm)
  exact ⟨x, hx⟩
