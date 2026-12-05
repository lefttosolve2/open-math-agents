import OMAStatements.S_mse_1032309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1032309.main := by
  intro a b c ha hb hc h1 h2 h3
  have hs : 0 < a + b + c := by linarith
  have k1 : a / (b + c) < 2 * a / (a + b + c) := by
    rw [div_lt_div_iff₀ (by linarith) hs]
    nlinarith
  have k2 : b / (c + a) < 2 * b / (a + b + c) := by
    rw [div_lt_div_iff₀ (by linarith) hs]
    nlinarith
  have k3 : c / (a + b) < 2 * c / (a + b + c) := by
    rw [div_lt_div_iff₀ (by linarith) hs]
    nlinarith
  have e : 2 * a / (a + b + c) + 2 * b / (a + b + c) + 2 * c / (a + b + c) = 2 := by
    rw [← add_div, ← add_div, div_eq_iff hs.ne']
    ring
  linarith
