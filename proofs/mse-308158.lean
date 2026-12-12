import OMAStatements.S_mse_308158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_308158.main := by
  intro a b A C hA ha hab
  refine ⟨C / A, ?_⟩
  have h := hab.div ha hA
  have hev : ∀ᶠ n in Filter.atTop, a n ≠ 0 := ha.eventually (eventually_ne_nhds hA)
  refine h.congr' ?_
  filter_upwards [hev] with n hn
  first
  | exact mul_div_cancel_left₀ (b n) hn
  | field_simp
