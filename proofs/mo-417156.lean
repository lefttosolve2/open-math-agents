import OMAStatements.S_mo_417156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos r dr
  have hS : HasDerivAt (fun s => (x s)^2 + (y s)^2) (2*x t*dx+2*y t*dy) t := by
    have h1 : HasDerivAt (fun s => (x s)^2) (2 * x t * dx) t := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (x t)).comp t hx
    have h2 : HasDerivAt (fun s => (y s)^2) (2 * y t * dy) t := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (y t)).comp t hy
    exact h1.add h2
  have hr : HasDerivAt (fun s => Real.sqrt ((x s)^2 + (y s)^2)) dr t := by
    have h := hS.sqrt (ne_of_gt hpos)
    exact h
  have hr0 : r ≠ 0 := by
    have : 0 < r := Real.sqrt_pos.mpr hpos
    exact ne_of_gt this
  refine ⟨hx.div hr hr0, hy.div hr hr0, ?_⟩
  have hr2 : r ^ 2 = (x t)^2 + (y t)^2 := Real.sq_sqrt (le_of_lt hpos)
  rw [div_pow, div_pow, ← add_div, hr2]
  exact div_self (ne_of_gt hpos)

