import OMAStatements.S_mo_440240
import Mathlib

-- Wronskian-type derivative: product rule twice, then rewrite deriv at x.
theorem OMA.solution : type_of% @OMA.S_mo_440240.main := by
  intro f g x f1 f2 g1 g2 hf hf' hg hg'
  have h := (hf.mul hg').sub (hg.mul hf')
  rw [hg.deriv, hf.deriv] at h
  have h2 : HasDerivAt (fun t => f t * deriv g t - g t * deriv f t)
      (f1 * g1 + f x * g2 - (g1 * f1 + g x * f2)) x := h
  have e : f x * g2 - g x * f2 = f1 * g1 + f x * g2 - (g1 * f1 + g x * f2) := by ring
  rw [e]
  exact h2
