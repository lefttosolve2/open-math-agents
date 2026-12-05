import OMAStatements.S_mo_133070
import Mathlib

/-!
The statement is false. Take `F` constant equal to `1`. At `x = 0` the required identity reads
`1 = deriv f 0 * (a * 0) = 0`, which is impossible whatever `a`, `f` and `g` are.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133070.main) := by
  intro h
  obtain ⟨a, f, g, _, _, _, _, h5⟩ := h (fun _ => 1) contDiff_const
  have h6 := h5 0
  simp at h6
