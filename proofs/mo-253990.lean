import OMAStatements.S_mo_253990
import Mathlib

/-!
The statement is false: `x ^ 2 ≤ C * |x|` fails at `x = C + 1`, where it would give
`(C + 1) ^ 2 ≤ C * (C + 1)`, i.e. `C + 1 ≤ 0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253990.main) := by
  rintro ⟨C, hC, h⟩
  have h1 := h (C + 1)
  have h2 : OMA.S_mo_253990.rhoPsi (OMA.S_mo_253990.L (C + 1)) = (C + 1) ^ 2 := rfl
  have h3 : OMA.S_mo_253990.rhoPhi (C + 1) = C + 1 := abs_of_pos (by linarith)
  rw [h2, h3] at h1
  nlinarith
