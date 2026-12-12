import OMAStatements.S_mo_291080
import Mathlib

/-!
# Proof of MO 291080: Representation function r₂,₁ is not multiplicative

Direct evaluation of `r 2 = 1`, `r 3 = 2`, `r 6 = 5`, `Nat.Coprime 2 3`, and `5 ≠ 1 * 2` in Lean's kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291080.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have h2 : OMA.S_mo_291080.r 2 = 1 := by decide
  have h3 : OMA.S_mo_291080.r 3 = 2 := by decide
  have h6 : OMA.S_mo_291080.r 6 = 5 := by decide
  rw [show 2 * 3 = 6 by norm_num, h6, h2, h3]
  norm_num
