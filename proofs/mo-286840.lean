import OMAStatements.S_mo_286840
import Mathlib

/-!
Both bases are positive, so powers with the same base combine with `Real.rpow_add`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286840.main := by
  intro p a₁ a₂ b₁ b₂ hp hp1
  have hq : 0 < 1 - p := by linarith
  have e1 : Real.rpow p (a₁+b₂-2) = Real.rpow p (a₁-1) * Real.rpow p (b₂-1) := by
    rw [show a₁+b₂-2 = (a₁-1) + (b₂-1) by ring]
    exact Real.rpow_add hp _ _
  have e2 : Real.rpow (1-p) (b₁+a₂-2) = Real.rpow (1-p) (b₁-1) * Real.rpow (1-p) (a₂-1) := by
    rw [show b₁+a₂-2 = (b₁-1) + (a₂-1) by ring]
    exact Real.rpow_add hq _ _
  rw [e1, e2]
  ring
