import OMAStatements.S_mo_286840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286840.main := by
  intro p a₁ a₂ b₁ b₂ hp hp₁
  have hq : 0 < 1 - p := by linarith
  change p ^ (a₁-1) * (1-p) ^ (b₁-1) * ((1-p) ^ (a₂-1) * p ^ (b₂-1)) =
    p ^ (a₁+b₂-2) * (1-p) ^ (b₁+a₂-2)
  calc
    _ = (p ^ (a₁-1) * p ^ (b₂-1)) * ((1-p) ^ (b₁-1) * (1-p) ^ (a₂-1)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hq]
      congr 2 <;> ring
