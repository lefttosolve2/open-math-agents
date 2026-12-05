import OMAStatements.S_mo_468371
import Mathlib

/-! Disproof: the two vector fields `e^y ∂x` and `x e^y ∂x - e^(-y) ∂y` do not commute.
For `f (x, y) = x`: `U f = e^y`, `V f = x e^y`, so `U (V f) = e^(2y)` while `V (U f) = -1`. -/

open OMA.S_mo_468371 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  rintro ⟨h, -⟩
  have h1 := congrFun (h (fun q => q.1) differentiable_fst) (0, 0)
  have hU : U (fun q : ℂ × ℂ => q.1) = fun p => Complex.exp p.2 := by
    funext p
    simp [U, dx]
  have hV : V (fun q : ℂ × ℂ => q.1) = fun p => p.1 * Complex.exp p.2 := by
    funext p
    simp [V, dx, dy]
  rw [hU, hV] at h1
  simp [U, V, dx, dy] at h1
  norm_num at h1
