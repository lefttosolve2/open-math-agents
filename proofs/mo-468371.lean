import OMAStatements.S_mo_468371
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  intro h
  obtain ⟨h1, _⟩ := h
  have h2 := h1 (fun p : ℂ × ℂ => p.1) differentiable_fst
  have hU : OMA.S_mo_468371.U (fun p : ℂ × ℂ => p.1) = fun q => Complex.exp q.2 := by
    funext q
    simp [OMA.S_mo_468371.U, OMA.S_mo_468371.dx]
  have hV : OMA.S_mo_468371.V (fun p : ℂ × ℂ => p.1) = fun q => q.1 * Complex.exp q.2 := by
    funext q
    simp [OMA.S_mo_468371.V, OMA.S_mo_468371.dx, OMA.S_mo_468371.dy]
  rw [hU, hV] at h2
  have h3 := congrFun h2 (0, 0)
  have hd1 : deriv (fun x : ℂ => x * Complex.exp 0) 0 = Complex.exp 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (Complex.exp 0)).deriv
  have hd2 : deriv (fun y : ℂ => Complex.exp y) 0 = Complex.exp 0 := by
    simp
  simp only [OMA.S_mo_468371.U, OMA.S_mo_468371.V, OMA.S_mo_468371.dx, OMA.S_mo_468371.dy,
    hd1, hd2] at h3
  simp at h3
  norm_num at h3
