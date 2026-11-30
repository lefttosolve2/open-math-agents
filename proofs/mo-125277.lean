import OMAStatements.S_mo_125277

open Polynomial OMA.S_mo_125277

theorem OMA.solution : type_of% @OMA.S_mo_125277.main := by
  intro n d B _
  let P : Matrix (Fin n) (Fin n) ℂ[X] := fun i j =>
    C (((Matrix.diagonal d i j : ℝ) : ℂ)) + X * C (Complex.I * (B i j : ℂ))
  have hP : ∀ t : ℝ, (evalRingHom (t : ℂ)).mapMatrix P = pencil d B t := by
    intro t; ext i j
    show (evalRingHom (t : ℂ)) (P i j) = pencil d B t i j
    simp [P, pencil]
  refine ⟨P.det, P.adjugate, fun t => ⟨?_, fun hq i j => ?_⟩⟩
  · rw [← hP t, ← RingHom.map_det]; rfl
  · rw [Matrix.inv_def, Ring.inverse_eq_inv, ← hP t, ← RingHom.map_adjugate, ← RingHom.map_det]
    simp [div_eq_inv_mul]
