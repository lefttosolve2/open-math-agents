import OMAStatements.S_mo_125277
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_125277.main := by
  intro n d B _
  let A : Matrix (Fin n) (Fin n) (Polynomial ℂ) := fun i j =>
    C ((Matrix.diagonal d i j : ℝ) : ℂ) + X * C (Complex.I * ↑(B i j))
  refine ⟨A.det, A.adjugate, fun t => ?_⟩
  let ev : Polynomial ℂ →+* ℂ := evalRingHom (t : ℂ)
  have hA : ev.mapMatrix A = OMA.S_mo_125277.pencil d B t := by
    ext i j
    change (C ((Matrix.diagonal d i j : ℝ) : ℂ) + (X : ℂ[X]) * C (Complex.I * (B i j : ℂ))).eval (t : ℂ) = _
    simp [OMA.S_mo_125277.pencil]
  have hdet : A.det.eval (t : ℂ) = (OMA.S_mo_125277.pencil d B t).det := by
    change ev A.det = _
    rw [RingHom.map_det, hA]
  refine ⟨hdet, fun _ i j => ?_⟩
  have hadj : (A.adjugate i j).eval (t : ℂ) =
      (OMA.S_mo_125277.pencil d B t).adjugate i j := by
    change (ev.mapMatrix A.adjugate) i j = _
    rw [RingHom.map_adjugate, hA]
  rw [hdet, hadj, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    div_eq_mul_inv, mul_comm]
