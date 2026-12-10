import OMAStatements.S_mo_407425
import Mathlib

open OMA.S_mo_407425 in
theorem Y407425p {n : ℕ} (P : Matrix (Letter n) (Letter n) ℝ) (t : ℕ) (i j : Letter n) :
    pathWeight P t i j = (P ^ t) i j := by
  induction t generalizing i with
  | zero => simp [pathWeight, Matrix.one_apply]
  | succ t ih =>
    simp only [pathWeight, ih, pow_succ', Matrix.mul_apply]

open OMA.S_mo_407425 in
theorem Y407425a {n : ℕ} (P : Matrix (Letter n) (Letter n) ℝ) (last : Letter n → ℝ)
    (i : Letter n) (rest : List (ℕ × Letter n)) :
    afterObservation P last i rest = matrixObservations P last i rest := by
  induction rest generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨t, j⟩ := hd
    simp only [afterObservation, matrixObservations, ih, Y407425p]

open OMA.S_mo_407425 in
theorem OMA.solution : type_of% @OMA.S_mo_407425.main := by
  intro n P μ τ s k r i j rest
  simp only [Y407425p, Y407425a]
  refine ⟨trivial, ?_⟩
  intro _ hr
  rw [mul_div_mul_right _ _ hr.ne']
