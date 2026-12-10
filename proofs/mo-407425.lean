import OMAStatements.S_mo_407425
import Mathlib

/-!
The recursive path weight is the entry of the matrix power: `pathWeight P t a b = (P ^ t) a b`, by
induction on `t` with `P ^ (t + 1) = P * P ^ t`. Hence the two observation products agree, by
induction on the list of observations. The second claim then only cancels the common positive
factor in the numerator and the denominator.
-/

open OMA.S_mo_407425 in
theorem OMA.solution : type_of% @OMA.S_mo_407425.main := by
  intro n P μ τ s k r i j rest
  have hpw : ∀ (t : ℕ) (a b : Letter n), pathWeight P t a b = (P ^ t) a b := by
    intro t
    induction t with
    | zero =>
      intro a b
      simp [pathWeight, Matrix.one_apply]
    | succ t ih =>
      intro a b
      rw [pow_succ', Matrix.mul_apply]
      simp only [pathWeight, ih]
  have hobs : ∀ (last : Letter n → ℝ) (l : List (ℕ × Letter n)) (a : Letter n),
      afterObservation P last a l = matrixObservations P last a l := by
    intro last l
    induction l with
    | nil =>
      intro a
      rfl
    | cons hd tl ih =>
      intro a
      obtain ⟨t, b⟩ := hd
      simp only [afterObservation, matrixObservations, hpw, ih]
  constructor
  · simp only [hpw, hobs]
  · intro h1 h2
    simp only [hpw] at h1 h2 ⊢
    rw [mul_div_mul_right _ _ h2.ne']
