import OMAStatements.S_mo_232327
import Mathlib

/-!
# mo-232327: caps on the zero-dimensional sphere `{1, -1}`

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/232327

Proof. (1) `y^2 = 1` gives `(y - 1) * (y + 1) = 0`, so `y = 1` or `y = -1`; in the first case
`p ≤ 1 = 1 * y`, in the second `p ≤ 1 = (-1) * y`. (2) Given `x` with `x^2 = 1`, take `y = -x`:
then `y^2 = 1` and `x * y = -1 < 0 < p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232327.main := by
  intro p hp hp1
  refine ⟨fun y hy => ?_, fun x hx => ⟨-x, by rw [neg_sq]; exact hx, fun h => ?_⟩⟩
  · have h0 : (y - 1) * (y + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h0 with h | h
    · left
      have : y = 1 := by linarith
      rw [this]; linarith
    · right
      have : y = -1 := by linarith
      rw [this]; linarith
  · have : x * -x = -1 := by ring_nf; linarith
    linarith
