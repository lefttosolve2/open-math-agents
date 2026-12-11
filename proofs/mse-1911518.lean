import OMAStatements.S_mse_1911518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1911518.main := by
  intro f hd h0 hf x
  have key : ∀ t, f t = f (t - x) + f x - f 0 := by
    intro t
    have e1 := hf (t / 2) (t / 2)
    have e2 := hf (t / 2) (t / 2 - x)
    have a1 : t / 2 + t / 2 = t := by ring
    have a2 : t / 2 - t / 2 = 0 := by ring
    have a3 : t / 2 + (t / 2 - x) = t - x := by ring
    have a4 : t / 2 - (t / 2 - x) = x := by ring
    rw [a1, a2] at e1
    rw [a3, a4] at e2
    linarith
  have hd0 : HasDerivAt f 1 (x - x) := by
    rw [sub_self, ← h0]
    exact (hd 0).hasDerivAt
  have h2 : HasDerivAt (fun t => f (t - x) + f x - f 0) 1 x :=
    ((hd0.comp_sub_const x x).add_const (f x)).sub_const (f 0)
  have hfeq : f = fun t => f (t - x) + f x - f 0 := funext key
  have h3 : HasDerivAt f 1 x := by
    rw [hfeq]
    exact h2
  exact h3.deriv
