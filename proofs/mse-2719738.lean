import OMAStatements.S_mse_2719738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2719738.main := by
  intro f g hf hg
  have hd : ∀ x, HasDerivAt (fun x => f x * f x - g x * g x) 0 x := by
    intro x
    have h1 := ((hf x).mul (hf x)).sub ((hg x).mul (hg x))
    exact h1.congr_deriv (by ring)
  refine ⟨f 0 * f 0 - g 0 * g 0, fun x => ?_⟩
  have h : f x * f x - g x * g x = f 0 * f 0 - g 0 * g 0 :=
    is_const_of_deriv_eq_zero (f := fun x => f x * f x - g x * g x)
      (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
  rw [sq, sq]
  exact h
