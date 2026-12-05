import OMAStatements.S_mse_970555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_970555.main := by
  intro f g hf hg h x
  have hfx : f x ≠ 0 := by
    intro h0
    have h1 := h x
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hgx : g x ≠ 0 := by
    intro h0
    have h1 := h x
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have e : (fun y => f y * g y) = fun _ => (1 : ℝ) := funext h
  have hd : deriv (fun y => f y * g y) x = deriv f x * g x + f x * deriv g x := deriv_mul (hf x) (hg x)
  rw [e, deriv_const] at hd
  rw [div_add_div _ _ hfx hgx, ← hd, zero_div]
