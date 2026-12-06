import OMAStatements.S_mse_1874894
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1874894.main := by
  intro f g L hg hL ht
  constructor
  · intro h0
    have h1 := ht.mul h0
    rw [mul_zero] at h1
    refine h1.congr (fun x => ?_)
    show f x / g x * g x = f x
    exact div_mul_cancel₀ _ (hg x).ne'
  · intro h0
    have hev : ∀ᶠ x in Filter.atTop, L / 2 < f x / g x := ht.eventually (lt_mem_nhds (by linarith))
    have h1 := h0.div ht hL.ne'
    rw [zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [hev] with x hx
    have hf : f x ≠ 0 := by
      intro h
      rw [h, zero_div] at hx
      linarith
    show f x / (f x / g x) = g x
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hf]
