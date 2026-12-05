import OMAStatements.S_mse_586118
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_586118.main := by
  intro f g hf hg h0 hd x hx
  have hm : StrictMono (fun t => g t - f t) := by
    apply strictMono_of_deriv_pos
    intro t
    have e : deriv (fun t => g t - f t) t = deriv g t - deriv f t := deriv_sub (hg t) (hf t)
    rw [e]
    linarith [hd t]
  have h1 : g 0 - f 0 < g x - f x := hm hx
  linarith
