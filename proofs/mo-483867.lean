import OMAStatements.S_mo_483867
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real

private lemma scale {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : ∀ t, d * exp (b*t) ≤ c * exp (a*t)) : b = a := by
  by_contra hn
  let t := (log c - log d + 1)/(b-a)
  have he : t*(b-a) = log c - log d + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
  have hl := log_le_log (mul_pos hd (exp_pos _)) (h t)
  rw [log_mul hd.ne' (exp_pos _).ne', log_mul hc.ne' (exp_pos _).ne',
      log_exp, log_exp] at hl
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_483867.main := by
  rintro I X _ _ D U V G A B a b c d dense cu fixed hc hd na nb fourier
    ⟨K,hK,k⟩ ⟨L,hL,l⟩
  have eq : U = id := dense.equalizer cu continuous_id (funext fixed)
  have first : b = a := by
    refine scale (mul_pos hK hc) hd (fun t => ?_)
    have h := k t
    rw [eq, id_eq, nb, na, ← mul_assoc] at h
    exact h
  have second : 1-b = a := by
    refine scale (mul_pos hL hc) hd (fun t => ?_)
    have h := l t
    rw [fourier, nb, na, ← mul_assoc L] at h
    rw [show (1-b)*t = t + b*(-t) by ring, exp_add, mul_left_comm]
    exact h
  constructor <;> linarith
