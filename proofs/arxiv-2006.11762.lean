import OMAStatements.S_arxiv_2006_11762
import Mathlib

theorem OMA.keyQ (a b p X Y : ℝ) (hab : (a*b)^2 = (X+Y)^2 - 4*p^2) (hT : X+Y+a*b ≠ 0) :
    ((2*p/(X+Y+a*b) - p)^2 - (1+p^2-X-Y)) * (a*b + X + Y - 2*p^2) = -(2*a*b)*(1+p^2-X-Y) := by
  field_simp
  linear_combination (-(X+Y)^2 + 2*(X+Y)*p^2 - (X+Y)*(a*b) + (X+Y) + 2*p^2*(a*b) - 2*p^2 + a*b) * hab

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11762.main := by
  intro d x y hxy hxny
  have ha : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hb : 0 < ‖x + y‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact hxny (eq_neg_of_add_eq_zero_left h)
  have ha2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y := by
    rw [norm_sub_sq_real]; ring
  have hb2 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * inner ℝ x y := by
    rw [norm_add_sq_real]; ring
  unfold OMA.S_arxiv_2006_11762.calQ OMA.S_arxiv_2006_11762.calD OMA.S_arxiv_2006_11762.calR
    OMA.S_arxiv_2006_11762.tauMinus
  generalize ‖x - y‖ = a at *
  generalize ‖x + y‖ = b at *
  generalize ‖x‖ ^ 2 = X at *
  generalize ‖y‖ ^ 2 = Y at *
  generalize inner ℝ x y = p at *
  have hT : 0 < X + Y + a * b := by nlinarith [mul_pos ha hb]
  have hab : (a*b)^2 = (X+Y)^2 - 4*p^2 := by
    linear_combination b^2 * ha2 + (X+Y-2*p) * hb2
  have h3 : 1 - 2 * p / (X + Y + a * b) = 2 * a / (b + a) := by
    field_simp
    linear_combination (-b) * ha2 + a * hb2
  have h4 : 1 + 2 * p / (X + Y + a * b) = 2 * b / (b + a) := by
    field_simp
    linear_combination (-a) * hb2 + b * ha2
  have hQ := OMA.keyQ a b p X Y hab hT.ne'
  refine ⟨?_, ?_, h3, h4, ?_, ?_⟩
  · intro hp
    have e1 : 2 * p / (X + Y + a * b) = (X + Y - b * a) / (2 * p) := by
      rw [div_eq_div_iff hT.ne' (by positivity)]
      linear_combination hab
    refine ⟨e1, ?_⟩
    rw [e1]
    field_simp
    linear_combination hab
  · have q1 : 0 < 2 * a / (b + a) := by positivity
    have q2 : 0 < 2 * b / (b + a) := by positivity
    constructor <;> linarith
  · linear_combination hQ
  · intro hN
    rw [div_mul_eq_mul_div, eq_div_iff hN]
    linear_combination hQ
