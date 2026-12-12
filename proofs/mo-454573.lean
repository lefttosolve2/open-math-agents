import OMAStatements.S_mo_454573
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Real Filter

theorem OMA.solution : type_of% @OMA.S_mo_454573.main := by
  intro Ω E _ _ P _ X p g u L C hl _ hp hg hx hi hu
  let R := fun x => ∫ ω, exp (g (X x ω)) ∂P
  have pos (x : E) : 0 < R x := by
    apply (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ => (exp_pos _).le) (hi x)).mpr
    simp [Function.support, Real.exp_ne_zero]
  have upper (x y : E) : log (R x) - log (R y) ≤ L*C*dist x y := by
    have le : R x ≤ exp (L*C*dist x y) * R y := by
      unfold R
      rw [← integral_const_mul]
      apply integral_mono_ae (hi x) ((hi y).const_mul _)
      filter_upwards [hx x y] with ω hw
      change exp (g (X x ω)) ≤ exp (L*C*dist x y) * exp (g (X y ω))
      rw [← exp_add, exp_le_exp]
      have h := (abs_le.mp (hg (X x ω) (X y ω))).2.trans (mul_le_mul_of_nonneg_left hw hl)
      linarith
    have h := log_le_log (pos x) le
    rw [log_mul (exp_pos _).ne' (pos y).ne',log_exp] at h
    linarith
  have e (x : E) : u x / p x = R x := by
    rw [hu, mul_div_cancel_left₀ _ (hp x).ne']
  have d (x : E) : log (u x / (p x * exp (g x))) = log (R x) - g x := by
    rw [← div_div, e, log_div (pos x).ne' (exp_pos _).ne', log_exp]
  intro x y
  have h := upper y x
  rw [dist_comm] at h
  rw [e,e,d,d,abs_le,abs_le]
  have hh := abs_le.mp (hg x y)
  constructor <;> constructor <;> linarith [upper x y]
