import OMAStatements.S_mo_327608
import Mathlib
open MeasureTheory
 theorem OMA.solution : type_of% @OMA.S_mo_327608.main := by
  intro E U _ _ _ _ a b hab A B x y u v L F D p q hD hF hx hy hi hp hadj hstat
  dsimp only
  intro hk hl hd
  have deriv (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun t => p t (y t - x t)) (-D t (y t-x t,v t-u t)) t := by
    have hh : HasDerivAt (fun t => p t (y t - x t))
        (q t (y t-x t) + p t ((A t (y t) + B t (v t)) - (A t (x t) + B t (u t)))) t :=
      (hp t ht).clm_apply ((hy t ht).sub (hx t ht))
    convert hh using 1
    have hs := hstat t ht (v t - u t)
    have ha := hadj t ht (y t - x t)
    have split : D t (y t-x t,v t-u t) = D t (y t-x t,0) + D t (0,v t-u t) := by
      rw [← map_add]
      congr 1
      ext <;> simp
    simp only [map_sub, map_add] at *
    linarith
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => deriv t (by simpa only [Set.uIcc_of_le hab] using ht)) hd.neg
  have id : (∫ t in a..b, D t (y t-x t,v t-u t)) = -p b (y b-x b) := by
    rw [intervalIntegral.integral_neg] at ftc
    simp only [hi, sub_self, map_zero, sub_zero] at ftc
    linarith
  have hr := (hk.sub hl).sub hd
  have gap : ((∫ t in a..b, L t (y t,v t)) + F (y b)) -
      ((∫ t in a..b, L t (x t,u t)) + F (x b)) =
      (∫ t in a..b, L t (y t,v t)-L t (x t,u t)-D t (y t-x t,v t-u t)) +
      (F (y b)-F (x b)-p b (y b-x b)) := by
    rw [intervalIntegral.integral_sub (hk.sub hl) hd, intervalIntegral.integral_sub hk hl, id]
    ring
  refine ⟨gap, ?_⟩
  intro lo up hlo hup bounds
  rw [gap]
  constructor
  · have h := intervalIntegral.integral_mono_on hab hlo hr (fun t ht => (bounds t ht).1)
    linarith
  · have h := intervalIntegral.integral_mono_on hab hr hup (fun t ht => (bounds t ht).2)
    linarith
