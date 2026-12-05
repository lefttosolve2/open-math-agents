import OMAStatements.S_mo_327608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327608.main := by
  intro E U _ _ _ _ a b hab A B x y u v L F D p q hD hF hx hy hi hp hadj hstat
  intro l k d r s gap hk hl hd
  -- the pairing g t = p t (y t - x t) has derivative - d t on [a, b]
  have hg : ∀ t ∈ Set.Icc a b, HasDerivAt (fun t => p t (y t - x t)) (- d t) t := by
    intro t ht
    have hw : HasDerivAt (fun t => y t - x t) (A t (y t - x t) + B t (v t - u t)) t := by
      refine ((hy t ht).sub (hx t ht)).congr_deriv ?_
      simp only [map_sub]
      abel
    have h1 := (hp t ht).clm_apply hw
    refine h1.congr_deriv ?_
    have h2 := hadj t ht (y t - x t)
    have h3 := hstat t ht (v t - u t)
    have h4 : D t (y t - x t, v t - u t) = D t (y t - x t, 0) + D t (0, v t - u t) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h5 : p t (A t (y t - x t) + B t (v t - u t))
        = p t (A t (y t - x t)) + p t (B t (v t - u t)) := map_add _ _ _
    show q t (y t - x t) + p t (A t (y t - x t) + B t (v t - u t))
      = - D t (y t - x t, v t - u t)
    rw [h5, h2, h4]
    linarith
  -- fundamental theorem of calculus
  have hftc : ∫ t in a..b, - d t = p b (y b - x b) - p a (y a - x a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => p t (y t - x t)) ?_ hd.neg
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hg t ht
  have hd' : ∫ t in a..b, d t = - p b (y b - x b) := by
    rw [intervalIntegral.integral_neg] at hftc
    rw [hi, sub_self, map_zero] at hftc
    linarith
  have hr : IntervalIntegrable r MeasureTheory.volume a b := (hk.sub hl).sub hd
  have hrint : ∫ t in a..b, r t
      = (∫ t in a..b, k t) - (∫ t in a..b, l t) - ∫ t in a..b, d t := by
    have e1 : ∫ t in a..b, (k t - l t - d t)
        = (∫ t in a..b, (k t - l t)) - ∫ t in a..b, d t :=
      intervalIntegral.integral_sub (hk.sub hl) hd
    have e2 : ∫ t in a..b, (k t - l t) = (∫ t in a..b, k t) - ∫ t in a..b, l t :=
      intervalIntegral.integral_sub hk hl
    show ∫ t in a..b, (k t - l t - d t) = _
    rw [e1, e2]
  have hmain : gap = (∫ t in a..b, r t) + s := by
    show ((∫ t in a..b, k t) + F (y b)) - ((∫ t in a..b, l t) + F (x b))
      = (∫ t in a..b, r t) + (F (y b) - F (x b) - p b (y b - x b))
    rw [hrint, hd']
    ring
  refine ⟨hmain, ?_⟩
  intro lo up hlo hup h
  have h1 := intervalIntegral.integral_mono_on hab hlo hr (fun t ht => (h t ht).1)
  have h2 := intervalIntegral.integral_mono_on hab hr hup (fun t ht => (h t ht).2)
  constructor <;> linarith
