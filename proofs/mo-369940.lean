import OMAStatements.S_mo_369940
import Mathlib.Tactic.Ring

open MeasureTheory Set Function

theorem OMA.solution : type_of% @OMA.S_mo_369940.main := by
  intro X Y _ _ μ ν _ _ K u tail mass ik dom col
  have est (t : ℝ) (ht : 0 < t) :
      t * μ.real {x | 2*t*ν.real univ ≤ u x} ≤ tail t := by
    let H := fun x y => max (K x y - t) 0
    have ih : Integrable (uncurry H) (μ.prod ν) :=
      (ik.sub (integrable_const t)).pos_part
    let g := fun x => ∫ y, H x y ∂ν
    have nonneg : 0 ≤ᵐ[μ] g := by
      filter_upwards with x
      exact integral_nonneg (fun _ => le_max_right _ _)
    have inc : {x | 2*t*ν.real univ ≤ u x} ≤ᵐ[μ] {x | t*ν.real univ ≤ g x} := by
      filter_upwards [dom,ik.prod_right_ae,ih.prod_right_ae] with x hd hx hxh
      intro hu
      change 2*t*ν.real univ ≤ u x at hu
      change t*ν.real univ ≤ g x
      have h : (∫ y, K x y ∂ν) ≤ ∫ y, H x y + t ∂ν :=
        integral_mono hx (hxh.add (integrable_const t))
          (fun y => sub_le_iff_le_add.mp (le_max_left (K x y-t) 0))
      change Integrable (H x) ν at hxh
      rw [integral_add hxh (integrable_const t), integral_const, smul_eq_mul] at h
      change (∫ y, K x y ∂ν) ≤ g x + ν.real univ * t at h
      linarith
    have comp := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae inc)
    have mark := mul_meas_ge_le_integral_of_nonneg nonneg ih.integral_prod_left
      (t*ν.real univ)
    have high : (∫ x, g x ∂μ) ≤ ν.real univ * tail t := by
      unfold g
      rw [integral_integral_swap ih]
      have h := integral_mono_ae ih.integral_prod_right (integrable_const (tail t)) (col t ht)
      simpa only [integral_const,smul_eq_mul,uncurry] using h
    apply le_of_mul_le_mul_left _ mass
    have h := mul_le_mul_of_nonneg_left comp (mul_pos ht mass).le
    exact (by rw [mul_left_comm, ← mul_assoc]; exact h.trans (mark.trans high))
  refine ⟨est,?_⟩
  intro p C bound t ht
  rw [show t^p = t^(p-1)*t by rw [Real.rpow_sub_one ht.ne',div_mul_cancel₀ _ ht.ne'],mul_assoc]
  exact (mul_le_mul_of_nonneg_left (est t ht) (Real.rpow_nonneg ht.le _)).trans (bound t ht)
