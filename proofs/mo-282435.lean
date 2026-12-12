import OMAStatements.S_mo_282435
import Mathlib

/-!
Take x = 1/2 and y = 0. The two relations give f (w + 1) = f w and f (w + I) = -f w, so
f ^ 2 is doubly periodic, hence bounded (its values are those on a compact square). Then f
itself is bounded, so constant by Liouville, and f I = -f 0 forces f 0 = 0, a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282435.main) := by
  intro h
  obtain ⟨f, hf, hne, hrel⟩ := h (1/2) 0
  have hE : Complex.exp (-(2 * Real.pi * Complex.I * (1/2))) = -1 := by
    rw [show (2:ℂ) * Real.pi * Complex.I * (1/2) = Real.pi * Complex.I by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have h1 : ∀ w, f (w + 1) = f w := by
    intro w
    have e : f (w + 1) * 1 = 1 * f w := hrel false w
    linear_combination e
  have hI : ∀ w, f (w + Complex.I) = - f w := by
    intro w
    have e : f (w + Complex.I) * Complex.exp (-(2 * Real.pi * Complex.I * (1/2))) =
        Complex.exp (-(2 * Real.pi * Complex.I * 0)) * f w := hrel true w
    rw [hE, mul_zero, neg_zero, Complex.exp_zero] at e
    linear_combination -e
  have pg1 : Function.Periodic (fun w => f w ^ 2) 1 := fun w => by simp only [h1]
  have pgI : Function.Periodic (fun w => f w ^ 2) Complex.I := fun w => by simp only [hI, neg_sq]
  have hfc := hf.continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
    (f := fun w => f w ^ 2) (by fun_prop)
  have hbd : ∀ w, ‖f w ^ 2‖ ≤ C := by
    intro w
    have e1 : f (w + ((-⌊w.re⌋ : ℤ) : ℂ) * 1) ^ 2 = f w ^ 2 := pg1.int_mul _ w
    have e2 : f (w + ((-⌊w.re⌋ : ℤ) : ℂ) * 1 + ((-⌊w.im⌋ : ℤ) : ℂ) * Complex.I) ^ 2 =
        f (w + ((-⌊w.re⌋ : ℤ) : ℂ) * 1) ^ 2 := pgI.int_mul _ _
    have hre : (w + ((-⌊w.re⌋ : ℤ) : ℂ) * 1 + ((-⌊w.im⌋ : ℤ) : ℂ) * Complex.I).re =
        Int.fract w.re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Int.cast_neg,
        Complex.neg_re, Complex.neg_im]
      rw [Int.fract]
      ring
    have him : (w + ((-⌊w.re⌋ : ℤ) : ℂ) * 1 + ((-⌊w.im⌋ : ℤ) : ℂ) * Complex.I).im =
        Int.fract w.im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Int.cast_neg,
        Complex.neg_re, Complex.neg_im]
      rw [Int.fract]
      ring
    rw [← e1, ← e2]
    apply hC
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hre, him, abs_of_nonneg (Int.fract_nonneg _), abs_of_nonneg (Int.fract_nonneg _)]
    linarith [Int.fract_lt_one w.re, Int.fract_lt_one w.im]
  have hb : Bornology.IsBounded (Set.range f) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C + 1, ?_⟩
    rintro _ ⟨w, rfl⟩
    have h2 := hbd w
    rw [norm_pow] at h2
    nlinarith [sq_nonneg (‖f w‖ - 1/2)]
  have hc := hf.apply_eq_apply_of_bounded hb (0 + Complex.I) 0
  rw [hI] at hc
  exact hne 0 (by linear_combination (-1/2 : ℂ) * hc)
