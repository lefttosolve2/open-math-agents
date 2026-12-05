import OMAStatements.S_mo_157293
import Mathlib
open MeasureTheory OMA.S_mo_157293

theorem OMA.solution : type_of% @OMA.S_mo_157293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ μ _ q hq h0 hmul
    have hn : ∀ x, q x ≠ 0 := by
      intro x hx
      have h := hmul x (-x)
      simp [hx, h0] at h
    refine ⟨hn, ?_, ?_, ?_⟩
    · intro f hf hs
      exact (hf.mul (hq.comp continuous_neg)).integrable_of_hasCompactSupport hs.mul_right
    · intro f g hf hsf hg hsg a b
      have hi : Integrable (fun x => f x * q (-x)) μ :=
        (hf.mul (hq.comp continuous_neg)).integrable_of_hasCompactSupport hsf.mul_right
      have hj : Integrable (fun x => g x * q (-x)) μ :=
        (hg.mul (hq.comp continuous_neg)).integrable_of_hasCompactSupport hsg.mul_right
      simp only [laplace]
      simp_rw [add_mul, mul_assoc]
      rw [integral_add (hi.const_mul a) (hj.const_mul b), integral_const_mul,
        integral_const_mul]
    · intro hu f
      apply integral_congr_ae
      filter_upwards with x
      congr 1
      apply mul_left_cancel₀ (hn x)
      rw [← hmul, add_neg_cancel, h0]
      change 1 = q x * (starRingEnd ℂ) (q x)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      norm_num
  · intro n z
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold weight
      fun_prop
    · simp [weight]
    · intro x y
      simp [weight, mul_add, Finset.sum_add_distrib, Complex.exp_add]
    · intro f
      simp [laplace, weight, Finset.sum_neg_distrib]
  · intro s f
    simp [laplace]
