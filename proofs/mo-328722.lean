import OMAStatements.S_mo_328722
import Mathlib

open MeasureTheory Set

theorem OMA.int328722 (a b c : ℝ) (hab : a < b) :
    ∫ y in Ioo a b, (Real.exp (-y) + c) = (Real.exp (-a) - Real.exp (-b)) + c * (b - a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hder : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun y => -Real.exp (-y) + c * y) (Real.exp (-y) + c) y := by
    intro y _
    have h1 : HasDerivAt (fun y => -Real.exp (-y) + c * y)
        (-(Real.exp (-y) * -1) + c * 1) y :=
      ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).neg.add
        ((hasDerivAt_id' y).const_mul c)
    have e : -(Real.exp (-y) * -1) + c * 1 = Real.exp (-y) + c := by ring
    rw [e] at h1
    exact h1
  have hint : IntervalIntegrable (fun y => Real.exp (-y) + c) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hexp : ∀ y : ℝ, Real.exp (-y) * Real.exp y = 1 := by
    intro y
    rw [← Real.exp_add]
    simp
  constructor
  · rintro ⟨f, hf, heq⟩ hlam
    have hfi : Integrable f (volume.restrict (Ioo a b)) := hf.integrable hp
    obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ∫ y in Ioo a b, Real.exp (-y) * f y := ⟨_, rfl⟩
    have hpull : ∀ x : ℝ, ∫ y in Ioo a b, Real.exp (x - y) * f y = Real.exp x * K := by
      intro x
      have e : (fun y => Real.exp (x - y) * f y)
          = fun y => Real.exp x * (Real.exp (-y) * f y) := by
        funext y
        rw [sub_eq_add_neg, Real.exp_add]
        ring
      rw [e, integral_const_mul, hKdef]
    have hfae : ∀ᵐ x ∂(volume.restrict (Ioo a b)), f x = 1 + lam * K * Real.exp x := by
      filter_upwards [heq] with x hx
      rw [hpull] at hx
      linarith
    have h1 : K = ∫ y in Ioo a b, (Real.exp (-y) + lam * K) := by
      conv_lhs => rw [hKdef]
      apply integral_congr_ae
      filter_upwards [hfae] with y hy
      rw [hy]
      linear_combination (lam * K) * hexp y
    rw [OMA.int328722 a b (lam * K) hab] at h1
    have h2 : lam * K * (b - a) = K := by
      rw [hlam]
      field_simp
    have h3 : Real.exp (-a) = Real.exp (-b) := by linarith
    have h4 := Real.exp_injective h3
    linarith
  · intro hlam
    have hden : 1 - lam * (b - a) ≠ 0 := by
      intro h
      apply hlam
      rw [eq_div_iff hba]
      linarith
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K * (1 - lam * (b - a)) = Real.exp (-a) - Real.exp (-b) :=
      ⟨_, div_mul_cancel₀ _ hden⟩
    have hKeq : (Real.exp (-a) - Real.exp (-b)) + lam * K * (b - a) = K := by
      linear_combination (-1 : ℝ) * hK
    refine ⟨fun x => 1 + lam * K * Real.exp x, ?_, ?_⟩
    · refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (1 + |lam * K| * Real.exp b) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_pos (Real.exp_pos x)]
      have h5 : Real.exp x ≤ Real.exp b := Real.exp_le_exp.2 hx.2.le
      nlinarith [abs_nonneg (lam * K), mul_le_mul_of_nonneg_left h5 (abs_nonneg (lam * K))]
    · refine Filter.Eventually.of_forall fun x => ?_
      show (1 + lam * K * Real.exp x)
        - lam * (∫ y in Ioo a b, Real.exp (x - y) * (1 + lam * K * Real.exp y)) = 1
      have hint : ∫ y in Ioo a b, Real.exp (x - y) * (1 + lam * K * Real.exp y)
          = Real.exp x * K := by
        have e : (fun y => Real.exp (x - y) * (1 + lam * K * Real.exp y))
            = fun y => Real.exp x * (Real.exp (-y) + lam * K) := by
          funext y
          rw [sub_eq_add_neg, Real.exp_add]
          linear_combination (Real.exp x * (lam * K)) * hexp y
        rw [e, integral_const_mul, OMA.int328722 a b (lam * K) hab, hKeq]
      rw [hint]
      ring
