import OMAStatements.S_mo_317021
import Mathlib

namespace OMA.X_mo_317021

open MeasureTheory Set Filter Topology

lemma primitive_continuous {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    ContinuousOn (fun t : ℝ => ∫ x in (0 : ℝ)..t, g x) (Icc 0 1) := by
  simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
    (intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc)

lemma energy_zero (g A : ℝ → ℝ) (hg : Measurable g) (hgi : IntervalIntegrable g volume 0 1)
    (hA : ContinuousOn A (Icc 0 1)) (hAp : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < A t)
    (he : ∀ t ∈ Ioc (0 : ℝ) 1, g t * A t + ∫ x in (0 : ℝ)..t, g x = 0) :
    ∀ t ∈ Ioc (0 : ℝ) 1, g t = 0 := by
  let H : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, g x
  have hH : ContinuousOn H (Icc 0 1) := primitive_continuous hgi
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt H (g t) t := by
    have hti : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hnh : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    have hcont : ContinuousAt (fun s => -H s / A s) t :=
      ((hH.continuousAt hnh).neg.div (hA.continuousAt hnh) (hAp t hti).ne')
    have hg' : ContinuousAt g t := by
      apply hcont.congr
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hsi : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      apply (div_eq_iff (hAp s hsi).ne').mpr
      exact (eq_neg_of_add_eq_zero_left (he s hsi)).symm
    apply intervalIntegral.integral_hasDerivAt_right _ (hg.stronglyMeasurable.stronglyMeasurableAtFilter) hg'
    apply hgi.mono_set
    rw [uIcc_of_le ht.1.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_right ht.2.le
  have ha : AntitoneOn (fun t => H t ^ 2) (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hH.pow 2)
    · rw [interior_Icc]
      exact fun t ht => ((hd t ht).pow 2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hti : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have heq : g t * A t = -H t := eq_neg_of_add_eq_zero_left (he t hti)
      have hg' : g t = -H t / A t := (eq_div_iff (hAp t hti).ne').mpr heq
      rw [((hd t ht).pow 2).deriv, hg']
      change 2 * H t ^ (2 - 1) * (-H t / A t) ≤ 0
      have hp : 0 ≤ H t ^ 2 / A t := div_nonneg (sq_nonneg _) (hAp t hti).le
      rw [show 2 * H t ^ (2 - 1) * (-H t / A t) = -(2 * (H t ^ 2 / A t)) by norm_num; ring]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) hp)
  intro t ht
  have hz : H 0 = 0 := by simp [H]
  have hh := ha (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) ⟨ht.1.le, ht.2⟩ ht.1.le
  simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
  have hHt : H t = 0 := by nlinarith [sq_nonneg (H t)]
  have h := he t ht
  change g t * A t + H t = 0 at h
  rw [hHt, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (hAp t ht).ne'

end OMA.X_mo_317021

open OMA.X_mo_317021 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_317021.main := by
  intro c b f hc hmf hfi h
  let g : ℝ → ℝ := fun x => Real.exp (-b * x) * f x
  let A : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, Real.exp (b * x)
  have hgc : Continuous fun x : ℝ => Real.exp (-b * x) := by fun_prop
  have hAc : Continuous fun x : ℝ => Real.exp (b * x) := by fun_prop
  have hgi : IntervalIntegrable g volume 0 1 := hfi.continuousOn_mul hgc.continuousOn
  have hA : ContinuousOn A (Icc 0 1) := primitive_continuous (hAc.intervalIntegrable 0 1)
  have hAp (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < A t :=
    intervalIntegral.integral_pos ht.1 hAc.continuousOn (fun _ _ => (Real.exp_pos _).le)
      ⟨0, ⟨le_rfl, ht.1.le⟩, Real.exp_pos _⟩
  have he (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : g t * A t + ∫ s in (0 : ℝ)..t, g s = 0 := by
    have h₁ : c * Real.exp (b * t) ≠ 0 := mul_ne_zero hc (Real.exp_ne_zero _)
    refine (mul_eq_zero.mp (show (c * Real.exp (b * t)) *
      (g t * A t + ∫ s in (0 : ℝ)..t, g s) = 0 from ?_)).resolve_left h₁
    have hfirst : (c * Real.exp (b * t)) * (g t * A t) =
        f t * ∫ s in (0 : ℝ)..t, c * Real.exp (b * s) := by
      rw [intervalIntegral.integral_const_mul]
      have hp : Real.exp (b * t) * Real.exp (-b * t) = 1 := by
        rw [← Real.exp_add, show b * t + -b * t = 0 by ring, Real.exp_zero]
      change (c * Real.exp (b * t)) * (Real.exp (-b * t) * f t * A t) = f t * (c * A t)
      linear_combination c * f t * A t * hp
    have hsecond : (c * Real.exp (b * t)) * (∫ s in (0 : ℝ)..t, g s) =
        ∫ s in (0 : ℝ)..t, c * Real.exp (b * (t - s)) * f s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      change (c * Real.exp (b * t)) * (Real.exp (-b * s) * f s) =
        c * Real.exp (b * (t - s)) * f s
      rw [show b * (t - s) = b * t + (-b) * s by ring, Real.exp_add]
      ring
    rw [mul_add, hfirst, hsecond]
    exact h t ht
  intro t ht
  have hz := energy_zero g A (hgc.measurable.mul hmf) hgi hA hAp he t ht
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _)
