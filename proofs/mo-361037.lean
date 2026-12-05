import OMAStatements.S_mo_361037
import Mathlib

/-!
Both claims have the same shape: if w₁ * r = w on (0, 1) and the integral I of f * w₁ is nonzero,
then normalizing (f * w₁ / I) * r gives f * w / J, because its integral is J / I (the measure is
restricted to (0, 1), so the integrand can be rewritten pointwise there).
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_361037.main := by
  intro f
  have key : ∀ (w w₁ r : ℝ → ℝ), (∀ x ∈ Ioo (0 : ℝ) 1, w₁ x * r x = w x) →
      (∫ x in Ioo (0 : ℝ) 1, f x * w₁ x) ≠ 0 → ∀ s ∈ Ioo (0 : ℝ) 1,
      f s * w s / (∫ x in Ioo (0 : ℝ) 1, f x * w x) =
        (f s * w₁ s / (∫ x in Ioo (0 : ℝ) 1, f x * w₁ x) * r s) /
          ∫ x in Ioo (0 : ℝ) 1, f x * w₁ x / (∫ y in Ioo (0 : ℝ) 1, f y * w₁ y) * r x := by
    intro w w₁ r h hI s hs
    have h2 : (∫ x in Ioo (0 : ℝ) 1, f x * w₁ x / (∫ y in Ioo (0 : ℝ) 1, f y * w₁ y) * r x) =
        ∫ x in Ioo (0 : ℝ) 1, f x * w x / (∫ y in Ioo (0 : ℝ) 1, f y * w₁ y) := by
      refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
      rw [← h x hx]
      ring
    have h3 : f s * w₁ s / (∫ x in Ioo (0 : ℝ) 1, f x * w₁ x) * r s =
        f s * w s / (∫ x in Ioo (0 : ℝ) 1, f x * w₁ x) := by
      rw [← h s hs]
      ring
    rw [h2, integral_div, h3, div_div_div_cancel_right₀ hI]
  refine ⟨fun lam k _ hI s hs => key (fun x => Real.exp (-lam * x) * x ^ k)
      (fun x => Real.exp (-lam * x) * x ^ 1) (fun x => x ^ k / x) (fun x hx => ?_) hI s hs,
    fun n k _ _ hI s hs => key (fun x => x ^ k * (1 - x) ^ (n - k))
      (fun x => x ^ 1 * (1 - x) ^ (n - 1))
      (fun x => x ^ k * (1 - x) ^ (n - k) / (x * (1 - x) ^ (n - 1))) (fun x hx => ?_) hI s hs⟩
  · have hx0 : x ≠ 0 := hx.1.ne'
    field_simp
  · have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : (1 - x) ^ (n - 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx.2.ne')
    field_simp
