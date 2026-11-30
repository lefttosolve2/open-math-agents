import Mathlib

/-!
# Functional inequality for locally integrable nonnegative functions

Source: https://mathoverflow.net/questions/361284

Status: known result (MathOverflow, Ivan, 2020-05-25)

Let `f : [0, ∞) → [0, ∞)` be locally integrable (with `f^3` locally integrable on `[0, ∞)`)
such that `(∫ x in 0..t, f x)^2 ≥ ∫ x in 0..t, (f x)^3` for all `t > 0`.
Then for every `t > 0` and every `γ ∈ [1, 3]`,
`∫ x in 0..t, (f x) ^ γ ≤ (1 / (γ + 1)) * (2 * ∫ x in 0..t, f x) ^ ((γ + 1) / 2)`.

Conventions:
* `f : ℝ → ℝ` satisfies `0 ≤ f x` for all `x ≥ 0`.
* Local integrability of `f` and `f^3` on `[0, ∞)` is expressed by
  `IntervalIntegrable f MeasureTheory.volume 0 t` and
  `IntervalIntegrable (fun x => f x ^ 3) MeasureTheory.volume 0 t` for all `t > 0`
  (this makes the Bochner integral `∫ x in 0..t, f x ^ 3` faithful to the Lebesgue integral
  condition `(∫_0^t f)^2 ≥ ∫_0^t f^3 < ∞`).
* Real powers `a ^ γ` use `Real.rpow`.
* `main` states the claimed inequality for all `t > 0` and `γ ∈ [1, 3]`.
-/

namespace OMA.S_mo_361284

/-- If `f ≥ 0` on `[0, ∞)` has `f` and `f^3` integrable on `[0, t]` and
`(∫_0^t f)^2 ≥ ∫_0^t f^3` for all `t > 0`, then
`∫_0^t f^γ ≤ (1 / (γ + 1)) * (2 * ∫_0^t f) ^ ((γ + 1) / 2)` for all `t > 0` and `γ ∈ [1, 3]`. -/
theorem main : ∀ (f : ℝ → ℝ),
    (∀ x, 0 ≤ x → 0 ≤ f x) →
    (∀ t, 0 < t → IntervalIntegrable f MeasureTheory.volume 0 t) →
    (∀ t, 0 < t → IntervalIntegrable (fun x => f x ^ 3) MeasureTheory.volume 0 t) →
    (∀ t, 0 < t → (∫ x in (0 : ℝ)..t, f x) ^ 2 ≥ ∫ x in (0 : ℝ)..t, f x ^ 3) →
    ∀ (t γ : ℝ), 0 < t → 1 ≤ γ → γ ≤ 3 →
      (∫ x in (0 : ℝ)..t, (f x) ^ γ) ≤
        (1 / (γ + 1)) * (2 * ∫ x in (0 : ℝ)..t, f x) ^ ((γ + 1) / 2) := by
  sorry

end OMA.S_mo_361284
