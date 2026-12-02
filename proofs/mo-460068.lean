import OMAStatements.S_mo_460068
import Mathlib

/-!
For each fixed `y`, apply the assumed Hardy inequality to the translate `ψ(· + y)`: by translation
invariance of Lebesgue measure, `∫ ψ(x)²/|x - y|² dx ≤ K ∫ |∇ψ|²`. Multiply by `φ(y)² ≥ 0` and
integrate in `y`; the right side is integrable since `φ` is continuous with compact support.
-/

open OMA.S_mo_460068 MeasureTheory

namespace OMA.P_mo_460068

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem final : ∀ K : ℝ,
    (∀ ψ : E3 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ →
      ∫ x, ψ x ^ 2 / ‖x‖ ^ 2 ≤ K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2) →
    ∀ ψ φ : E3 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ y, ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2
        ≤ K * ∫ y, ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 := by
  intro K hH ψ φ hψ hψc hφ hφc
  set B := ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 with hB
  clear_value B
  have hpt : ∀ y : E3, ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2 ≤ φ y ^ 2 * (K * B) := by
    intro y
    have h1 : (fun x => ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2) =
        fun x => φ y ^ 2 * (ψ x ^ 2 / ‖x - y‖ ^ 2) := by
      funext x; ring
    rw [h1, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h2 : ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 = ∫ z, ψ (z + y) ^ 2 / ‖z‖ ^ 2 := by
      rw [← integral_add_right_eq_self (fun x => ψ x ^ 2 / ‖x - y‖ ^ 2) y]
      simp only [add_sub_cancel_right]
    rw [h2]
    have hψ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ψ (z + y)) :=
      hψ.comp (contDiff_id.add contDiff_const)
    have hψc' : HasCompactSupport (fun z => ψ (z + y)) :=
      hψc.comp_homeomorph (Homeomorph.addRight y)
    have h3 := hH _ hψ' hψc'
    have h4 : ∫ z, ‖fderiv ℝ (fun z => ψ (z + y)) z‖ ^ 2 = B := by
      simp only [fderiv_comp_add_right]
      rw [hB, integral_add_right_eq_self (fun x => ‖fderiv ℝ ψ x‖ ^ 2) y]
    rw [h4] at h3
    exact h3
  have hrhs : ∀ y : E3, ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 = B * φ y ^ 2 := by
    intro y; rw [integral_mul_const, hB]
  simp_rw [hrhs]
  have hint : Integrable (fun y : E3 => φ y ^ 2 * (K * B)) := by
    have hc : Continuous (fun y : E3 => φ y ^ 2 * (K * B)) :=
      (hφ.continuous.pow 2).mul continuous_const
    refine hc.integrable_of_hasCompactSupport ?_
    have e : (fun y : E3 => φ y ^ 2 * (K * B)) = φ * (fun y => φ y * (K * B)) := by
      funext y; simp only [Pi.mul_apply]; ring
    rw [e]
    exact hφc.mul_right
  calc ∫ y, ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2
      ≤ ∫ y, φ y ^ 2 * (K * B) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
          integral_nonneg fun x => by positivity) hint (Filter.Eventually.of_forall hpt)
    _ = K * ∫ y, B * φ y ^ 2 := by
        have e : ∀ y : E3, φ y ^ 2 * (K * B) = K * (B * φ y ^ 2) := fun y => by ring
        simp_rw [e]
        exact integral_const_mul K _

end OMA.P_mo_460068

theorem OMA.solution : type_of% @OMA.S_mo_460068.main :=
  OMA.P_mo_460068.final
