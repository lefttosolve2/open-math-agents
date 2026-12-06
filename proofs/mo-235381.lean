import OMAStatements.S_mo_235381
import Mathlib

/-!
# Proof of MathOverflow 235381 (Lipschitz dependence of ground state energy on bounded potential)

For any normalized smooth compactly supported test function `u ∈ tests n`, pointwise
`V x - W x ≤ ‖V - W‖` and `u x ^ 2 ≥ 0` give
`∫ V * u^2 ≤ ∫ W * u^2 + ‖V - W‖` since `∫ u^2 = 1`, while `∫ ‖fderiv ℝ u‖^2 ≥ 0` and
`V x ≥ -‖V‖` show the Rayleigh quotient set is bounded below by `-‖V‖`.
Taking infima via `csInf_le` and `le_csInf` yields `|ground n V - ground n W| ≤ ‖V - W‖`.
-/

namespace OMA.P_mo_235381

open OMA.S_mo_235381
open MeasureTheory Set
open scoped BoundedContinuousFunction

private lemma u_sq_integrable {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ tests n) :
    Integrable (fun x => u x ^ 2) :=
  Continuous.integrable_of_hasCompactSupport (hu.1.continuous.pow 2)
    (hu.2.1.mono fun x hx => by
      simp only [Function.mem_support, ne_eq, sq_eq_zero_iff] at hx ⊢
      exact hx)

private lemma mul_u_sq_integrable {n : ℕ} (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ tests n) :
    Integrable (fun x => V x * u x ^ 2) :=
  Continuous.integrable_of_hasCompactSupport (V.continuous.mul (hu.1.continuous.pow 2))
    (hu.2.1.mono fun x hx => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, sq_eq_zero_iff, not_or] at hx ⊢
      exact hx.2)

private lemma rayleigh_bddBelow {n : ℕ} (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    BddBelow ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
      (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' tests n) := by
  refine ⟨-‖V‖, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h1 : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h2 : -‖V‖ ≤ ∫ x, V x * u x ^ 2 := by
    have hpt : ∀ x, (-‖V‖) * u x ^ 2 ≤ V x * u x ^ 2 := fun x => by
      have hVx : |V x| ≤ ‖V‖ := by simpa [Real.norm_eq_abs] using V.norm_coe_le_norm x
      have hVlow : -‖V‖ ≤ V x := (abs_le.mp hVx).1
      exact mul_le_mul_of_nonneg_right hVlow (sq_nonneg _)
    calc -‖V‖ = (-‖V‖) * ∫ x, u x ^ 2 := by rw [hu.2.2, mul_one]
      _ = ∫ x, (-‖V‖) * u x ^ 2 := (integral_const_mul (-‖V‖) _).symm
      _ ≤ ∫ x, V x * u x ^ 2 :=
          integral_mono ((u_sq_integrable hu).const_mul (-‖V‖)) (mul_u_sq_integrable V hu) hpt
  linarith

private lemma ground_sub_le {n : ℕ} (hne : (tests n).Nonempty)
    (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    ground n V ≤ ground n W + ‖V - W‖ := by
  have hle : ground n V - ‖V - W‖ ≤ ground n W := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hV_le : (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2 ≤
        (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ((∫ x, W x * u x ^ 2) + ‖V - W‖) := by
      have hpt : ∀ x, V x * u x ^ 2 ≤ W x * u x ^ 2 + ‖V - W‖ * u x ^ 2 := fun x => by
        have hdiff : V x - W x ≤ ‖V - W‖ := by
          have h1 : |(V - W) x| ≤ ‖V - W‖ := by
            simpa [Real.norm_eq_abs] using (V - W).norm_coe_le_norm x
          exact le_trans (le_abs_self _) (by simpa using h1)
        have := mul_le_mul_of_nonneg_right hdiff (sq_nonneg (u x))
        linarith
      have hint : ∫ x, V x * u x ^ 2 ≤ (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
        calc ∫ x, V x * u x ^ 2
            ≤ ∫ x, (W x * u x ^ 2 + ‖V - W‖ * u x ^ 2) :=
              integral_mono (mul_u_sq_integrable V hu)
                ((mul_u_sq_integrable W hu).add ((u_sq_integrable hu).const_mul ‖V - W‖)) hpt
          _ = (∫ x, W x * u x ^ 2) + ∫ x, ‖V - W‖ * u x ^ 2 :=
              integral_add (mul_u_sq_integrable W hu) ((u_sq_integrable hu).const_mul ‖V - W‖)
          _ = (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
              rw [integral_const_mul, hu.2.2, mul_one]
      linarith
    have hinf : ground n V ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2 :=
      csInf_le (rayleigh_bddBelow V) ⟨u, hu, rfl⟩
    linarith
  linarith

theorem proof_main : ∀ (n : ℕ), (tests n).Nonempty →
    ∀ V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ, |ground n V - ground n W| ≤ ‖V - W‖ := by
  intro n hne V W
  have h1 := ground_sub_le hne V W
  have h2 := ground_sub_le hne W V
  rw [norm_sub_rev] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end OMA.P_mo_235381

theorem OMA.solution : type_of% @OMA.S_mo_235381.main := @OMA.P_mo_235381.proof_main
