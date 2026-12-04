import OMAStatements.S_mo_230963
import Mathlib

/-!
With s = sqrt lam and S = sinh (s L / 2) > 0, the function is c * cosh (s (x - L/2)) with c = α / (s S).
Its derivatives are computed with `HasDerivAt.cosh` and `HasDerivAt.sinh`; s * s = lam gives the ODE.
The boundary values follow from sinh (-y) = -sinh y, the maximum from `Real.cosh_le_cosh`, and the last
claim from the continuity of sinh at 0 together with cosh ≥ 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230963.main := by
  intro lam L α hlam hL hα
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hS : 0 < Real.sinh (Real.sqrt lam * L / 2) :=
    Real.sinh_pos_iff.mpr (by positivity)
  have hsS : Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2) ≠ 0 := (mul_pos hs hS).ne'
  have hd1 : ∀ x : ℝ, HasDerivAt (OMA.S_mo_230963.u lam L α)
      (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.sinh (Real.sqrt lam * (x - L / 2)) * (Real.sqrt lam * 1))) x := fun x =>
    ((((hasDerivAt_id' x).sub_const (L / 2)).const_mul (Real.sqrt lam)).cosh).const_mul
      (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)))
  have hD1 : deriv (OMA.S_mo_230963.u lam L α) = fun x =>
      α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.sinh (Real.sqrt lam * (x - L / 2)) * (Real.sqrt lam * 1)) := by
    funext x
    exact (hd1 x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (fun x => α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.sinh (Real.sqrt lam * (x - L / 2)) * (Real.sqrt lam * 1)))
      (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.cosh (Real.sqrt lam * (x - L / 2)) * (Real.sqrt lam * 1) * (Real.sqrt lam * 1))) x :=
    fun x =>
    (((((hasDerivAt_id' x).sub_const (L / 2)).const_mul (Real.sqrt lam)).sinh).mul_const
      (Real.sqrt lam * 1)).const_mul (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)))
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  have harg0 : Real.sqrt lam * (0 - L / 2) = -(Real.sqrt lam * L / 2) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hD1, (hd2 x).deriv]
    unfold OMA.S_mo_230963.u
    linear_combination (-(α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
      Real.cosh (Real.sqrt lam * (x - L / 2)))) * hsq
  · rw [(hd1 0).deriv, harg0, Real.sinh_neg]
    linear_combination α * mul_inv_cancel₀ hsS
  · have hargL : Real.sqrt lam * (L - L / 2) = Real.sqrt lam * L / 2 := by ring
    rw [(hd1 L).deriv, hargL]
    linear_combination α * mul_inv_cancel₀ hsS
  · intro x hx
    unfold OMA.S_mo_230963.u
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hα.le (mul_pos hs hS).le)
    rw [Real.cosh_le_cosh, abs_of_nonpos (a := Real.sqrt lam * (0 - L / 2)) (by nlinarith [mul_pos hs hL]), abs_le]
    constructor
    · nlinarith [mul_nonneg hs.le hx.1]
    · nlinarith [mul_nonneg hs.le (sub_nonneg.2 hx.2)]
  · unfold OMA.S_mo_230963.u
    rw [harg0, Real.cosh_neg]
    ring
  · unfold OMA.S_mo_230963.u
    rw [Real.sqrt_one]
    have h1 : (1 : ℝ) * (0 - 1 / 2) = -(1 * 1 / 2) := by ring
    rw [h1, Real.cosh_neg]
    have key : ∀ S C : ℝ, 0 < S → S < C → 1 / (1 * S) * C > 1 := fun S C hS0 h => by
      rw [show 1 / (1 * S) * C = C / S by ring]
      exact (one_lt_div hS0).mpr h
    exact key _ _ (Real.sinh_pos_iff.mpr (by norm_num)) (Real.sinh_lt_cosh _)
  · intro lam' α' hlam' hα' M
    have hs' : 0 < Real.sqrt lam' := Real.sqrt_pos.mpr hlam'
    have hA : 0 < α' / Real.sqrt lam' := div_pos hα' hs'
    have hM1 : 0 < |M| + 1 := by positivity
    have hε : 0 < α' / Real.sqrt lam' / (|M| + 1) := div_pos hA hM1
    obtain ⟨δ, hδ, hδε⟩ :=
      Metric.continuousAt_iff.mp (Real.continuous_sinh.continuousAt (x := 0)) _ hε
    have hδ2 : 0 < δ / 2 := by positivity
    have hsm := hδε (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ2]; linarith)
    have hSpos : 0 < Real.sinh (δ / 2) := Real.sinh_pos_iff.mpr hδ2
    rw [Real.dist_eq, Real.sinh_zero, sub_zero, abs_of_pos hSpos] at hsm
    refine ⟨δ / Real.sqrt lam', div_pos hδ hs', ?_⟩
    have hT : Real.sqrt lam' * (δ / Real.sqrt lam') / 2 = δ / 2 := by
      linear_combination (δ / 2) * mul_inv_cancel₀ hs'.ne'
    have hεeq : (|M| + 1) * (α' / Real.sqrt lam' / (|M| + 1)) = α' / Real.sqrt lam' := by
      linear_combination (α' / Real.sqrt lam') * mul_inv_cancel₀ hM1.ne'
    rw [hT, show α' / Real.sqrt lam' * (Real.cosh (δ / 2) / Real.sinh (δ / 2)) =
      α' / Real.sqrt lam' * Real.cosh (δ / 2) / Real.sinh (δ / 2) by ring, lt_div_iff₀ hSpos]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) hSpos.le,
      mul_lt_mul_of_pos_left hsm hM1,
      mul_le_mul_of_nonneg_left (Real.one_le_cosh (δ / 2)) hA.le]
