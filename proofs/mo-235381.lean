import OMAStatements.S_mo_235381
import Mathlib

/-!
For a test function `u` (smooth, compact support, `∫ u^2 = 1`) the potential terms satisfy
`∫ V u^2 ≤ ∫ W u^2 + ‖V - W‖` and `∫ V u^2 ≥ -‖V‖`, pointwise from `|V x - W x| ≤ ‖V - W‖`.
The gradient term is the same on both sides and nonnegative, so the energy sets are bounded
below and `ground V - ‖V - W‖` is a lower bound of the `W`-energies. Symmetrize.
-/

open scoped BoundedContinuousFunction in
open MeasureTheory OMA.S_mo_235381 in
theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by
  intro n hne
  have hmem : ∀ u, u ∈ tests n →
      ContDiff ℝ ⊤ u ∧ HasCompactSupport u ∧ (∫ x, u x ^ 2) = 1 := fun u hu => hu
  have hsq : ∀ u, u ∈ tests n → Integrable (fun x => u x ^ 2) := by
    intro u hu
    refine Continuous.integrable_of_hasCompactSupport ((hmem u hu).1.continuous.pow 2) ?_
    refine (hmem u hu).2.1.mono ?_
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h
    apply hx
    simp [h]
  have hint : ∀ (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (u), u ∈ tests n →
      Integrable (fun x => V x * u x ^ 2) := by
    intro V u hu
    refine Continuous.integrable_of_hasCompactSupport
      (V.continuous.mul ((hmem u hu).1.continuous.pow 2)) ?_
    refine (hmem u hu).2.1.mono ?_
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h
    apply hx
    simp [h]
  have key : ∀ (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (u), u ∈ tests n →
      ∫ x, V x * u x ^ 2 ≤ (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
    intro V W u hu
    have h1 : ∫ x, V x * u x ^ 2 ≤ ∫ x, (W x * u x ^ 2 + ‖V - W‖ * u x ^ 2) := by
      refine integral_mono (hint V u hu) ((hint W u hu).add ((hsq u hu).const_mul _)) ?_
      intro x
      have h0 := (V - W).norm_coe_le_norm x
      rw [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply] at h0
      have h2 : V x ≤ W x + ‖V - W‖ := by linarith [(abs_le.mp h0).2]
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (u x))
      linarith
    rw [integral_add (hint W u hu) ((hsq u hu).const_mul _), integral_const_mul,
      (hmem u hu).2.2, mul_one] at h1
    exact h1
  have low : ∀ (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (u), u ∈ tests n →
      -‖V‖ ≤ ∫ x, V x * u x ^ 2 := by
    intro V u hu
    have h1 : ∫ x, -‖V‖ * u x ^ 2 ≤ ∫ x, V x * u x ^ 2 := by
      refine integral_mono ((hsq u hu).const_mul _) (hint V u hu) ?_
      intro x
      have h0 := V.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at h0
      exact mul_le_mul_of_nonneg_right (abs_le.mp h0).1 (sq_nonneg (u x))
    rw [integral_const_mul, (hmem u hu).2.2, mul_one] at h1
    exact h1
  have hbdd : ∀ V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ,
      BddBelow ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
        (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' tests n) := by
    intro V
    refine ⟨-‖V‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    show -‖V‖ ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2
    have h0 : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun x => by positivity
    linarith [low V u hu]
  have hle : ∀ V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ, ground n V ≤ ground n W + ‖V - W‖ := by
    intro V W
    have h : ground n V - ‖V - W‖ ≤ ground n W := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      show ground n V - ‖V - W‖ ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, W x * u x ^ 2
      have h1 : ground n V ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2 :=
        csInf_le (hbdd V) ⟨u, hu, rfl⟩
      linarith [key V W u hu]
    linarith
  intro V W
  have h1 := hle V W
  have h2 := hle W V
  rw [norm_sub_rev] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith
