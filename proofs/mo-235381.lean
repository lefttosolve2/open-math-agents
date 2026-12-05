import OMAStatements.S_mo_235381
import Mathlib

open OMA.S_mo_235381 MeasureTheory
open scoped BoundedContinuousFunction

theorem one_side (n : ℕ) (hne : (tests n).Nonempty)
    (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) : ground n V ≤ ground n W + ‖V - W‖ := by
  set E := fun (X : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) =>
    (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, X x * u x ^ 2 with hE
  have hu2 : ∀ u ∈ tests n, Integrable (fun x => u x ^ 2) := by
    intro u hu
    by_contra h
    have := hu.2.2
    rw [integral_undef h] at this
    exact zero_ne_one this
  have hmul : ∀ (X : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      u ∈ tests n → Integrable (fun x => X x * u x ^ 2) := by
    intro X u hu
    exact (hu2 u hu).bdd_mul (c := ‖X‖) X.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => X.norm_coe_le_norm x))
  have hlow : ∀ (X : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (u), u ∈ tests n → -‖X‖ ≤ E X u := by
    intro X u hu
    simp only [hE]
    have h1 : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg (fun x => sq_nonneg _)
    have h2 : (∫ x, (-‖X‖) * u x ^ 2) ≤ ∫ x, X x * u x ^ 2 := by
      apply integral_mono ((hu2 u hu).const_mul _) (hmul X u hu)
      intro x
      have hx := X.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at hx
      have := (abs_le.mp hx).1
      have : 0 ≤ u x ^ 2 := sq_nonneg _
      nlinarith
    rw [integral_const_mul, hu.2.2] at h2
    linarith
  have hcomp : ∀ u ∈ tests n, E V u ≤ E W u + ‖V - W‖ := by
    intro u hu
    simp only [hE]
    have h : (∫ x, V x * u x ^ 2) - ∫ x, W x * u x ^ 2 ≤ ‖V - W‖ := by
      rw [← integral_sub (hmul V u hu) (hmul W u hu)]
      calc (∫ x, (V x * u x ^ 2 - W x * u x ^ 2)) ≤ ∫ x, ‖V - W‖ * u x ^ 2 := by
            apply integral_mono ((hmul V u hu).sub (hmul W u hu)) ((hu2 u hu).const_mul _)
            intro x
            have h1 := (V - W).norm_coe_le_norm x
            rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h1
            have h2 : 0 ≤ u x ^ 2 := sq_nonneg _
            have h3 := (abs_le.mp h1).2
            show V x * u x ^ 2 - W x * u x ^ 2 ≤ ‖V - W‖ * u x ^ 2
            nlinarith
        _ = ‖V - W‖ := by rw [integral_const_mul, hu.2.2, mul_one]
    linarith
  have hbddV : BddBelow (E V '' tests n) := ⟨-‖V‖, by rintro _ ⟨u, hu, rfl⟩; exact hlow V u hu⟩
  have : ground n V - ‖V - W‖ ≤ ground n W := by
    apply le_csInf (hne.image _)
    rintro _ ⟨u, hu, rfl⟩
    have h1 : ground n V ≤ E V u := csInf_le hbddV ⟨u, hu, rfl⟩
    have h2 := hcomp u hu
    simp only [hE] at h1 h2 ⊢
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by
  intro n hne V W
  rw [abs_sub_le_iff]
  constructor
  · have := one_side n hne V W
    linarith
  · have := one_side n hne W V
    rw [norm_sub_rev] at this
    linarith
