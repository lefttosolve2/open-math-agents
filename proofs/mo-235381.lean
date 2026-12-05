import OMAStatements.S_mo_235381
import Mathlib

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace OMA.S_mo_235381

lemma integrable_aux (n : ℕ) (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : u ∈ tests n) :
    Integrable (fun x => V x * u x ^ 2) := by
  obtain ⟨hsm, hcs, -⟩ := hu
  have hc : Continuous u := hsm.continuous
  apply Continuous.integrable_of_hasCompactSupport
  · exact V.continuous.mul (hc.pow 2)
  · have h2 : HasCompactSupport ((fun y : ℝ => y ^ 2) ∘ u) :=
      hcs.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
    exact h2.mul_left (f := ⇑V)

lemma key (n : ℕ) (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : u ∈ tests n) :
    (∫ x, V x * u x ^ 2) ≤ (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
  have hV := integrable_aux n V u hu
  have hW := integrable_aux n W u hu
  have h1 : (∫ x, u x ^ 2) = 1 := hu.2.2
  have hu2 : Integrable (fun x => u x ^ 2) := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  have hle : ∀ x, V x * u x ^ 2 ≤ W x * u x ^ 2 + ‖V - W‖ * u x ^ 2 := by
    intro x
    have h2 : V x - W x ≤ ‖V - W‖ := by
      have h3 := BoundedContinuousFunction.norm_coe_le_norm (V - W) x
      rw [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs] at h3
      exact (le_abs_self _).trans h3
    nlinarith [sq_nonneg (u x)]
  calc (∫ x, V x * u x ^ 2)
      ≤ ∫ x, (W x * u x ^ 2 + ‖V - W‖ * u x ^ 2) :=
        integral_mono hV (hW.add (hu2.const_mul _)) hle
    _ = (∫ x, W x * u x ^ 2) + ‖V - W‖ * ∫ x, u x ^ 2 := by
        rw [integral_add hW (hu2.const_mul _), integral_const_mul]
    _ = (∫ x, W x * u x ^ 2) + ‖V - W‖ := by rw [h1, mul_one]

end OMA.S_mo_235381

open OMA.S_mo_235381 in
theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by
  intro n hne V W
  have bdd : ∀ V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ,
      BddBelow ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
        (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' tests n) := by
    intro V
    refine ⟨-‖V‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h0 : (0 : ℝ) ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 :=
      integral_nonneg (fun x => by positivity)
    have h1 := key n 0 V u hu
    simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_mul,
      integral_zero, zero_sub, norm_neg] at h1
    show -‖V‖ ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2
    linarith
  have half : ∀ V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ,
      ground n V ≤ ground n W + ‖V - W‖ := by
    intro V W
    rw [← sub_le_iff_le_add]
    have hW : ground n V - ‖V - W‖ ≤
        sInf ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
          (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, W x * u x ^ 2) '' tests n) := by
      apply le_csInf (hne.image _)
      rintro _ ⟨u, hu, rfl⟩
      have hV : ground n V ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2 :=
        csInf_le (bdd V) (Set.mem_image_of_mem _ hu)
      have hk := key n V W u hu
      show ground n V - ‖V - W‖ ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, W x * u x ^ 2
      linarith
    exact hW
  rw [abs_sub_le_iff]
  constructor
  · linarith [half V W]
  · have h := half W V
    rw [norm_sub_rev] at h
    linarith
