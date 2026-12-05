import OMAStatements.S_mo_235381
open OMA.S_mo_235381
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace OMAAux_S_mo_235381

theorem main_aux : ∀ (n : ℕ), (tests n).Nonempty →
    ∀ V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ, |ground n V - ground n W| ≤ ‖V - W‖  := by
  intro n hne V W
  have hsqc : ∀ u ∈ tests n, Continuous (fun x => u x ^ 2) ∧ HasCompactSupport (fun x => u x ^ 2) := by
    intro u hu
    have h1 : ContDiff ℝ ⊤ u := hu.1
    have h2 : HasCompactSupport u := hu.2.1
    have h3 : HasCompactSupport ((fun t : ℝ => t ^ 2) ∘ u) := h2.comp_left (by norm_num)
    exact ⟨h1.continuous.pow 2, h3⟩
  have hint : ∀ u ∈ tests n, ∀ U : EuclideanSpace ℝ (Fin n) →ᵇ ℝ, Integrable (fun x => U x * u x ^ 2) := by
    intro u hu U
    have h1 : Continuous (fun x => U x * u x ^ 2) := U.continuous.mul (hsqc u hu).1
    have h2 : HasCompactSupport (fun x => U x * u x ^ 2) :=
      HasCompactSupport.mul_left (f := fun x => U x) (hsqc u hu).2
    exact h1.integrable_of_hasCompactSupport h2
  have hsq : ∀ u ∈ tests n, Integrable (fun x => u x ^ 2) := by
    intro u hu
    exact (hsqc u hu).1.integrable_of_hasCompactSupport (hsqc u hu).2
  have hdiff : ∀ u ∈ tests n, ∀ U U' : EuclideanSpace ℝ (Fin n) →ᵇ ℝ,
      (∫ x, U x * u x ^ 2) ≤ (∫ x, U' x * u x ^ 2) + ‖U - U'‖ := by
    intro u hu U U'
    have h1 : (∫ x, U x * u x ^ 2) ≤ ∫ x, (U' x * u x ^ 2 + ‖U - U'‖ * u x ^ 2) := by
      refine integral_mono (hint u hu U) ((hint u hu U').add ((hsq u hu).const_mul _)) (fun x => ?_)
      have h2 : U x - U' x ≤ ‖U - U'‖ := le_trans (le_abs_self _) (by simpa using (U - U').norm_coe_le_norm x)
      show U x * u x ^ 2 ≤ U' x * u x ^ 2 + ‖U - U'‖ * u x ^ 2
      nlinarith [sq_nonneg (u x)]
    rw [integral_add (hint u hu U') ((hsq u hu).const_mul _), integral_const_mul, hu.2.2, mul_one] at h1
    exact h1
  have key : ∀ U U' : EuclideanSpace ℝ (Fin n) →ᵇ ℝ, ground n U - ‖U - U'‖ ≤ ground n U' := by
    intro U U'
    have hbdd : BddBelow ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
        (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, U x * u x ^ 2) '' tests n) := by
      refine ⟨-‖U‖, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have h1 : (0:ℝ) ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg (fun x => sq_nonneg _)
      have h2 := hdiff u hu 0 U
      have h3 : (∫ x, (0 : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) x * u x ^ 2) = 0 := by simp
      rw [h3, zero_sub, norm_neg] at h2
      show -‖U‖ ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, U x * u x ^ 2
      linarith
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 : ground n U ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, U x * u x ^ 2 := csInf_le hbdd ⟨u, hu, rfl⟩
    have h2 := hdiff u hu U U'
    show ground n U - ‖U - U'‖ ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, U' x * u x ^ 2
    linarith
  have h1 := key V W
  have h2 := key W V
  rw [norm_sub_rev] at h2
  rw [abs_le]; constructor <;> linarith
end OMAAux_S_mo_235381

theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by exact @OMAAux_S_mo_235381.main_aux
