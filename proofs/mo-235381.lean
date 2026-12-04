import OMAStatements.S_mo_235381
import Mathlib

namespace OMA.X_mo_235381

open MeasureTheory Set
open scoped BoundedContinuousFunction

lemma sq_int {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ OMA.S_mo_235381.tests n) : Integrable (fun x => u x ^ 2) := by
  obtain ⟨hd, hs, -⟩ := hu
  have hc : Continuous u := hd.continuous
  have hs2 : HasCompactSupport (fun x => u x ^ 2) :=
    HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (f := u) hs (by norm_num)
  exact (hc.pow 2).integrable_of_hasCompactSupport hs2

lemma integrable_pot {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ OMA.S_mo_235381.tests n) (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    Integrable (fun x => V x * u x ^ 2) := by
  have h2 : Integrable (fun x => u x ^ 2) := sq_int hu
  exact h2.bdd_mul V.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => V.norm_coe_le_norm x)

lemma pot_le {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ OMA.S_mo_235381.tests n) (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    (∫ x, V x * u x ^ 2) ≤ (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
  have h2 : Integrable (fun x => u x ^ 2) := sq_int hu
  have hV := integrable_pot hu V
  have hW := integrable_pot hu W
  have key : (∫ x, V x * u x ^ 2) - (∫ x, W x * u x ^ 2) ≤ ‖V - W‖ := by
    rw [← integral_sub hV hW]
    calc (∫ x, (V x * u x ^ 2 - W x * u x ^ 2))
        ≤ ∫ x, ‖V - W‖ * u x ^ 2 := by
          apply integral_mono (hV.sub hW) (h2.const_mul _)
          intro x
          have h1 : V x - W x ≤ ‖V - W‖ := by
            have := (V - W).norm_coe_le_norm x
            simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply] at this
            exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using this)
          have : V x * u x ^ 2 - W x * u x ^ 2 = (V x - W x) * u x ^ 2 := by ring
          simp only [Pi.sub_apply]
          rw [this]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = ‖V - W‖ := by rw [integral_const_mul, hu.2.2, mul_one]
  linarith

lemma pot_ge {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ OMA.S_mo_235381.tests n) (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    -‖V‖ ≤ (∫ x, V x * u x ^ 2) := by
  have := pot_le hu 0 V
  simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_mul, integral_zero,
    zero_sub, norm_neg] at this
  linarith

lemma bdd {n : ℕ} (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    BddBelow ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
      (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' OMA.S_mo_235381.tests n) := by
  refine ⟨-‖V‖, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h1 : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg (fun x => sq_nonneg _)
  have h2 := pot_ge hu V
  simp only
  linarith

lemma one_side {n : ℕ} (hne : (OMA.S_mo_235381.tests n).Nonempty)
    (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    OMA.S_mo_235381.ground n V ≤ OMA.S_mo_235381.ground n W + ‖V - W‖ := by
  unfold OMA.S_mo_235381.ground
  have hle : sInf ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
      (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' OMA.S_mo_235381.tests n) - ‖V - W‖ ≤
      sInf ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
      (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, W x * u x ^ 2) '' OMA.S_mo_235381.tests n) := by
    apply le_csInf (hne.image _)
    rintro _ ⟨u, hu, rfl⟩
    have hmem : (∫ x, ‖fderiv ℝ u x‖ ^ 2) + (∫ x, V x * u x ^ 2) ∈
        ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
          (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' OMA.S_mo_235381.tests n) :=
      ⟨u, hu, rfl⟩
    have h1 := csInf_le (bdd V) hmem
    have h2 := pot_le hu V W
    simp only
    linarith
  linarith

end OMA.X_mo_235381

theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by
  intro n hne V W
  rw [abs_sub_le_iff]
  constructor
  · have := OMA.X_mo_235381.one_side hne V W
    linarith
  · have := OMA.X_mo_235381.one_side hne W V
    rw [norm_sub_rev] at this
    linarith
