import OMAStatements.S_mo_235381

namespace OMA.P_mo_235381

open OMA.S_mo_235381 MeasureTheory Set
open scoped BoundedContinuousFunction

theorem solution : type_of% @OMA.S_mo_235381.main := by
  intro n hne
  have hsq_supp : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, HasCompactSupport u →
      HasCompactSupport (fun x => u x ^ 2) := fun u hu => by
    have h1 : (fun x => u x ^ 2) = fun x => u x * u x := funext fun x => sq (u x)
    rw [h1]
    exact hu.mul_left
  have hle : ∀ V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ, ground n V ≤ ground n W + ‖V - W‖ := by
    intro V W
    have hbdd : BddBelow ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
        (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' tests n) := by
      refine ⟨-‖V‖, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hu_cont : Continuous u := hu.1.continuous
      have hu2_supp : HasCompactSupport (fun x => u x ^ 2) := hsq_supp u hu.2.1
      have hu2_int : Integrable (fun x => u x ^ 2) :=
        (hu_cont.pow 2).integrable_of_hasCompactSupport hu2_supp
      have hVu2_int : Integrable (fun x => V x * u x ^ 2) :=
        (V.continuous.mul (hu_cont.pow 2)).integrable_of_hasCompactSupport hu2_supp.mul_left
      have hpt : ∀ x, (-‖V‖) * u x ^ 2 ≤ V x * u x ^ 2 := fun x => by
        have h1 : -‖V‖ ≤ V x := by
          have := BoundedContinuousFunction.norm_coe_le_norm V x
          rw [Real.norm_eq_abs, abs_le] at this
          exact this.1
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hint_le : -‖V‖ ≤ ∫ x, V x * u x ^ 2 := by
        calc -‖V‖ = (-‖V‖) * ∫ x, u x ^ 2 := by rw [hu.2.2, mul_one]
          _ = ∫ x, (-‖V‖) * u x ^ 2 := (integral_const_mul (-‖V‖) _).symm
          _ ≤ ∫ x, V x * u x ^ 2 := integral_mono (hu2_int.const_mul _) hVu2_int hpt
      have hgrad : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      linarith
    have hgoal : ground n V - ‖V - W‖ ≤ ground n W := by
      unfold ground
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_cont : Continuous u := hu.1.continuous
      have hu2_supp : HasCompactSupport (fun x => u x ^ 2) := hsq_supp u hu.2.1
      have hu2_int : Integrable (fun x => u x ^ 2) :=
        (hu_cont.pow 2).integrable_of_hasCompactSupport hu2_supp
      have hVu2_int : Integrable (fun x => V x * u x ^ 2) :=
        (V.continuous.mul (hu_cont.pow 2)).integrable_of_hasCompactSupport hu2_supp.mul_left
      have hWu2_int : Integrable (fun x => W x * u x ^ 2) :=
        (W.continuous.mul (hu_cont.pow 2)).integrable_of_hasCompactSupport hu2_supp.mul_left
      have hpt : ∀ x, V x * u x ^ 2 ≤ W x * u x ^ 2 + ‖V - W‖ * u x ^ 2 := fun x => by
        have h1 : V x - W x ≤ ‖V - W‖ := by
          have := BoundedContinuousFunction.norm_coe_le_norm (V - W) x
          rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at this
          exact (le_abs_self _).trans this
        nlinarith [sq_nonneg (u x)]
      have hint_le : (∫ x, V x * u x ^ 2) ≤ (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
        calc (∫ x, V x * u x ^ 2)
            ≤ ∫ x, (W x * u x ^ 2 + ‖V - W‖ * u x ^ 2) :=
              integral_mono hVu2_int (hWu2_int.add (hu2_int.const_mul _)) hpt
          _ = (∫ x, W x * u x ^ 2) + ∫ x, ‖V - W‖ * u x ^ 2 :=
              integral_add hWu2_int (hu2_int.const_mul _)
          _ = (∫ x, W x * u x ^ 2) + ‖V - W‖ * ∫ x, u x ^ 2 := by rw [integral_const_mul]
          _ = (∫ x, W x * u x ^ 2) + ‖V - W‖ := by rw [hu.2.2, mul_one]
      have hinf : sInf ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
          (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' tests n) ≤
          (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2 :=
        csInf_le hbdd ⟨u, hu, rfl⟩
      linarith
    linarith
  intro V W
  rw [abs_le]
  constructor
  · have := hle W V
    rw [norm_sub_rev] at this
    linarith
  · linarith [hle V W]

end OMA.P_mo_235381

theorem OMA.solution : type_of% @OMA.S_mo_235381.main :=
  OMA.P_mo_235381.solution
