import OMAStatements.S_mo_310284
import Mathlib

/-!
Put `c i = ∫ u i * f` and `g = ∑ i, w i * c i * u i`. The equation says `f = -g`. Then
`∑ j, w j * c j ^ 2 = ∫ g * f = -∫ g ^ 2 ≤ 0`, and every term is nonnegative, so `w j * c j = 0` for all `j`,
hence `g = 0` and `f = 0`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_310284.main := by
  intro D ι _ _ _ _ _ μ _ w hw u f h
  have hint : ∀ g : C(D, ℝ), Integrable (fun y => g y) μ := fun g =>
    Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall g.norm_coe_le_norm)
  have huf : ∀ i, Integrable (fun y => u i y * f y) μ := fun i => hint (u i * f)
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ i, c i = ∫ y, u i y * f y ∂μ := ⟨_, fun _ => rfl⟩
  have hE : ∀ x, f x = -∑ i, w i * u i x * c i := by
    intro x
    have hx := h x
    have e1 : ∫ y, (∑ i, w i * u i x * u i y) * f y ∂μ = ∑ i, w i * u i x * c i := by
      have e0 : (fun y => (∑ i, w i * u i x * u i y) * f y) =
          fun y => ∑ i, (w i * u i x) * (u i y * f y) := by
        funext y
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e0, integral_finsetSum _ fun i _ => (huf i).const_mul _]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, hc i]
    rw [e1] at hx
    linarith
  obtain ⟨g, hg⟩ : ∃ g : D → ℝ, ∀ y, g y = ∑ i, w i * c i * u i y := ⟨_, fun _ => rfl⟩
  have hfg : ∀ y, f y = -g y := fun y => by
    rw [hE y, hg y]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by ring)
  have hpt : ∀ y, ∑ j, (w j * c j) * (u j y * f y) = -(g y * g y) := fun y => by
    calc ∑ j, (w j * c j) * (u j y * f y) = (∑ j, w j * c j * u j y) * f y := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = g y * (-g y) := by rw [← hg y, hfg y]
      _ = -(g y * g y) := by ring
  have hS : ∑ j, w j * c j * c j = -∫ y, g y * g y ∂μ := by
    calc ∑ j, w j * c j * c j = ∑ j, ∫ y, (w j * c j) * (u j y * f y) ∂μ :=
          Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, ← hc j]
      _ = ∫ y, ∑ j, (w j * c j) * (u j y * f y) ∂μ :=
          (integral_finsetSum _ fun j _ => (huf j).const_mul _).symm
      _ = ∫ y, -(g y * g y) ∂μ := by rw [funext hpt]
      _ = -∫ y, g y * g y ∂μ := integral_neg _
  have hpos : 0 ≤ ∫ y, g y * g y ∂μ := integral_nonneg fun y => mul_self_nonneg _
  have hterm : ∀ j ∈ Finset.univ, 0 ≤ w j * c j * c j := fun j _ => by
    rw [mul_assoc]
    exact mul_nonneg (hw j) (mul_self_nonneg _)
  have hzero : ∑ j, w j * c j * c j = 0 :=
    le_antisymm (by rw [hS]; linarith) (Finset.sum_nonneg hterm)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hzero
  have hwc : ∀ j, w j * c j = 0 := fun j => by
    rcases mul_eq_zero.1 (hall j (Finset.mem_univ j)) with h1 | h1
    · exact h1
    · rw [h1, mul_zero]
  ext x
  rw [hE x, ContinuousMap.zero_apply, neg_eq_zero]
  exact Finset.sum_eq_zero fun i _ => by rw [mul_right_comm, hwc i, zero_mul]
