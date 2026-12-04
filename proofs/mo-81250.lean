import OMAStatements.S_mo_81250

namespace OMA.P_mo_81250

open OMA.S_mo_81250

theorem solution : ∀ (n : ℕ) (a w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i),
    (∀ i, 0 ≤ min 1 (max 0 (a i)) ∧ min 1 (max 0 (a i)) ≤ 1) ∧
    (∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
      (∑ i, w i * (min 1 (max 0 (a i)) - a i)^2) ≤
        ∑ i, w i * (f i - a i)^2) := by
  intro n a w hw
  refine ⟨fun i => ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩, fun f hf => ?_⟩
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  have hfi := hf i
  by_cases h0 : a i ≤ 0
  · rw [max_eq_left h0, min_eq_right zero_le_one]
    nlinarith
  · by_cases h1 : 1 ≤ a i
    · rw [max_eq_right (by linarith), min_eq_left h1]
      nlinarith
    · rw [max_eq_right (by linarith), min_eq_right (by linarith), sub_self]
      nlinarith [sq_nonneg (f i - a i)]

end OMA.P_mo_81250

theorem OMA.solution : type_of% @OMA.S_mo_81250.main := OMA.P_mo_81250.solution
