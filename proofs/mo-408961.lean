import OMAStatements.S_mo_408961

namespace OMA.P_mo_408961

theorem solution : ∀ (x c a δ : ℝ) (A : Finset ℕ),
    1 ≤ x → 0 < c → 0 < a → 0 < δ →
    (∀ n ∈ A, 1 ≤ n ∧ (n : ℝ) ≤ x) → c * x ≤ (A.card : ℝ) →
    (A.card : ℝ) * (Real.log x) ^ (a * (Real.log 2 - δ)) ≤
        ∑ n ∈ A, (n.divisors.card : ℝ) ^ a →
    (A.card : ℝ) * (Real.log x) ^ (a * (Real.log 2 - δ)) ≤
      ∑ n ∈ A, (max (n.divisors.card : ℝ) ((Real.log n) ^ (2 * Real.log 2))) ^ a := by
  intro x c a δ A _ _ ha _ _ _ hle
  refine le_trans hle (Finset.sum_le_sum fun n _ => ?_)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) (le_of_lt ha)

end OMA.P_mo_408961

theorem OMA.solution : type_of% @OMA.S_mo_408961.main :=
  OMA.P_mo_408961.solution
