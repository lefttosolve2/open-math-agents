import OMAStatements.S_mo_290953

namespace OMA.P_mo_290953

open OMA.S_mo_290953

theorem solution : ∀ {I J : Type*} [Fintype J] (r : J → ℝ) (q : I → J → ℝ) (α : ℝ),
    0 ≤ α → α ≤ 1 → (∀ j, 0 ≤ r j) → (∀ i j, 0 ≤ q i j) →
    (∑ j, r j)=1 → (∀ i, (∑ j, q i j)=1) →
    ∀ i, (∀ j, 0 ≤ α*r j+(1-α)*q i j) ∧
      (∑ j, (α*r j+(1-α)*q i j))=1 := by
  intro I J _ r q α hα0 hα1 hr hq hsumr hsumq i
  constructor
  · intro j
    exact add_nonneg (mul_nonneg hα0 (hr j)) (mul_nonneg (by linarith) (hq i j))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumr, hsumq i]
    ring

end OMA.P_mo_290953

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := OMA.P_mo_290953.solution
