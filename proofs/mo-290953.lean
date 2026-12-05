import OMAStatements.S_mo_290953
open OMA.S_mo_290953
namespace OMAAux_S_mo_290953

theorem main_aux : ∀ {I J : Type*} [Fintype J] (r : J → ℝ) (q : I → J → ℝ) (α : ℝ),
    0 ≤ α → α ≤ 1 → (∀ j, 0 ≤ r j) → (∀ i j, 0 ≤ q i j) →
    (∑ j, r j)=1 → (∀ i, (∑ j, q i j)=1) →
    ∀ i, (∀ j, 0 ≤ α*r j+(1-α)*q i j) ∧
      (∑ j, (α*r j+(1-α)*q i j))=1  := by
  intro I J _ r q α h0 h1 hr hq sr sq i
  refine ⟨fun j => ?_, ?_⟩
  · have : 0 ≤ 1 - α := by linarith
    exact add_nonneg (mul_nonneg h0 (hr j)) (mul_nonneg this (hq i j))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sr, sq i]
    ring
end OMAAux_S_mo_290953

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by exact @OMAAux_S_mo_290953.main_aux
