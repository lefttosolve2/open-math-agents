import OMAStatements.S_mo_235641

namespace OMA.P_mo_235641
open OMA.S_mo_235641

theorem solution : ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    (p q : I → ℝ) (A C : I → J → ℝ) (B : J → K → ℝ),
    (∀ j, ∑ i, p i * A i j = ∑ i, q i * C i j) →
    ∀ k, (∑ i, ∑ j, p i * A i j * B j k) =
      ∑ i, ∑ j, q i * C i j * B j k := by
  intro I J K _ _ _ p q A C B h k
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, ← Finset.sum_mul, h j]

end OMA.P_mo_235641

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := OMA.P_mo_235641.solution
