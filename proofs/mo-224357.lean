import OMAStatements.S_mo_224357

namespace OMA.P_mo_224357
open OMA.S_mo_224357

theorem solution : ∀ (n : ℕ) (a b : Fin n → ℝ), Monotone a → Monotone b →
    ∀ σ : Equiv.Perm (Fin n),
      (∑ i, a i * b (σ i)) ≤ ∑ i, a i * b i := by
  intro n a b ha hb σ
  have hmono : MonovaryOn a b (Finset.univ : Finset (Fin n)) :=
    (ha.monovary hb).monovaryOn _
  exact hmono.sum_mul_comp_perm_le_sum_mul (by simp)

end OMA.P_mo_224357

theorem OMA.solution : type_of% @OMA.S_mo_224357.main := OMA.P_mo_224357.solution
