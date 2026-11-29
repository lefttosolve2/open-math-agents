import OMAStatements.S_mo_15346

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_15346

private lemma main_aux : ∀ n m : ℕ, ∀ y : ℝ,
    (∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (i + 1), binomialMass n k y) =
      ∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) * binomialMass n k y := by
  intro n m y
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
    ring

end OMA.S_mo_15346

theorem OMA.solution : type_of% @OMA.S_mo_15346.main := OMA.S_mo_15346.main_aux
