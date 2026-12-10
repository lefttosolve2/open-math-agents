import OMAStatements.S_mo_130105

namespace OMA.S_mo_130105

private lemma aux (n : ℕ) (x y : Fin n → ℤ) (j : Fin n)
    (h : (x j = y j + 1 ∨ y j = x j + 1) ∧ ∀ i ≠ j, x i = y i) :
    (∑ i : Fin n, x i) % 2 ≠ (∑ i : Fin n, y i) % 2 := by
  obtain ⟨hj, hrest⟩ := h
  have hsum : (∑ i : Fin n, x i) = (∑ i : Fin n, y i) - y j + x j := by
    have hx : (∑ i : Fin n, x i) = x j + ∑ i ∈ Finset.univ.erase j, x i := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hy : (∑ i : Fin n, y i) = y j + ∑ i ∈ Finset.univ.erase j, y i := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have heq : (∑ i ∈ Finset.univ.erase j, x i) = ∑ i ∈ Finset.univ.erase j, y i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hrest i (Finset.ne_of_mem_erase hi)
    rw [hx, hy, heq]; ring
  rw [hsum]
  rcases hj with h | h
  · rw [h]; omega
  · rw [h]; omega

end OMA.S_mo_130105

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y ⟨j, hj⟩
  exact OMA.S_mo_130105.aux n x y j hj
