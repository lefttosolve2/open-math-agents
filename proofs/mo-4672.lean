import OMAStatements.S_mo_4672

-- Credit: @Oceanswave
/-! Direct proof of `mo-4672`: `{x | |p(x)| = a}` is covered by the roots of `p - C a` and `p + C a`, giving `≤ 2 * natDegree p`. -/

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hdeg; classical
  have hne1 : p - Polynomial.C a ≠ 0 := fun h => by have h0 : (p - Polynomial.C a).natDegree = p.natDegree := Polynomial.natDegree_sub_C; rw [h, Polynomial.natDegree_zero] at h0; omega
  have hne2 : p + Polynomial.C a ≠ 0 := fun h => by have h0 : (p + Polynomial.C a).natDegree = p.natDegree := Polynomial.natDegree_add_C; rw [h, Polynomial.natDegree_zero] at h0; omega
  have hsub : {x : ℝ | |p.eval x| = a} ⊆ (((p - Polynomial.C a).roots.toFinset ∪ (p + Polynomial.C a).roots.toFinset : Finset ℝ) : Set ℝ) := fun x hx => by
    change |p.eval x| = a at hx; rw [Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset, Polynomial.mem_roots hne1, Polynomial.mem_roots hne2, Polynomial.IsRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C]
    rcases le_or_gt 0 (p.eval x) with h0 | h0
    · left; rw [abs_of_nonneg h0] at hx; linarith
    · right; rw [abs_of_neg h0] at hx; linarith
  have h1 := ((p - Polynomial.C a).roots.toFinset_card_le.trans (Polynomial.card_roots' _)).trans_eq Polynomial.natDegree_sub_C
  have h2 := ((p + Polynomial.C a).roots.toFinset_card_le.trans (Polynomial.card_roots' _)).trans_eq Polynomial.natDegree_add_C
  exact (((Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)).trans (Finset.card_union_le _ _)).trans (by omega)
