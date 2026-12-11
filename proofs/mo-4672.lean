import OMAStatements.S_mo_4672

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  classical
  intro p a hp
  have hd := natDegree_pos_iff_degree_pos.mp hp
  let rootsAt (b : ℝ) := (p - C b).roots.toFinset
  have hcard (b : ℝ) : (rootsAt b).card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots_sub_C' hd)
  calc
    Set.ncard {x : ℝ | |p.eval x| = a} ≤ ((rootsAt a ∪ rootsAt (-a) : Finset ℝ) : Set ℝ).ncard := by
      apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
      intro x hx
      change |p.eval x| = a at hx
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, rootsAt,
        Multiset.mem_toFinset, mem_roots_sub_C hd]
      by_cases h : 0 ≤ p.eval x
      · exact Or.inl (by simpa [abs_of_nonneg h] using hx)
      · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h)] at hx; linarith)
    _ ≤ 2 * p.natDegree := by
      rw [Set.ncard_coe_finset, two_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hcard a) (hcard (-a)))
