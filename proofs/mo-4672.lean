import OMAStatements.S_mo_4672

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hdeg
  let p₁ : Polynomial ℝ := p - Polynomial.C a
  let p₂ : Polynomial ℝ := p + Polynomial.C a
  have hp1_ne : p₁ ≠ 0 := by
    intro h
    have h' : p = Polynomial.C a := sub_eq_zero.mp h
    have := congrArg Polynomial.natDegree h'
    simp at this
    omega
  have hp2_ne : p₂ ≠ 0 := by
    intro h
    have h' : p = Polynomial.C (-a) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h
    have := congrArg Polynomial.natDegree h'
    simp at this
    omega
  have hp1_deg : p₁.natDegree ≤ p.natDegree :=
    le_trans (Polynomial.natDegree_sub_le p (Polynomial.C a)) (by simp)
  have hp2_deg : p₂.natDegree ≤ p.natDegree :=
    le_trans (Polynomial.natDegree_add_le p (Polynomial.C a)) (by simp)
  have hsub : {x : ℝ | |p.eval x| = a} ⊆
      (p₁.roots.toFinset : Set ℝ) ∪ (p₂.roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    rcases le_or_gt 0 (p.eval x) with h | h
    · left
      rw [abs_of_nonneg h] at hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp1_ne]
      simp [p₁, Polynomial.IsRoot, hx]
    · right
      rw [abs_of_neg h] at hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp2_ne]
      simp [p₂, Polynomial.IsRoot]
      linarith
  have hfin : ((p₁.roots.toFinset : Set ℝ) ∪ (p₂.roots.toFinset : Set ℝ)).Finite :=
    (Finset.finite_toSet _).union (Finset.finite_toSet _)
  calc Set.ncard {x : ℝ | |p.eval x| = a}
      ≤ Set.ncard ((p₁.roots.toFinset : Set ℝ) ∪ (p₂.roots.toFinset : Set ℝ)) :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ Set.ncard (p₁.roots.toFinset : Set ℝ) + Set.ncard (p₂.roots.toFinset : Set ℝ) :=
        Set.ncard_union_le _ _
    _ = p₁.roots.toFinset.card + p₂.roots.toFinset.card := by
        rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    _ ≤ p₁.roots.card + p₂.roots.card :=
        Nat.add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
    _ ≤ p₁.natDegree + p₂.natDegree :=
        Nat.add_le_add (Polynomial.card_roots' p₁) (Polynomial.card_roots' p₂)
    _ ≤ 2 * p.natDegree := by omega
