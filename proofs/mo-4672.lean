import OMAStatements.S_mo_4672

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hp
  let q₁ : Polynomial ℝ := p - Polynomial.C a
  let q₂ : Polynomial ℝ := p + Polynomial.C a
  have hd1 : q₁.natDegree = p.natDegree := Polynomial.natDegree_sub_C
  have hd2 : q₂.natDegree = p.natDegree := Polynomial.natDegree_add_C
  have hq1 : q₁ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hd1
    omega
  have hq2 : q₂ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hd2
    omega
  have hsub : {x : ℝ | |p.eval x| = a} ⊆ ((q₁.roots.toFinset ∪ q₂.roots.toFinset : Finset ℝ) : Set ℝ) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have ha0 : 0 ≤ a := hx ▸ abs_nonneg _
    rw [Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset,
      Polynomial.mem_roots hq1, Polynomial.mem_roots hq2]
    rcases (abs_eq ha0).mp hx with h | h
    · left; simp [q₁, h]
    · right; simp [q₂, h]
  calc
    Set.ncard {x : ℝ | |p.eval x| = a}
        ≤ Set.ncard ((q₁.roots.toFinset ∪ q₂.roots.toFinset : Finset ℝ) : Set ℝ) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (q₁.roots.toFinset ∪ q₂.roots.toFinset).card := Set.ncard_coe_finset _
    _ ≤ q₁.roots.toFinset.card + q₂.roots.toFinset.card := Finset.card_union_le _ _
    _ ≤ q₁.roots.card + q₂.roots.card := add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
    _ ≤ q₁.natDegree + q₂.natDegree := add_le_add (Polynomial.card_roots' q₁) (Polynomial.card_roots' q₂)
    _ = 2 * p.natDegree := by rw [hd1, hd2]; ring
