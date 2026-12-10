import OMAReductions.R_mo_387264_R1

-- Step mo-387264.R1.H2: hypothesis H2 of reduction mo-387264.R1
-- Credit: @moopmopper
-- H2 := ∀ n k : ℕ, 2*k ≤ n → ∀ m ∈ {s : ℕ | ∃ F : Finset (Finset (Fin n)), feasible n k F ∧ F.card = s}, m ≤ (bound n k)
-- Proof. If the empty set is a member, it is the only member (it is disjoint from every other
-- set). Otherwise split the family by cardinality r = 1, ..., k: each layer is an intersecting
-- r-uniform family with r ≤ n / 2, so the Erdos-Ko-Rado theorem bounds it by C(n-1, r-1).

open OMA.S_mo_387264 in
theorem OMA.solution : OMA.R_mo_387264_R1.H2 := by
  intro n k hnk m hm
  obtain ⟨F, hF, rfl⟩ := hm
  obtain ⟨hsize, hpair⟩ := hF
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hsub : F ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp (hsize A hA))
    calc F.card ≤ ({∅} : Finset (Finset (Fin n))).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ = bound n 0 := by simp [bound]
  · have hb : bound n k = ∑ r ∈ Finset.Icc 1 k, (n - 1).choose (r - 1) := by
      unfold bound
      rw [if_neg (by omega)]
    rw [hb]
    by_cases hE : (∅ : Finset (Fin n)) ∈ F
    · have hsub : F ⊆ {∅} := by
        intro A hA
        rw [Finset.mem_singleton]
        by_contra hne
        exact hpair (Finset.mem_coe.mpr hE) (Finset.mem_coe.mpr hA) (Ne.symm hne)
          (Finset.disjoint_empty_left A)
      have h1 : (1 : ℕ) ≤ ∑ r ∈ Finset.Icc 1 k, (n - 1).choose (r - 1) := by
        calc (1 : ℕ) = (n - 1).choose (1 - 1) := by simp
          _ ≤ ∑ r ∈ Finset.Icc 1 k, (n - 1).choose (r - 1) :=
            Finset.single_le_sum (f := fun r => (n - 1).choose (r - 1))
              (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_refl 1, hk⟩)
      calc F.card ≤ ({∅} : Finset (Finset (Fin n))).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ _ := h1
    · have hcard : ∀ A ∈ F, A.card ∈ Finset.Icc 1 k := by
        intro A hA
        refine Finset.mem_Icc.mpr ⟨?_, hsize A hA⟩
        have hne : A ≠ ∅ := fun h => hE (h ▸ hA)
        exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Icc 1 k)
        (by intro A hA; exact hcard A (Finset.mem_coe.mp hA))]
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
      apply Finset.erdos_ko_rado
      · intro A hA B hB
        have hA' := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
        have hB' := Finset.mem_filter.mp (Finset.mem_coe.mp hB)
        by_cases hAB : A = B
        · subst hAB
          intro hd
          have h0 : A = ∅ := (Finset.disjoint_self_iff_empty A).mp hd
          have hc : A.card = r := hA'.2
          rw [h0, Finset.card_empty] at hc
          omega
        · exact hpair (Finset.mem_coe.mpr hA'.1) (Finset.mem_coe.mpr hB'.1) hAB
      · intro A hA
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      · omega
