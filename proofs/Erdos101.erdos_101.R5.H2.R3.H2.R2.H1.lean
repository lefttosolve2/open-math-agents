import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R5.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5_H2_R3_H2_R2
-- Credit: @tarnhold

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2.H1 := by
  classical
  intro α β U E x s hE
  let P : Finset (Finset α) := U.powerset
  have hPne : P.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hPcard : P.card = 2 ^ U.card := Finset.card_powerset U
  let good : Finset α → Finset β := fun B => E.filter (fun e => x e ∉ B ∧ s e ⊆ B)
  have hsum : E.card * P.card ≤ 4096 * ∑ B ∈ P, (good B).card := by
    have hswap :
        (∑ B ∈ P, (good B).card) =
          ∑ e ∈ E, (P.filter (fun B => x e ∉ B ∧ s e ⊆ B)).card := by
      simp_rw [good, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hpt : ∀ e ∈ E, P.card ≤ 4096 * (P.filter (fun B => x e ∉ B ∧ s e ⊆ B)).card := by
      intro e he
      obtain ⟨hxU, hxs, hsU, hscard⟩ := hE e he
      let F : Finset α := insert (x e) (s e)
      have hFU : F ⊆ U := Finset.insert_subset hxU hsU
      have hFcard : F.card = (s e).card + 1 := Finset.card_insert_of_notMem hxs
      let W : Finset α := U \ F
      have hWcard : W.card + F.card = U.card := Finset.card_sdiff_add_card_eq_card hFU
      have hbij : (P.filter (fun B => x e ∉ B ∧ s e ⊆ B)).card = W.powerset.card := by
        refine Finset.card_bij (fun B _ => B \ s e) ?_ ?_ ?_
        · intro B hB
          obtain ⟨hBP, hxB, hsB⟩ := Finset.mem_filter.mp hB
          have hBU : B ⊆ U := Finset.mem_powerset.mp hBP
          rw [Finset.mem_powerset]
          intro a ha
          obtain ⟨haB, has⟩ := Finset.mem_sdiff.mp ha
          refine Finset.mem_sdiff.mpr ⟨hBU haB, ?_⟩
          intro haF
          rcases Finset.mem_insert.mp haF with rfl | ha'
          · exact hxB haB
          · exact has ha'
        · intro B1 hB1 B2 hB2 heq
          have hs1 : s e ⊆ B1 := (Finset.mem_filter.mp hB1).2.2
          have hs2 : s e ⊆ B2 := (Finset.mem_filter.mp hB2).2.2
          rw [← Finset.sdiff_union_of_subset hs1, ← Finset.sdiff_union_of_subset hs2, heq]
        · intro C hC
          have hCW : C ⊆ W := Finset.mem_powerset.mp hC
          refine ⟨C ∪ s e, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, Finset.subset_union_right⟩, ?_⟩
          · exact Finset.union_subset (hCW.trans Finset.sdiff_subset) hsU
          · intro hxC
            rcases Finset.mem_union.mp hxC with hx1 | hx2
            · exact (Finset.mem_sdiff.mp (hCW hx1)).2 (Finset.mem_insert_self _ _)
            · exact hxs hx2
          · ext a
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨haC | has, hnas⟩
              · exact haC
              · exact (hnas has).elim
            · intro haC
              refine ⟨Or.inl haC, ?_⟩
              intro has
              exact (Finset.mem_sdiff.mp (hCW haC)).2 (Finset.mem_insert_of_mem has)
      rw [hPcard, hbij, Finset.card_powerset, ← hWcard, pow_add, mul_comm (2 ^ W.card)]
      have hpow : 2 ^ F.card ≤ 4096 := by
        have hF12 : F.card ≤ 12 := by omega
        calc
          2 ^ F.card ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hF12
          _ = 4096 := by decide
      exact Nat.mul_le_mul_right (2 ^ W.card) hpow
    calc
      E.card * P.card = ∑ _e ∈ E, P.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ e ∈ E, 4096 * (P.filter (fun B => x e ∉ B ∧ s e ⊆ B)).card := Finset.sum_le_sum hpt
  obtain ⟨B, hBP, hB⟩ : ∃ B ∈ P, E.card ≤ 4096 * (good B).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ B ∈ P, 4096 * (good B).card < ∑ _B ∈ P, E.card :=
      Finset.sum_lt_sum_of_nonempty hPne fun B hB => hno B hB
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm P.card E.card] at hlt
    omega
  refine ⟨B, Finset.mem_powerset.mp hBP, good B, Finset.filter_subset _ _, hB, ?_⟩
  intro e he
  exact (Finset.mem_filter.mp he).2
