import FormalConjectures.ErdosProblems.«1009»

open Finset

private def c (r n : ℕ) : ℕ := if n < r then 0 else if n < 2 * r then 1 else 2

private lemma c_le (r n : ℕ) : c r n ≤ 2 := by unfold c; split_ifs <;> omega

private def G (r : ℕ) : SimpleGraph (Fin (2 * r + 4)) where
  Adj u v := u ≠ v ∧ (c r u ≠ c r v ∨ c r u = 2)
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (r : ℕ) : DecidableRel (G r).Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ (c r u ≠ c r v ∨ c r u = 2)) Iff.rfl

private lemma cF (r : ℕ) (P : ℕ → Prop) [DecidablePred P] (s : Finset ℕ)
    (h : ∀ n, n < 2 * r + 4 ∧ P n ↔ n ∈ s) :
    #(univ.filter fun v : Fin (2 * r + 4) => P v) = #s :=
  card_bij (fun v _ => v.1) (fun v hv => (h v.1).1 ⟨v.2, (mem_filter.1 hv).2⟩)
    (fun _ _ _ _ => Fin.ext) (fun b hb => ⟨⟨b, ((h b).2 hb).1⟩, mem_filter.2 ⟨mem_univ _, ((h b).2 hb).2⟩, rfl⟩)

private lemma c0 (r : ℕ) : #(univ.filter fun v : Fin (2 * r + 4) => c r v = 0) = r := by
  simpa using cF r (c r · = 0) (range r) fun n => by simp [c]; split_ifs <;> simp <;> omega

private lemma c1 (r : ℕ) : #(univ.filter fun v : Fin (2 * r + 4) => c r v = 1) = r := by
  rw [cF r (c r · = 1) (Ico r (2 * r)) fun n => by simp [c]; split_ifs <;> simp <;> omega]
  simp; omega

private lemma c2 (r : ℕ) : #(univ.filter fun v : Fin (2 * r + 4) => c r v = 2) = 4 := by
  simpa using cF r (c r · = 2) (Ico (2 * r) (2 * r + 4)) fun n => by simp [c]; split_ifs <;> simp <;> omega

private lemma cN2 (r : ℕ) : #(univ.filter fun v : Fin (2 * r + 4) => ¬ c r v = 2) = 2 * r := by
  simpa using cF r (¬ c r · = 2) (range (2 * r)) fun n => by simp [c]; split_ifs <;> simp <;> omega

private lemma dg (r : ℕ) (v : Fin (2 * r + 4)) :
    (G r).degree v = if c r v = 2 then 2 * r + 3 else r + 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  split_ifs with h
  · rw [show univ.filter ((G r).Adj v) = univ.erase v by ext w; simp [G, h, ne_comm]]
    simp
  · rw [show univ.filter ((G r).Adj v) = univ.filter (fun w : Fin (2 * r + 4) => ¬ c r w = c r v) by
      ext w; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, h2⟩ => h2.elim Ne.symm (by omega), fun h2 => ⟨fun e => h2 (e ▸ rfl), Or.inl (Ne.symm h2)⟩⟩]
    have hs := card_filter_add_card_filter_not (s := univ) (p := fun w : Fin (2 * r + 4) => c r w = c r v)
    have := c_le r v
    rcases (by omega : c r v = 0 ∨ c r v = 1) with hc | hc <;> rw [hc] at hs ⊢ <;>
      simp only [c0, c1, card_univ, Fintype.card_fin] at hs <;> omega

theorem OMA.solution : type_of% @Erdos1009.erdos_1009.variants.sauer := by
  intro r _
  refine ⟨G r, ?_, ?_⟩
  · rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have he : 2 * #(G r).edgeFinset = 2 * (r * r + 8 * r + 6) := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      simp only [dg, sum_ite, sum_const, smul_eq_mul, c2, cN2]; ring
    have h4 : (2 * r + 4) ^ 2 / 4 = r * r + 4 * r + 4 := by
      rw [show (2 * r + 4) ^ 2 = (r * r + 4 * r + 4) * 4 by ring]; exact Nat.mul_div_cancel _ (by norm_num)
    omega
  · intro T hT hP
    set Z := univ.filter fun v : Fin (2 * r + 4) => c r v = 2 with hZ
    set W := univ.filter fun v : Fin (2 * r + 4) => ¬ c r v = 2 with hW
    let E (t : Finset (Fin (2 * r + 4))) := (t.filter fun v => ¬ c r v.1 = 2) ×ˢ (t.filter fun v => c r v.1 = 2)
    set T1 := T.filter (· ⊆ Z) with hT1
    set T2 := T.filter (¬ · ⊆ Z) with hT2
    have hsp : #T1 + #T2 = #T := card_filter_add_card_filter_not _
    have hA : ∀ t ∈ T2, 2 ≤ #(E t) := by
      intro t ht
      obtain ⟨htT, hnZ⟩ := mem_filter.1 ht
      have hc := hT t htT
      have hab : #(t.filter fun v => c r v.1 = 2) + #(t.filter fun v => ¬ c r v.1 = 2) = 3 :=
        (card_filter_add_card_filter_not _).trans hc.card_eq
      have ha1 : 1 ≤ #(t.filter fun v => ¬ c r v.1 = 2) := by
        obtain ⟨v, hv, hvZ⟩ := not_subset.1 hnZ
        exact card_pos.2 ⟨v, mem_filter.2 ⟨hv, fun h2 => hvZ (mem_filter.2 ⟨mem_univ v, h2⟩)⟩⟩
      have hone (k : ℕ) (hk : k ≠ 2) : #(t.filter fun v => c r v.1 = k) ≤ 1 := card_le_one.2 fun x hx y hy => by
        by_contra hne
        rw [mem_filter] at hx hy
        rcases hc.isClique hx.1 hy.1 hne with ⟨_, h2 | h2⟩
        · exact h2 (hx.2.trans hy.2.symm)
        · omega
      have ha2 : #(t.filter fun v => ¬ c r v.1 = 2) ≤ 2 := by
        have hsub : t.filter (fun v => ¬ c r v.1 = 2) ⊆
            t.filter (fun v => c r v.1 = 0) ∪ t.filter (fun v => c r v.1 = 1) := fun v hv => by
          rw [mem_filter] at hv; rw [mem_union, mem_filter, mem_filter]
          have := c_le r v
          rcases (by omega : c r v = 0 ∨ c r v = 1) with h | h
          · exact Or.inl ⟨hv.1, h⟩
          · exact Or.inr ⟨hv.1, h⟩
        have := card_le_card hsub
        have := card_union_le (t.filter fun v => c r v.1 = 0) (t.filter fun v => c r v.1 = 1)
        have := hone 0 (by omega); have := hone 1 (by omega); omega
      simp only [E, card_product]; nlinarith
    have hB : Set.PairwiseDisjoint (T2 : Set _) E := fun t ht t' ht' hne => disjoint_left.2 fun p hp hp' => by
      simp only [E, mem_product, mem_filter] at hp hp'
      have hne2 : p.1 ≠ p.2 := fun e => (e ▸ hp.1.2) hp.2.2
      have h2 : 1 < #(t ∩ t') := one_lt_card.2 ⟨p.1, mem_inter.2 ⟨hp.1.1, hp'.1.1⟩, p.2, mem_inter.2 ⟨hp.2.1, hp'.2.1⟩, hne2⟩
      have := hP (mem_filter.1 ht).1 (mem_filter.1 ht').1 hne
      omega
    have hU := card_biUnion hB
    have hsubWZ : T2.biUnion E ⊆ W ×ˢ Z := fun p hp => by
      obtain ⟨t, _, hpt⟩ := mem_biUnion.1 hp
      simp only [E, mem_product, mem_filter] at hpt
      exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hpt.1.2⟩, mem_filter.2 ⟨mem_univ _, hpt.2.2⟩⟩
    have hWZ : #(W ×ˢ Z) = 2 * r * 4 := by rw [card_product, hW, hZ, cN2, c2]
    have hsum : #T2 * 2 ≤ ∑ t ∈ T2, #(E t) := by simpa [smul_eq_mul] using card_nsmul_le_sum T2 (fun t => #(E t)) 2 hA
    have := card_le_card hsubWZ
    have hT1b : #T1 ≤ 1 := card_le_one.2 fun t ht t' ht' => by
      by_contra hne
      rw [hT1, mem_filter] at ht ht'
      have hu : #(t ∪ t') ≤ 4 := (card_le_card (union_subset ht.2 ht'.2)).trans_eq (by rw [hZ, c2])
      have := hP ht.1 ht'.1 hne
      have := (hT t ht.1).card_eq
      have := (hT t' ht'.1).card_eq
      have := card_union_add_card_inter t t'
      omega
    omega
