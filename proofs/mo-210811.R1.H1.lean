import OMAReductions.R_mo_210811_R1

-- Step mo-210811.R1.H1: hypothesis H1 of reduction mo-210811.R1
-- Credit: Claude (claude-opus-5-5)
--
-- Proof idea. Let r = |E| - n + 1 be the cycle rank and L the number of degree-1 vertices.
-- Key lemma: if every edge at a vertex u of a connected graph is a bridge, then
-- deg u <= r + L. (Each neighbour w of u roots a branch B_w; the degree sum over B_w is
-- odd, being 2 e(B_w) + 1, and at least 2|B_w| - (leaves in B_w); add up the branches.)
-- Induction on |E| with invariant r + L <= d: while some vertex u has degree > d >= r + L,
-- some edge uw is not a bridge; deleting it keeps the graph connected, lowers r by one and
-- raises L by at most one (only w can become a leaf). At the end every degree is <= d,
-- and any spanning tree works. Initially L = 0 because the minimum degree is >= 2.

namespace OMA.P_mo_210811_R1_H1


open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exists_root (G : SimpleGraph V) (u : V) :
    ∀ {x y : V} (_ : G.Walk x y), x ≠ u → y = u →
      ∃ w, G.Adj u w ∧ (G.deleteIncidenceSet u).Reachable x w := by
  intro x y p
  induction p with
  | nil => intro h1 h2; exact absurd h2 h1
  | @cons a b c h q ih =>
    intro ha hc
    by_cases hb : b = u
    · subst hb; exact ⟨a, h.symm, Reachable.refl _⟩
    · obtain ⟨w, hw, hr⟩ := ih hb hc
      refine ⟨w, hw, ?_⟩
      have : (G.deleteIncidenceSet u).Adj a b := deleteIncidenceSet_adj.mpr ⟨h, ha, hb⟩
      exact this.reachable.trans hr

lemma uniq_root (G : SimpleGraph V) (u : V)
    (hb : ∀ w, G.Adj u w → G.IsBridge s(u, w)) {w w' : V}
    (hw : G.Adj u w) (hw' : G.Adj u w')
    (hr : (G.deleteIncidenceSet u).Reachable w w') : w = w' := by
  by_contra hne
  have hbr := hb w' hw'
  rw [isBridge_iff] at hbr
  apply hbr
  have h1 : (G.deleteEdges {s(u, w')}).Adj u w := by
    rw [deleteEdges_adj]
    refine ⟨hw, ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨h1, _⟩
    · exact hne h
    · exact hw'.ne h1
  have hle : G.deleteIncidenceSet u ≤ G.deleteEdges {s(u, w')} := by
    intro a b hab
    rw [deleteIncidenceSet_adj] at hab
    rw [deleteEdges_adj]
    refine ⟨hab.1, ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h, _⟩ | ⟨_, h⟩
    · exact hab.2.1 h
    · exact hab.2.2 h
  exact h1.reachable.trans (hr.mono hle)

lemma key (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (u : V)
    (hb : ∀ w, G.Adj u w → G.IsBridge s(u, w)) :
    G.degree u + Fintype.card V ≤
      #G.edgeFinset + 1 + #(univ.filter (fun x => G.degree x = 1)) := by
  classical
  set K := G.deleteIncidenceSet u with hK
  have hroot : ∀ x, x ≠ u → ∃ w, G.Adj u w ∧ K.Reachable x w := by
    intro x hx
    obtain ⟨p⟩ := hG.preconnected x u
    exact exists_root G u p hx rfl
  let β : V → V := fun x => if h : ∃ w, G.Adj u w ∧ K.Reachable x w then h.choose else u
  have hβ : ∀ x, x ≠ u → G.Adj u (β x) ∧ K.Reachable x (β x) := by
    intro x hx
    have h := hroot x hx
    simp only [β, dif_pos h]
    exact h.choose_spec
  have βconst : ∀ x y, K.Adj x y → β x = β y := by
    intro x y hxy
    have hx : x ≠ u := (deleteIncidenceSet_adj.mp hxy).2.1
    have hy : y ≠ u := (deleteIncidenceSet_adj.mp hxy).2.2
    exact uniq_root G u hb (hβ x hx).1 (hβ y hy).1
      ((hβ x hx).2.symm.trans (hxy.reachable.trans (hβ y hy).2))
  have βN : ∀ x, G.Adj u x → β x = x := by
    intro x hx
    have hxu : x ≠ u := hx.ne.symm
    exact uniq_root G u hb (hβ x hxu).1 hx (hβ x hxu).2.symm
  have degpos : ∀ x, x ≠ u → 1 ≤ G.degree x := by
    intro x hx
    obtain ⟨p⟩ := hG.preconnected x u
    cases p with
    | nil => exact absurd rfl hx
    | cons h _ =>
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt ((G.degree_pos_iff_exists_adj x).mpr ⟨_, h⟩))
  set N := G.neighborFinset u with hN
  set s := univ.erase u with hs
  have hmaps : ∀ x ∈ s, β x ∈ N := by
    intro x hx
    rw [hN, mem_neighborFinset]
    exact (hβ x (Finset.ne_of_mem_erase hx)).1
  -- per-branch facts
  have hbranch : ∀ w ∈ N,
      2 * #(s.filter (fun x => β x = w)) + 1 ≤
        (∑ x ∈ s.filter (fun x => β x = w), G.degree x) +
          2 * #((s.filter (fun x => β x = w)).filter (fun x => G.degree x = 1)) := by
    intro w hwN
    rw [hN, mem_neighborFinset] at hwN
    set B := s.filter (fun x => β x = w) with hB
    have hmemB : ∀ x, x ∈ B ↔ x ≠ u ∧ β x = w := by
      intro x; simp [hB, hs, and_comm]
    -- the branch graph
    let H : SimpleGraph V :=
      { Adj := fun x y => K.Adj x y ∧ β x = w
        symm := ⟨fun x y (h : K.Adj x y ∧ β x = w) =>
          (⟨h.1.symm, (βconst x y h.1).symm.trans h.2⟩ : K.Adj y x ∧ β y = w)⟩
        loopless := ⟨fun x (h : K.Adj x x ∧ β x = w) => h.1.ne rfl⟩ }
    have hHdeg : ∀ x ∈ B, H.degree x + (if G.Adj x u then 1 else 0) = G.degree x := by
      intro x hx
      have hx' := (hmemB x).mp hx
      have hset : H.neighborFinset x = (G.neighborFinset x).erase u := by
        ext y
        simp only [mem_neighborFinset, mem_erase]
        change (K.Adj x y ∧ β x = w) ↔ _
        rw [hK, deleteIncidenceSet_adj]
        constructor
        · rintro ⟨⟨h1, _, h3⟩, _⟩; exact ⟨h3, h1⟩
        · rintro ⟨h3, h1⟩; exact ⟨⟨h1, hx'.1, h3⟩, hx'.2⟩
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hset]
      split_ifs with hadj
      · exact card_erase_add_one ((mem_neighborFinset _ _ _).mpr hadj)
      · rw [add_zero]
        congr 1
        exact erase_eq_of_notMem (by rw [mem_neighborFinset]; exact hadj)
    have hHzero : ∀ x, x ∉ B → H.degree x = 0 := by
      intro x hx
      rw [← card_neighborFinset_eq_degree, card_eq_zero]
      ext y
      simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      apply hx
      rw [hmemB]
      exact ⟨(deleteIncidenceSet_adj.mp h1).2.1, h2⟩
    have hsumH : ∑ x ∈ B, H.degree x = 2 * #H.edgeFinset := by
      rw [← sum_degrees_eq_twice_card_edges]
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      intro x _ hx
      exact hHzero x hx
    have hadjB : B.filter (fun x => G.Adj x u) = {w} := by
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hxB, hxu⟩
        have := (hmemB x).mp hxB
        rw [← this.2, βN x hxu.symm]
      · intro hx
        rw [hx]
        exact ⟨(hmemB _).mpr ⟨hwN.ne.symm, βN _ hwN⟩, hwN.symm⟩
    have hS : ∑ x ∈ B, G.degree x = 2 * #H.edgeFinset + 1 := by
      rw [← Finset.sum_congr rfl hHdeg, Finset.sum_add_distrib, hsumH, Finset.sum_boole]
      simp only [Nat.cast_id]
      rw [hadjB, card_singleton]
    have hge : ∀ x ∈ B, 2 ≤ G.degree x + (if G.degree x = 1 then 1 else 0) := by
      intro x hx
      have := degpos x ((hmemB x).mp hx).1
      split_ifs with h <;> omega
    have hsum2 : 2 * #B ≤ (∑ x ∈ B, G.degree x) + #(B.filter (fun x => G.degree x = 1)) := by
      have := Finset.sum_le_sum hge
      rw [Finset.sum_add_distrib, Finset.sum_boole] at this
      simpa [mul_comm] using this
    omega
  -- assemble
  have hsum := Finset.sum_le_sum hbranch
  have hA : ∑ w ∈ N, #(s.filter (fun x => β x = w)) = #s :=
    (card_eq_sum_card_fiberwise (fun x hx => hmaps x hx)).symm
  have hD : ∑ w ∈ N, ∑ x ∈ s.filter (fun x => β x = w), G.degree x = ∑ x ∈ s, G.degree x :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  have hL : ∑ w ∈ N, #((s.filter (fun x => β x = w)).filter (fun x => G.degree x = 1)) =
      #(s.filter (fun x => G.degree x = 1)) := by
    rw [card_eq_sum_card_fiberwise (f := β) (t := N)
      (fun x hx => hmaps x (Finset.mem_of_mem_filter x hx))]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.filter_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hA, hD, hL, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hhand := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase _ _ (mem_univ u)] at hhand
  have hsV : #s = Fintype.card V - 1 := by rw [hs, card_erase_of_mem (mem_univ u), card_univ]
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hNdeg : #N = G.degree u := card_neighborFinset_eq_degree G u
  have hleafle : #(s.filter (fun x => G.degree x = 1)) ≤
      #(univ.filter (fun x => G.degree x = 1)) :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  rw [← hs] at hhand
  omega

lemma gen (d : ℕ) (hd : 2 ≤ d) : ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
    #G.edgeFinset = m → G.Connected →
    #G.edgeFinset + 1 + #(univ.filter (fun x => G.degree x = 1)) ≤ Fintype.card V + d →
    ∃ T ≤ G, T.IsTree ∧ ∀ v, Nat.card (T.neighborSet v) ≤ d := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ hm hG hcount
  by_cases hall : ∀ v, G.degree v ≤ d
  · obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    refine ⟨T, hTG, hT, fun v => ?_⟩
    calc Nat.card (T.neighborSet v) ≤ Nat.card (G.neighborSet v) :=
          Nat.card_mono (Set.toFinite _) (fun y hy => hTG hy)
      _ = G.degree v := by rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
      _ ≤ d := hall v
  · push_neg at hall
    obtain ⟨u, hu⟩ := hall
    have hnb : ¬ ∀ w, G.Adj u w → G.IsBridge s(u, w) := by
      intro hb
      have := key G hG u hb
      omega
    push_neg at hnb
    obtain ⟨w, huw, hnbr⟩ := hnb
    rw [isBridge_iff, not_not] at hnbr
    classical
    set G' := G.deleteEdges {s(u, w)} with hG'
    have hG'adj : ∀ a b, G'.Adj a b ↔ G.Adj a b ∧ ¬ ((a = u ∧ b = w) ∨ (a = w ∧ b = u)) := by
      intro a b
      rw [hG', deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    have hG'le : G' ≤ G := deleteEdges_le _
    have hG'conn : G'.Connected := by
      rw [connected_iff] at hG ⊢
      refine ⟨fun a b => ?_, hG.2⟩
      obtain ⟨p⟩ := hG.1 a b
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b c h q ih2 =>
        refine Reachable.trans ?_ ih2
        by_cases he : (a = u ∧ b = w) ∨ (a = w ∧ b = u)
        · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnbr
          · exact hnbr.symm
        · exact ((hG'adj a b).mpr ⟨h, he⟩).reachable
    have hnbr_other : ∀ x, x ≠ u → x ≠ w → G'.neighborFinset x = G.neighborFinset x := by
      intro x hxu hxw
      ext y
      simp only [mem_neighborFinset, hG'adj]
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> contradiction⟩
    have hnbr_u : G'.neighborFinset u = (G.neighborFinset u).erase w := by
      ext y
      simp only [mem_neighborFinset, mem_erase, hG'adj]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 (by simp [h]), h1⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h1 h
        · exact huw.ne h
    have hdeg_other : ∀ x, x ≠ u → x ≠ w → G'.degree x = G.degree x := by
      intro x hxu hxw
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnbr_other x hxu hxw]
    have hdeg_u : G'.degree u + 1 = G.degree u := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnbr_u]
      exact card_erase_add_one ((mem_neighborFinset _ _ _).mpr huw)
    have hedge : G'.edgeFinset = G.edgeFinset.erase s(u, w) := by
      ext e
      simp [hG', edgeFinset, edgeSet_deleteEdges, and_comm]
    have hecard : #G'.edgeFinset + 1 = #G.edgeFinset := by
      rw [hedge]
      exact card_erase_add_one (by rw [mem_edgeFinset]; exact huw)
    have hleaf : univ.filter (fun x => G'.degree x = 1) ⊆
        insert w (univ.filter (fun x => G.degree x = 1)) := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_insert, mem_filter]
      by_cases hxw : x = w
      · exact Or.inl hxw
      · by_cases hxu : x = u
        · subst hxu; omega
        · exact Or.inr ⟨mem_univ _, (hdeg_other x hxu hxw) ▸ hx.2⟩
    have hleafc := (card_le_card hleaf).trans (card_insert_le _ _)
    obtain ⟨T, hT, hTt, hTd⟩ := ih #G'.edgeFinset (by omega) G' rfl hG'conn (by omega)
    exact ⟨T, hT.trans hG'le, hTt, hTd⟩

end OMA.P_mo_210811_R1_H1

open SimpleGraph in
theorem OMA.solution : OMA.R_mo_210811_R1.H1 := by
  unfold OMA.R_mo_210811_R1.H1
  intro n d _ hd G _ hG hdeg hE
  have hL : Finset.univ.filter (fun x => G.degree x = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    have := hdeg x
    omega
  obtain ⟨T, hT, hTt, hTd⟩ := OMA.P_mo_210811_R1_H1.gen d hd _ G rfl hG (by rw [hL, Finset.card_empty, Fintype.card_fin]; omega)
  exact ⟨T, hT, hTt, hTd⟩

