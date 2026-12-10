import FormalConjectures.ErdosProblems.«767»

/-! Czipszer bound: a longest-path argument yields a vertex of degree ≤ k+1 in every nonempty subset. -/

open SimpleGraph Erdos767

theorem OMA.solution : type_of% @Erdos767.erdos_767.variants.czipszer := by
  classical
  intro k n
  unfold Erdos767.g
  refine csSup_le' ?_
  rintro _ ⟨G, hG, rfl⟩
  have hedge : ∀ S : Finset (Fin n),
      (G.edgeFinset.filter fun e => ∀ z ∈ e, z ∈ S).card ≤ (k + 1) * S.card := by
    intro S; induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · simp [Finset.filter_eq_empty_iff, Sym2.forall]
      · have hdeg : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ k + 1 := by
          let P (m : ℕ) := ∃ (u w : Fin n) (p : G.Walk u w), p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧ p.length = m
          have hP0 : P 0 := ⟨s, s, .nil, by simp, by simp [hs], rfl⟩
          have hPb (m) (hm : P m) : m ≤ n := by obtain ⟨_, _, p, hp, -, rfl⟩ := hm; simpa using hp.length_lt.le
          obtain ⟨u, w, p, hp, hpS, hpl⟩ : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le _) hP0
          refine ⟨u, hpS u p.start_mem_support, by_contra fun hlt => ?_⟩
          push Not at hlt
          set N := S.filter (G.Adj u)
          have hN : ∀ y ∈ N, y ∈ p.support := fun y hy => by_contra fun hyp => by
            rw [Finset.mem_filter] at hy
            have hP : P (Nat.findGreatest P n + 1) :=
              ⟨y, w, .cons hy.2.symm p, hp.cons hyp, by simpa [hy.1] using hpS, by simp [hpl]⟩
            have := Nat.le_findGreatest (hPb _ hP) hP; omega
          obtain ⟨x, hxN, hxmax⟩ := N.exists_max_image (p.support.idxOf ·) (Finset.card_pos.1 (by omega))
          have hxp := hN x hxN
          have hux : G.Adj u x := (Finset.mem_filter.mp hxN).2
          set q := p.takeUntil x hxp with hqdef
          have hqpath : q.IsPath := hp.takeUntil hxp
          have hyq : ∀ y ∈ N, y ∈ q.support := fun y hy => by
            rw [hqdef, Walk.takeUntil_eq_take, Walk.support_copy, Walk.support_take, List.mem_take_iff_getElem]
            have hyl := List.idxOf_lt_length_iff.2 (hN y hy)
            have := hxmax y hy
            exact ⟨p.support.idxOf y, by omega, List.getElem_idxOf hyl⟩
          obtain ⟨y0, hy0N, hy0x⟩ := N.exists_mem_ne (by omega) x
          let c : G.Walk u u := .cons hux q.reverse
          have hc : c.IsCycle := (Walk.cons_isCycle_iff _ hux).2 ⟨hqpath.reverse, fun he => by
            have := hyq y0 hy0N
            rw [hqpath.eq_adj_toWalk_of_mem_edges (by simpa using he)] at this
            simp [hy0x, (Finset.mem_filter.1 hy0N).2.ne'] at this⟩
          have hTcard : k ≤ ((N.erase x).erase q.snd).card := by
            have := Finset.pred_card_le_card_erase (s := N) (a := x)
            have := Finset.pred_card_le_card_erase (s := N.erase x) (a := q.snd); omega
          refine hG ⟨u, c, hc, _, (Finset.orderEmbOfCardLe _ hTcard).injective, fun i => ?_⟩
          have ⟨hysnd, hyT⟩ := Finset.mem_erase.1 (Finset.orderEmbOfCardLe_mem _ hTcard i)
          have ⟨hyx, hyN⟩ := Finset.mem_erase.1 hyT
          simp [Walk.isChord_sym2Mk, c, hyx, hux.ne, hyq _ hyN, mt hqpath.eq_snd_of_mem_edges hysnd,
            (Finset.mem_filter.1 hyN).2]
        obtain ⟨v, hvS, hv⟩ := hdeg
        have := ih _ (Finset.erase_ssubset hvS)
        have := Finset.card_image_le (s := S.filter (G.Adj v)) (f := (s(v, ·)))
        rw [← Finset.card_erase_add_one hvS, mul_add_one]
        refine (Finset.card_le_card (t := G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S.erase v) ∪
          (S.filter (G.Adj v)).image (s(v, ·))) fun e he => ?_).trans ((Finset.card_union_le _ _).trans (by omega))
        induction e using Sym2.ind with | h a b => simp at he ⊢; grind [SimpleGraph.adj_comm]
  simpa using hedge .univ
