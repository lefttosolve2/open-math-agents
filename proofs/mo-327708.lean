import OMAStatements.S_mo_327708

namespace OMA.P_mo_327708

open OMA.S_mo_327708
open scoped BigOperators

private lemma hasse_triangle_free {V : Type*} [PartialOrder V] {a b c : V}
    (hab : (SimpleGraph.hasse V).Adj a b)
    (hbc : (SimpleGraph.hasse V).Adj b c)
    (hac : (SimpleGraph.hasse V).Adj a c) : False := by
  simp only [SimpleGraph.hasse_adj] at hab hbc hac
  rcases hab with h1 | h1 <;> rcases hbc with h2 | h2 <;> rcases hac with h3 | h3
  · exact h3.2 h1.lt h2.lt
  · exact lt_asymm (lt_trans h1.lt h2.lt) h3.lt
  · exact h1.2 h3.lt h2.lt
  · exact h2.2 h3.lt h1.lt
  · exact h2.2 h1.lt h3.lt
  · exact h1.2 h2.lt h3.lt
  · exact lt_asymm (lt_trans h2.lt h1.lt) h3.lt
  · exact h3.2 h2.lt h1.lt

private lemma mantel_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c → False) :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 := by
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) hne
    let A : Finset V := G.neighborFinset v
    let B : Finset V := Finset.univ \ A
    have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
      intro x hx y hy hxy
      rw [SimpleGraph.mem_neighborFinset] at hx hy
      exact htf v x y hx hxy hy
    have hcard_sum : A.card + B.card = Fintype.card V := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) A
      simpa [B, add_comm] using h1
    have hA_card : A.card = G.degree v := G.card_neighborFinset_eq_degree (v := v)
    have hbound : G.edgeFinset.card ≤ ∑ u ∈ B, G.degree u := by
      let f : Sym2 V → Finset (V × V) := fun e =>
        Finset.univ.filter (fun p : V × V => p.1 ∈ B ∧ s(p.1, p.2) = e ∧ G.Adj p.1 p.2)
      have h_each : ∀ e ∈ G.edgeFinset, 1 ≤ (f e).card := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
          by_cases hx : x ∈ B
          · exact Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, rfl, hxy⟩⟩
          · have hxA : x ∈ A := by
              simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hx
              exact hx
            have hyB : y ∈ B := by
              simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and]
              intro hyA
              exact hA_indep x hxA y hyA hxy
            exact Finset.card_pos.mpr ⟨(y, x),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB, Sym2.eq_swap, hxy.symm⟩⟩
      have hsum1 : G.edgeFinset.card ≤ ∑ e ∈ G.edgeFinset, (f e).card := by
        calc
          G.edgeFinset.card = ∑ _e ∈ G.edgeFinset, 1 := by simp
          _ ≤ ∑ e ∈ G.edgeFinset, (f e).card := Finset.sum_le_sum h_each
      have hdisj : (G.edgeFinset : Set (Sym2 V)).PairwiseDisjoint f := by
        intro e₁ _ e₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [f, Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.2.1.symm.trans hp₂.2.2.1)
      have hbiUnion : (G.edgeFinset.biUnion f).card = ∑ e ∈ G.edgeFinset, (f e).card :=
        Finset.card_biUnion hdisj
      have hsub : G.edgeFinset.biUnion f ⊆ B.biUnion (fun u => (G.neighborFinset u).map
          ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        intro p hp
        simp only [Finset.mem_biUnion, f, Finset.mem_filter, Finset.mem_map,
          SimpleGraph.mem_neighborFinset] at hp ⊢
        rcases hp with ⟨_, _, _, hpB, _, hadj⟩
        exact ⟨p.1, hpB, p.2, hadj, rfl⟩
      have hcard_rhs :
          (B.biUnion (fun u => (G.neighborFinset u).map
            ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩)).card =
          ∑ u ∈ B, G.degree u := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_map, G.card_neighborFinset_eq_degree]
        · intro u₁ _ u₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          simp only [Finset.mem_map] at hp₁ hp₂
          rcases hp₁ with ⟨w₁, _, rfl⟩
          rcases hp₂ with ⟨w₂, _, h⟩
          exact hne (Prod.mk.inj h).1.symm
      calc
        G.edgeFinset.card ≤ ∑ e ∈ G.edgeFinset, (f e).card := hsum1
        _ = (G.edgeFinset.biUnion f).card := hbiUnion.symm
        _ ≤ _ := Finset.card_le_card hsub
        _ = ∑ u ∈ B, G.degree u := hcard_rhs
    have hsum_le : ∑ u ∈ B, G.degree u ≤ B.card * A.card := by
      calc
        ∑ u ∈ B, G.degree u ≤ ∑ _u ∈ B, G.degree v :=
          Finset.sum_le_sum fun u _ => hvmax u (Finset.mem_univ u)
        _ = B.card * G.degree v := by rw [Finset.sum_const, smul_eq_mul]
        _ = B.card * A.card := by rw [hA_card]
    have ham : 4 * (B.card * A.card) ≤ (A.card + B.card) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
    rw [hcard_sum] at ham
    have hle : G.edgeFinset.card ≤ B.card * A.card := hbound.trans hsum_le
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have he : G.edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ x _ =>
        have : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
        rw [hne] at this
        exact (Finset.notMem_empty x this).elim
    rw [he, Finset.card_empty]
    exact Nat.zero_le _

theorem solution : type_of% @OMA.S_mo_327708.main := by
  intro k A M V _ _ _ _ _ _ _ _ _ _ diagram
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hncard : (SimpleGraph.hasse V).edgeSet.ncard = (SimpleGraph.hasse V).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hncard]
    exact mantel_bound (SimpleGraph.hasse V) fun a b c => hasse_triangle_free
  · intro hss
    ext a b
    simp only [SimpleGraph.bot_adj, iff_false, SimpleGraph.hasse_adj]
    rintro (h | h)
    · obtain ⟨J', hcompl'⟩ := hss.exists_isCompl (diagram (LowerSet.Iic a))
      let I : LowerSet V := LowerSet.Iic a
      let J : LowerSet V := diagram.symm J'
      have hdisj : I ⊓ J = ⊥ := diagram.injective (by
        rw [map_inf, map_bot]
        simpa [I, J] using hcompl'.disjoint.eq_bot)
      have hcodisj : I ⊔ J = ⊤ := diagram.injective (by
        rw [map_sup, map_top]
        simpa [I, J] using hcompl'.codisjoint.eq_top)
      have hb_union : b ∈ (I ⊔ J : LowerSet V) := by
        rw [hcodisj]
        trivial
      have hb_or : b ∈ I ∨ b ∈ J := hb_union
      rcases hb_or with hbI | hbJ
      · exact not_le_of_gt h.lt hbI
      · have haJ : a ∈ J := J.lower h.lt.le hbJ
        have haI : a ∈ I := le_rfl
        have ha_bot : a ∈ (I ⊓ J : LowerSet V) := ⟨haI, haJ⟩
        rw [hdisj] at ha_bot
        exact ha_bot
    · obtain ⟨J', hcompl'⟩ := hss.exists_isCompl (diagram (LowerSet.Iic b))
      let I : LowerSet V := LowerSet.Iic b
      let J : LowerSet V := diagram.symm J'
      have hdisj : I ⊓ J = ⊥ := diagram.injective (by
        rw [map_inf, map_bot]
        simpa [I, J] using hcompl'.disjoint.eq_bot)
      have hcodisj : I ⊔ J = ⊤ := diagram.injective (by
        rw [map_sup, map_top]
        simpa [I, J] using hcompl'.codisjoint.eq_top)
      have ha_union : a ∈ (I ⊔ J : LowerSet V) := by
        rw [hcodisj]
        trivial
      have ha_or : a ∈ I ∨ a ∈ J := ha_union
      rcases ha_or with haI | haJ
      · exact not_le_of_gt h.lt haI
      · have hbJ : b ∈ J := J.lower h.lt.le haJ
        have hbI : b ∈ I := le_rfl
        have hb_bot : b ∈ (I ⊓ J : LowerSet V) := ⟨hbI, hbJ⟩
        rw [hdisj] at hb_bot
        exact hb_bot
  · intro htop
    by_contra hgt
    push Not at hgt
    have hlt3 : 2 < Fintype.card V := hgt
    obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      have h1 : ∃ a : V, True := by
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        exact ⟨Classical.arbitrary V, trivial⟩
      obtain ⟨a, -⟩ := h1
      have h2 : ∃ b : V, a ≠ b := by
        by_contra hall
        push Not at hall
        have : Fintype.card V ≤ 1 := by
          rw [Fintype.card_le_one_iff]
          intro x y
          rw [← hall x, ← hall y]
        omega
      obtain ⟨b, hab⟩ := h2
      have h3 : ∃ c : V, c ∉ ({a, b} : Finset V) := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ {a, b} := fun x _ => hall x
        have hle := Finset.card_le_card hsub
        have h2le : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
        have : Fintype.card V ≤ 2 := le_trans hle h2le
        omega
      obtain ⟨c, hc⟩ := h3
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact ⟨a, b, c, hab, Ne.symm hc.1, Ne.symm hc.2⟩
    have hadj_ab : (SimpleGraph.hasse V).Adj a b := by rw [htop]; exact hab
    have hadj_bc : (SimpleGraph.hasse V).Adj b c := by rw [htop]; exact hbc
    have hadj_ac : (SimpleGraph.hasse V).Adj a c := by rw [htop]; exact hac
    exact hasse_triangle_free hadj_ab hadj_bc hadj_ac

end OMA.P_mo_327708

theorem OMA.solution : type_of% @OMA.S_mo_327708.main :=
  OMA.P_mo_327708.solution
