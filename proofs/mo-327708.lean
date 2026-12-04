import OMAStatements.S_mo_327708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327708.main := by
  intro k A M V _ _ _ _ _ _ _ _ _ _ _diagram
  classical
  have key : ∀ x y z : V, x ⋖ y → y ⋖ z → (x ⋖ z ∨ z ⋖ x) → False := by
    intro x y z hxy hyz h
    rcases h with h | h
    · exact h.2 hxy.lt hyz.lt
    · exact lt_asymm (hxy.lt.trans hyz.lt) h.lt
  have tri : ∀ a b c : V, (SimpleGraph.hasse V).Adj a b → (SimpleGraph.hasse V).Adj a c →
      (SimpleGraph.hasse V).Adj b c → False := by
    intro a b c h1 h2 h3
    rw [SimpleGraph.hasse_adj] at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact key a b c h1 h3 (Or.inl h2)
    · exact key a c b h2 h3 (Or.inl h1)
    · exact key a b c h1 h3 (Or.inr h2)
    · exact key c a b h2 h1 (Or.inl h3)
    · exact key b a c h1 h2 (Or.inl h3)
    · exact key b a c h1 h2 (Or.inr h3)
    · exact key b c a h3 h2 (Or.inl h1)
    · exact key c b a h3 h1 (Or.inl h2)
  have cf : (SimpleGraph.hasse V).CliqueFree 3 := by
    intro t ht
    rw [SimpleGraph.is3Clique_iff] at ht
    obtain ⟨a, b, c, h1, h2, h3, _⟩ := ht
    exact tri a b c h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · have hb := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) cf
    simp only at hb
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hc : (Fintype.card V % 2).choose 2 = 0 :=
      Nat.choose_eq_zero_of_lt (by have := Nat.mod_lt (Fintype.card V) two_pos; omega)
    have e1 : (2:ℕ) - 1 = 1 := by norm_num
    have e2 : (2:ℕ) * 2 = 4 := by norm_num
    rw [hc, add_zero, e1, e2, mul_one] at hb
    calc _ ≤ _ := hb
      _ ≤ Fintype.card V ^ 2 / 4 := Nat.div_le_div_right (Nat.sub_le _ _)
  · intro hss
    have hc : ComplementedLattice (LowerSet V) :=
      _diagram.complementedLattice_iff.mpr ((isSemisimpleModule_iff A M).mp hss)
    have key2 : ∀ x y : V, ¬ x < y := by
      intro x y hxy
      obtain ⟨L', hL'⟩ := hc.exists_isCompl (LowerSet.Iic x)
      have hb : y ∈ (LowerSet.Iic x ⊔ L') := by
        rw [hL'.sup_eq_top]
        exact LowerSet.mem_top
      rw [LowerSet.mem_sup_iff] at hb
      rcases hb with hb | hb
      · exact lt_irrefl x (hxy.trans_le (LowerSet.mem_Iic_iff.mp hb))
      · have hx : x ∈ L' := L'.lower hxy.le hb
        have hmem : x ∈ LowerSet.Iic x ⊓ L' :=
          LowerSet.mem_inf_iff.mpr ⟨LowerSet.mem_Iic_iff.mpr le_rfl, hx⟩
        rw [hL'.inf_eq_bot] at hmem
        exact LowerSet.notMem_bot hmem
    ext a b
    simp only [SimpleGraph.hasse_adj, SimpleGraph.bot_adj, iff_false]
    rintro (h | h)
    · exact key2 _ _ h.lt
    · exact key2 _ _ h.lt
  · intro htop
    by_contra hcard
    push_neg at hcard
    obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hcard
    have hadj : ∀ x y : V, x ≠ y → (SimpleGraph.hasse V).Adj x y := by
      intro x y hxy
      rw [htop]
      exact hxy
    exact tri a b c (hadj a b hab) (hadj a c hac) (hadj b c hbc)