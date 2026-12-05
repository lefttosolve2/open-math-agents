import OMAStatements.S_mo_327708
import Mathlib

-- The Hasse diagram of a partial order contains no triangle.
theorem OMA.hasse_tri {V : Type*} [PartialOrder V] (a b c : V)
    (hab : (SimpleGraph.hasse V).Adj a b) (hac : (SimpleGraph.hasse V).Adj a c)
    (hbc : (SimpleGraph.hasse V).Adj b c) : False := by
  rw [SimpleGraph.hasse_adj] at hab hac hbc
  rcases hab with hab | hab <;> rcases hac with hac | hac <;> rcases hbc with hbc | hbc
  · exact hac.2 hab.lt hbc.lt
  · exact hab.2 hac.lt hbc.lt
  · exact lt_asymm (lt_trans hab.lt hbc.lt) hac.lt
  · exact hbc.2 hac.lt hab.lt
  · exact hbc.2 hab.lt hac.lt
  · exact lt_asymm (lt_trans hab.lt hac.lt) hbc.lt
  · exact hab.2 hbc.lt hac.lt
  · exact hac.2 hbc.lt hab.lt

theorem OMA.hasse_cliqueFree {V : Type*} [PartialOrder V] :
    (SimpleGraph.hasse V).CliqueFree 3 := by
  classical
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  exact OMA.hasse_tri a b c hab hac hbc

theorem OMA.solution : type_of% @OMA.S_mo_327708.main := by
  intro k A M V _ _ _ _ _ _ _ _ _ _ diagram
  refine ⟨?_, ?_, ?_⟩
  · classical
    have h := (OMA.hasse_cliqueFree (V := V)).card_edgeFinset_le (r := 2)
    simp only at h
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    refine h.trans ?_
    have h0 : (Fintype.card V % 2).choose 2 = 0 :=
      Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by norm_num))
    rw [h0, add_zero]
    have h1 : (Fintype.card V ^ 2 - (Fintype.card V % 2) ^ 2) * (2 - 1) ≤ Fintype.card V ^ 2 := by
      simp
    exact Nat.div_le_div_right h1
  · intro hss
    have hc : ComplementedLattice (LowerSet V) := diagram.symm.complementedLattice
    have key : ∀ a b : V, ¬ a < b := by
      intro a b hlt
      obtain ⟨L', hL'⟩ := exists_isCompl (LowerSet.Iic a)
      have hb : b ∈ (LowerSet.Iic a ⊔ L' : LowerSet V) := by
        rw [hL'.sup_eq_top]; trivial
      rw [LowerSet.mem_sup_iff] at hb
      rcases hb with hb | hb
      · exact absurd (LowerSet.mem_Iic_iff.mp hb) (not_le_of_gt hlt)
      · have ha' : a ∈ L' := L'.lower hlt.le hb
        have ha : a ∈ (LowerSet.Iic a ⊓ L' : LowerSet V) :=
          LowerSet.mem_inf_iff.mpr ⟨LowerSet.mem_Iic_iff.mpr le_rfl, ha'⟩
        rw [hL'.inf_eq_bot] at ha
        exact LowerSet.notMem_bot ha
    ext a b
    simp only [SimpleGraph.hasse_adj, SimpleGraph.bot_adj, iff_false]
    rintro (h | h)
    · exact key _ _ h.lt
    · exact key _ _ h.lt
  · intro htop
    by_contra hcon
    rw [not_le, Fintype.two_lt_card_iff] at hcon
    obtain ⟨a, b, c, hab, hac, hbc⟩ := hcon
    refine OMA.hasse_tri a b c ?_ ?_ ?_ <;> rw [htop] <;> simpa
