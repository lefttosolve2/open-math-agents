import OMAStatements.S_mo_327708
import Mathlib

theorem Y327708_key {V : Type*} [PartialOrder V] (x y z : V) (hxy : x ⋖ y) (hyz : y ⋖ z)
    (h : x ⋖ z ∨ z ⋖ x) : False := by
  rcases h with h | h
  · exact h.2 hxy.lt hyz.lt
  · exact lt_asymm (hxy.lt.trans hyz.lt) h.lt

theorem Y327708_tri {V : Type*} [PartialOrder V] (a b c : V) (hab : (SimpleGraph.hasse V).Adj a b)
    (hac : (SimpleGraph.hasse V).Adj a c) (hbc : (SimpleGraph.hasse V).Adj b c) : False := by
  rw [SimpleGraph.hasse_adj] at hab hac hbc
  rcases hab with h1 | h1 <;> rcases hac with h2 | h2 <;> rcases hbc with h3 | h3 <;>
  first
    | exact Y327708_key a b c h1 h3 (Or.inl h2)
    | exact Y327708_key a b c h1 h3 (Or.inr h2)
    | exact Y327708_key a c b h2 h3 (Or.inl h1)
    | exact Y327708_key a c b h2 h3 (Or.inr h1)
    | exact Y327708_key b a c h1 h2 (Or.inl h3)
    | exact Y327708_key b a c h1 h2 (Or.inr h3)
    | exact Y327708_key b c a h3 h2 (Or.inl h1)
    | exact Y327708_key b c a h3 h2 (Or.inr h1)
    | exact Y327708_key c a b h2 h1 (Or.inl h3)
    | exact Y327708_key c a b h2 h1 (Or.inr h3)
    | exact Y327708_key c b a h3 h1 (Or.inl h2)
    | exact Y327708_key c b a h3 h1 (Or.inr h2)

theorem Y327708_cf {V : Type*} [PartialOrder V] : (SimpleGraph.hasse V).CliqueFree 3 := by
  classical
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
  exact Y327708_tri a b c hab hac hbc

theorem Y327708_antichain {V : Type*} [PartialOrder V]
    (hc : ComplementedLattice (LowerSet V)) : SimpleGraph.hasse V = ⊥ := by
  ext a b
  simp only [SimpleGraph.hasse_adj, SimpleGraph.bot_adj, iff_false]
  have key : ∀ x y : V, x < y → False := by
    intro x y hxy
    obtain ⟨L', hL'⟩ := hc.exists_isCompl (LowerSet.Iic x)
    have hy : y ∈ ((LowerSet.Iic x ⊔ L' : LowerSet V) : Set V) := by
      rw [hL'.sup_eq_top]; simp
    rw [LowerSet.coe_sup] at hy
    rcases hy with hy | hy
    · exact absurd (LowerSet.mem_Iic_iff.1 hy) (not_le_of_gt hxy)
    · have hx' : x ∈ L' := L'.lower hxy.le hy
      have : x ∈ ((LowerSet.Iic x ⊓ L' : LowerSet V) : Set V) := by
        rw [LowerSet.coe_inf]; exact ⟨LowerSet.mem_Iic_iff.2 le_rfl, hx'⟩
      rw [hL'.inf_eq_bot] at this
      simpa using this
  rintro (h | h)
  · exact key _ _ h.lt
  · exact key _ _ h.lt

theorem OMA.solution : type_of% @OMA.S_mo_327708.main := by
  intro k A M V _ _ _ _ _ _ _ _ _ _ e
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h := (Y327708_cf (V := V)).card_edgeFinset_le (r := 2)
    simp only at h
    rw [Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by norm_num)), add_zero] at h
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    refine h.trans (Nat.div_le_div_right ?_)
    simp only [show 2 - 1 = 1 from rfl, mul_one]
    exact Nat.sub_le _ _
  · intro hs
    apply Y327708_antichain
    haveI : ComplementedLattice (Submodule A M) := inferInstance
    exact e.symm.complementedLattice
  · intro htop
    by_contra hcard
    push Not at hcard
    obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hcard
    apply Y327708_tri a b c <;> rw [htop] <;> simpa
