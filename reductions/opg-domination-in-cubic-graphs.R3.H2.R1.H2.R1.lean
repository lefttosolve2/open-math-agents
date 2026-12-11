import OMAReductions.R_opg_domination_in_cubic_graphs_R3_H2_R1

/-!
# Short cycles in cubic domination

In a cubic graph of order six, a chosen vertex leaves just two vertices
outside its closed neighborhood. If they are adjacent, either one covers
both. Otherwise they have the same three neighbors as the chosen vertex,
so any one of those neighbors covers both.

For larger graphs, a shortest cycle has length three, four, or five.
A triangle has three different neighbors outside it. Otherwise deleting
one of the triangle vertices and a repeated outside neighbor separates
the other two triangle vertices, contradicting 3-connectivity.
-/

namespace OMA.R_opg_domination_in_cubic_graphs_R3_H2_R1_H2_R1

open Finset SimpleGraph
open OMA.S_opg_domination_in_cubic_graphs (IsDominating IsKConnected)

/-- The triangle case, with three distinct attachment vertices. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → 12 ≤ Fintype.card V →
    ¬ G.Colorable 2 →
    (∃ a b c x y z : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      x ∉ ({a, b, c} : Finset V) ∧ y ∉ ({a, b, c} : Finset V) ∧ z ∉ ({a, b, c} : Finset V) ∧
      G.neighborFinset a = {b, c, x} ∧ G.neighborFinset b = {c, a, y} ∧ G.neighborFinset c = {a, b, z}) →
    (¬ ∃ p : (Fin (Fintype.card V / 3) × Fin 3) ≃ V,
      ∀ j, G.Adj (p (j, 0)) (p (j, 1)) ∧ G.Adj (p (j, 1)) (p (j, 2))) →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- The triangle-free cases, with girth four or five. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → 12 ≤ Fintype.card V →
    ¬ G.Colorable 2 → (G.egirth = 4 ∨ G.egirth = 5) →
    (¬ ∃ p : (Fin (Fintype.card V / 3) × Fin 3) ≃ V,
      ∀ j, G.Adj (p (j, 0)) (p (j, 1)) ∧ G.Adj (p (j, 1)) (p (j, 2))) →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

section

private theorem dominate_six {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    (hn : Fintype.card V = 6) : ∃ D : Finset V, IsDominating G D ∧ D.card ≤ 2 := by
  have hcard (u : V) : (G.neighborFinset u).card = 3 := reg.degree_eq u
  obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let C := insert a (G.neighborFinset a)
  have hC : C.card = 4 := by rw [card_insert_of_notMem (G.notMem_neighborFinset_self a), hcard]
  have outside : (univ \ C).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, hn, hC]
  obtain ⟨u, v, _, huv⟩ := card_eq_two.mp outside
  have cases_outside (w : V) : w ∉ C ↔ w = u ∨ w = v := by
    simpa using (show (w ∈ univ \ C) ↔ w ∈ ({u, v} : Finset V) by rw [huv])
  have cover (w : V) (hu : G.Adj u w ∨ u = w) (hv : G.Adj v w ∨ v = w) :
      IsDominating G ({a,w} : Finset V) := by
    intro t
    by_cases ht : t ∈ C
    · rcases mem_insert.mp ht with rfl | h
      · exact Or.inl (mem_insert_self _ _)
      · exact Or.inr ⟨a, mem_insert_self _ _, ((G.mem_neighborFinset _ _).mp h).symm⟩
    · rcases (cases_outside t).mp ht with rfl | rfl
      · rcases hu with h | rfl
        · exact Or.inr ⟨w, by simp, h⟩
        · exact Or.inl (by simp)
      · rcases hv with h | rfl
        · exact Or.inr ⟨w, by simp, h⟩
        · exact Or.inl (by simp)
  by_cases e : G.Adj u v
  · exact ⟨{a,u}, cover u (Or.inr rfl) (Or.inl e.symm), card_le_two⟩
  · have same (b c : V) (hb : b ∉ C) (hbc : ¬ G.Adj b c)
        (classify : ∀ w, w ∉ C → w = b ∨ w = c) :
        G.neighborFinset b = G.neighborFinset a := by
      apply eq_of_subset_of_card_le _ (by rw [hcard, hcard])
      intro w hw
      have hbw := (G.mem_neighborFinset b w).mp hw
      have hwa : w ≠ a := fun h => hb (mem_insert_of_mem ((G.mem_neighborFinset a b).mpr (h ▸ hbw.symm)))
      have hwC : w ∈ C := by
        by_contra h
        rcases classify w h with rfl | rfl
        · exact G.loopless.irrefl _ hbw
        · exact hbc hbw
      exact (mem_insert.mp hwC).resolve_left hwa
    have hu := same u v ((cases_outside u).mpr (Or.inl rfl)) e (fun w h => (cases_outside w).mp h)
    have hv := same v u ((cases_outside v).mpr (Or.inr rfl)) (fun h => e h.symm)
      (fun w h => ((cases_outside w).mp h).symm)
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (G.neighborFinset a).card by rw [hcard]; decide)
    refine ⟨{a,w}, cover w ?_ ?_, card_le_two⟩
    · exact Or.inl ((G.mem_neighborFinset u w).mp (hu ▸ hw))
    · exact Or.inl ((G.mem_neighborFinset v w).mp (hv ▸ hw))

private theorem third_neighbor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    ∃ x : V, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ G.neighborFinset a = {b, c, x} := by
  have hs : ({b,c} : Finset V) ⊆ G.neighborFinset a := by
    simp [insert_subset_iff, hab, hac]
  have ha : (G.neighborFinset a).card = 3 := reg.degree_eq a
  have hdiff : 0 < (G.neighborFinset a \ {b,c}).card := by
    rw [card_sdiff_of_subset hs, ha, card_insert_of_notMem (by simpa using hbc), card_singleton]
    decide
  obtain ⟨x, hx⟩ := card_pos.mp hdiff
  obtain ⟨hax, hpair⟩ := mem_sdiff.mp hx
  have hxb : x ≠ b := fun h => hpair (h ▸ mem_insert_self _ _)
  have hxc : x ≠ c := fun h => hpair (h ▸ mem_insert_of_mem (mem_singleton_self _))
  refine ⟨x, ((G.mem_neighborFinset a x).mp hax).ne.symm, hxb, hxc, ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff, hab, hac, hax]
  · rw [ha, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hxc.symm]
    · simp [hbc, hxb.symm]

private theorem distinct_attachments {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : IsKConnected G 3) (large : 4 < Fintype.card V)
    {a b c x y : V} (hac : a ≠ c) (hxa : x ≠ a)
    (ha : G.neighborFinset a = {b,c,x}) (hb : G.neighborFinset b = {c,a,y}) : x ≠ y := by
  intro hxy
  subst y
  let S : Finset V := {c,x}
  let H := G.induce (↑S : Set V)ᶜ
  have hS : S.card < 3 := lt_of_le_of_lt card_le_two (by decide)
  have connH : H.Connected := conn.2 S hS
  have haS : a ∈ (↑S : Set V)ᶜ := by simp [S, hac, hxa.symm]
  have outside : ∃ v : V, v ∉ ({a,b,c,x} : Finset V) := by
    by_contra h
    push Not at h
    have hall : (univ : Finset V) ⊆ {a,b,c,x} := fun v _ => h v
    have hbound := (card_le_card hall).trans card_le_four
    rw [card_univ] at hbound
    omega
  obtain ⟨v, hv⟩ := outside
  have hv' : v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ x := by simpa using hv
  have hvS : v ∈ (↑S : Set V)ᶜ := by simp [S, hv'.2.2.1, hv'.2.2.2]
  let p : ↥((↑S : Set V)ᶜ) := ⟨a,haS⟩
  let q : ↥((↑S : Set V)ᶜ) := ⟨v,hvS⟩
  have closed {u w : ↥((↑S : Set V)ᶜ)} (hu : u.val = a ∨ u.val = b) (huw : H.Adj u w) :
      w.val = a ∨ w.val = b := by
    have hw : w.val ≠ c ∧ w.val ≠ x := by simpa [S] using w.property
    change G.Adj u.val w.val at huw
    rcases hu with hu | hu
    · have hm := (G.mem_neighborFinset a w.val).mpr (hu ▸ huw)
      rw [ha] at hm
      exact Or.inr (by simpa [hw.1, hw.2] using hm)
    · have hm := (G.mem_neighborFinset b w.val).mpr (hu ▸ huw)
      rw [hb] at hm
      exact Or.inl (by simpa [hw.1, hw.2] using hm)
  have reach := (H.reachable_iff_reflTransGen p q).mp (connH.preconnected p q)
  have inside (t : ↥((↑S : Set V)ᶜ)) (h : Relation.ReflTransGen H.Adj p t) :
      t.val = a ∨ t.val = b := by
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hstep ih => exact closed ih hstep
  exact (inside q reach).elim hv'.1 hv'.2.1

theorem main : H1 → H2 → OMA.R_opg_domination_in_cubic_graphs_R3_H2_R1.H2 := by
  intro triangle long V _ _ G _ reg conn divisible nonbip girth noPartition
  by_cases small : Fintype.card V = 6
  · obtain ⟨D, hD, hcard⟩ := dominate_six G reg small
    exact ⟨D, hD, by omega⟩
  have large : 12 ≤ Fintype.card V := by
    have := conn.1
    obtain ⟨k, hk⟩ := divisible
    omega
  have cyc : ¬ G.IsAcyclic := fun h => (not_lt_of_ge (show (6 : ℕ∞) ≤ ⊤ by simp))
    (h.egirth_eq_top ▸ girth)
  obtain ⟨u, w, hw, he⟩ := G.exists_egirth_eq_length.mpr cyc
  have low : w.length < 6 := by exact_mod_cast he ▸ girth
  have bound := hw.three_le_length
  by_cases hthree : w.length = 3
  · obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.mpr ⟨u, w, hw, hthree⟩
    obtain ⟨a,b,c,hab,hac,hbc,-⟩ := is3Clique_iff.mp hs
    obtain ⟨x,hxa,hxb,hxc,ha⟩ := third_neighbor G reg hab hac hbc.ne
    obtain ⟨y,hyb,hyc,hya,hb⟩ := third_neighbor G reg hbc hab.symm hac.symm.ne
    obtain ⟨z,hzc,hza,hzb,hc⟩ := third_neighbor G reg hac.symm hbc.symm hab.ne
    have four : 4 < Fintype.card V := by omega
    have hxy := distinct_attachments G conn four hac.ne hxa ha hb
    have hyz := distinct_attachments G conn four hab.symm.ne hyb hb hc
    have hzx := distinct_attachments G conn four hbc.symm.ne hzc hc ha
    exact triangle V G reg conn divisible large nonbip
      ⟨a,b,c,x,y,z,hab,hac,hbc,hxy,hyz,hzx,by simp [hxa,hxb,hxc],by simp [hya,hyb,hyc],
        by simp [hza,hzb,hzc],ha,hb,hc⟩ noPartition
  · have other : w.length = 4 ∨ w.length = 5 := by omega
    have he' : G.egirth = 4 ∨ G.egirth = 5 := by
      rcases other with h | h <;> simp [he, h]
    exact long V G reg conn divisible large nonbip he' noPartition

end

end OMA.R_opg_domination_in_cubic_graphs_R3_H2_R1_H2_R1
