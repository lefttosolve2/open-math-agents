import OMAReductions.R_opg_jorgensens_conjecture_R1

-- Step opg-jorgensens-conjecture.R1.H1: hypothesis H1 of reduction opg-jorgensens-conjecture.R1
-- Credit: @MatEE404
-- H1 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),     Fintype.card V = 8 → IsKConnected G 6 → ¬ HasK6Minor G → IsApex G

namespace OMA.Jorgensen8

open OMA.S_opg_jorgensens_conjecture SimpleGraph

/-- The six branch sets: two adjacent pairs and four singletons. -/
def branch {V : Type} (p1 p2 p3 p4 q1 q2 q3 q4 : V) : Fin 6 → Set V
  | ⟨0, _⟩ => {p1, p2}
  | ⟨1, _⟩ => {p3, p4}
  | ⟨2, _⟩ => {q1}
  | ⟨3, _⟩ => {q2}
  | ⟨4, _⟩ => {q3}
  | ⟨5, _⟩ => {q4}

lemma adj_ss {V : Type} {G : SimpleGraph V} {s t : V} (h : G.Adj s t) :
    ∃ x ∈ ({s} : Set V), ∃ y ∈ ({t} : Set V), G.Adj x y :=
  ⟨s, rfl, t, rfl, h⟩

lemma adj_ss' {V : Type} {G : SimpleGraph V} {s t : V} (h : G.Adj t s) :
    ∃ x ∈ ({s} : Set V), ∃ y ∈ ({t} : Set V), G.Adj x y :=
  ⟨s, rfl, t, rfl, h.symm⟩

lemma adj_ps {V : Type} {G : SimpleGraph V} {p p' s : V} (h : G.Adj s p ∨ G.Adj s p') :
    ∃ x ∈ ({p, p'} : Set V), ∃ y ∈ ({s} : Set V), G.Adj x y := by
  rcases h with h | h
  · exact ⟨p, by simp, s, rfl, h.symm⟩
  · exact ⟨p', by simp, s, rfl, h.symm⟩

lemma adj_sp {V : Type} {G : SimpleGraph V} {p p' s : V} (h : G.Adj s p ∨ G.Adj s p') :
    ∃ x ∈ ({s} : Set V), ∃ y ∈ ({p, p'} : Set V), G.Adj x y := by
  rcases h with h | h
  · exact ⟨s, rfl, p, by simp, h⟩
  · exact ⟨s, rfl, p', by simp, h⟩

lemma adj_pp {V : Type} {G : SimpleGraph V} {p p' r r' : V} (h : G.Adj r p ∨ G.Adj r p') :
    ∃ x ∈ ({p, p'} : Set V), ∃ y ∈ ({r, r'} : Set V), G.Adj x y := by
  rcases h with h | h
  · exact ⟨p, by simp, r, by simp, h.symm⟩
  · exact ⟨p', by simp, r, by simp, h.symm⟩

lemma minor_of_config {V : Type} (G : SimpleGraph V)
    (nb : ∀ v w w', w ≠ v → w' ≠ v → w ≠ w' → G.Adj v w ∨ G.Adj v w')
    (p1 p2 p3 p4 q1 q2 q3 q4 : V)
    (hnd : [p1, p2, p3, p4, q1, q2, q3, q4].Nodup)
    (h12 : G.Adj p1 p2) (h34 : G.Adj p3 p4)
    (c12 : G.Adj q1 q2) (c13 : G.Adj q1 q3) (c14 : G.Adj q1 q4)
    (c23 : G.Adj q2 q3) (c24 : G.Adj q2 q4) (c34 : G.Adj q3 q4) :
    HasK6Minor G := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, n17, n18⟩, ⟨n23, n24, n25, n26, n27, n28⟩,
    ⟨n34, n35, n36, n37, n38⟩, ⟨n45, n46, n47, n48⟩, ⟨n56, n57, n58⟩, ⟨n67, n68⟩, n78⟩ := hnd
  refine ⟨branch p1 p2 p3 p4 q1 q2 q3 q4, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [branch]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [branch, eq_comm]
  · intro i
    fin_cases i
    · exact induce_pair_connected_of_adj h12
    · exact induce_pair_connected_of_adj h34
    all_goals
      show (G.induce {_}).Connected
      rw [induce_singleton_eq_top]
      exact connected_top
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact adj_ss ‹_›
      | exact adj_ss' ‹_›
      | exact adj_pp (nb _ _ _ (Ne.symm ‹_›) (Ne.symm ‹_›) ‹_›)
      | exact adj_pp (nb _ _ _ ‹_› ‹_› ‹_›)
      | exact adj_ps (nb _ _ _ ‹_› ‹_› ‹_›)
      | exact adj_ps (nb _ _ _ (Ne.symm ‹_›) (Ne.symm ‹_›) ‹_›)
      | exact adj_sp (nb _ _ _ ‹_› ‹_› ‹_›)
      | exact adj_sp (nb _ _ _ (Ne.symm ‹_›) (Ne.symm ‹_›) ‹_›)

end OMA.Jorgensen8

theorem OMA.solution : OMA.R_opg_jorgensens_conjecture_R1.H1 := by
  classical
  intro V _ G h8 h6 hno
  exfalso
  apply hno
  have deg : ∀ v, 6 ≤ G.degree v :=
    OMA.R_opg_jorgensens_conjecture_R1.isKConnected_le_degree G h6
  -- every vertex has at most one non-neighbour
  have uniq : ∀ v w w', w ≠ v → w' ≠ v → ¬ G.Adj v w → ¬ G.Adj v w' → w = w' := by
    intro v w w' hw hw' hvw hvw'
    by_contra hne
    have hsub : G.neighborFinset v ⊆ ({v, w, w'} : Finset V)ᶜ := by
      intro x hx
      rw [G.mem_neighborFinset] at hx
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨(G.ne_of_adj hx).symm, ?_, ?_⟩
      · rintro rfl; exact hvw hx
      · rintro rfl; exact hvw' hx
    have h3 : ({v, w, w'} : Finset V).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨v, w, w', Ne.symm hw, Ne.symm hw', hne, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_eq_nat_card, Nat.card_eq_fintype_card, h8, h3,
      G.card_neighborFinset_eq_degree] at this
    have := deg v
    omega
  have nb : ∀ v w w', w ≠ v → w' ≠ v → w ≠ w' → G.Adj v w ∨ G.Adj v w' := by
    intro v w w' hw hw' hww
    by_contra h
    push Not at h
    exact hww (uniq v w w' hw hw' h.1 h.2)
  have avoid : ∀ s : Finset V, s.card < 8 → ∃ x, x ∉ s := by
    intro s hs
    by_contra h
    push Not at h
    have : (Finset.univ : Finset V) ⊆ s := fun x _ => h x
    have := Finset.card_le_card this
    rw [Finset.card_univ, h8] at this
    omega
  -- the partner function: the unique non-neighbour, if any
  let m : V → V := fun v => if h : ∃ w, w ≠ v ∧ ¬ G.Adj v w then h.choose else v
  have hm : ∀ v w, w ≠ v → w ≠ m v → G.Adj v w := by
    intro v w hwv hwm
    by_contra hadj
    have hex : ∃ w, w ≠ v ∧ ¬ G.Adj v w := ⟨w, hwv, hadj⟩
    have hmv : m v = hex.choose := dif_pos hex
    exact hwm (hmv ▸ uniq v w _ hwv hex.choose_spec.1 hadj hex.choose_spec.2)
  obtain ⟨a, -⟩ := avoid ∅ (by simp)
  obtain ⟨b, hb⟩ := avoid {a, m a} (lt_of_le_of_lt (Finset.card_le_two) (by norm_num))
  obtain ⟨c, hc⟩ := avoid {a, m a, b, m b} (lt_of_le_of_lt (Finset.card_le_four) (by norm_num))
  obtain ⟨d, hd⟩ := avoid {a, m a, b, m b, c, m c}
    (lt_of_le_of_lt (Finset.card_le_six) (by norm_num))
  obtain ⟨r1, h1⟩ := avoid {a, b, c, d} (lt_of_le_of_lt (Finset.card_le_four) (by norm_num))
  obtain ⟨r2, h2⟩ := avoid {a, b, c, d, r1} (lt_of_le_of_lt (Finset.card_le_five) (by norm_num))
  obtain ⟨r3, h3⟩ := avoid {a, b, c, d, r1, r2}
    (lt_of_le_of_lt (Finset.card_le_six) (by norm_num))
  obtain ⟨r4, h4⟩ := avoid {a, b, c, d, r1, r2, r3}
    (lt_of_le_of_lt (Finset.card_insert_le _ _) (by
      have := Finset.card_le_six (a := b) (b := c) (c := d) (d := r1) (e := r2) (f := r3)
      omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb hc hd h1 h2 h3 h4
  obtain ⟨hba, hbm⟩ := hb
  obtain ⟨hca, hcma, hcb, hcmb⟩ := hc
  obtain ⟨hda, hdma, hdb, hdmb, hdc, hdmc⟩ := hd
  obtain ⟨h1a, h1b, h1c, h1d⟩ := h1
  obtain ⟨h2a, h2b, h2c, h2d, h21⟩ := h2
  obtain ⟨h3a, h3b, h3c, h3d, h31, h32⟩ := h3
  obtain ⟨h4a, h4b, h4c, h4d, h41, h42, h43⟩ := h4
  have cab := hm a b hba hbm
  have cac := hm a c hca hcma
  have cbc := hm b c hcb hcmb
  have cad := hm a d hda hdma
  have cbd := hm b d hdb hdmb
  have ccd := hm c d hdc hdmc
  -- in a 4-set, a non-edge forces the four edges across it
  have key : ∀ x y z w, y ≠ x → z ≠ x → w ≠ x → z ≠ y → w ≠ y → w ≠ z →
      ¬ G.Adj x y → G.Adj x z ∧ G.Adj x w ∧ G.Adj y z ∧ G.Adj y w := by
    intro x y z w hyx hzx hwx hzy hwy hwz hxy
    have hyx' : ¬ G.Adj y x := fun h => hxy h.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h; exact hzy (uniq x z y hzx hyx h hxy)
    · by_contra h; exact hwy (uniq x w y hwx hyx h hxy)
    · by_contra h; exact hzx (uniq y z x hzy (Ne.symm hyx) h hyx')
    · by_contra h; exact hwx (uniq y w x hwy (Ne.symm hyx) h hyx')
  have nd : ∀ p1 p2 p3 p4 : V, [p1, p2, p3, p4, a, b, c, d].Nodup →
      G.Adj p1 p2 → G.Adj p3 p4 → OMA.S_opg_jorgensens_conjecture.HasK6Minor G := fun p1 p2 p3 p4 hnd h12 h34 =>
    OMA.Jorgensen8.minor_of_config G nb p1 p2 p3 p4 a b c d hnd h12 h34 cab cac cad cbc cbd ccd
  have nd3 : [r1, r4, r2, r3, a, b, c, d].Nodup := by
    simp [*, Ne.symm]
  by_cases A12 : G.Adj r1 r2
  · by_cases A34 : G.Adj r3 r4
    · exact nd r1 r2 r3 r4 (by simp [*, Ne.symm]) A12 A34
    · obtain ⟨A31, A32, A41, A42⟩ := key r3 r4 r1 r2 h43 (Ne.symm h31) (Ne.symm h32)
        (Ne.symm h41) (Ne.symm h42) h21 A34
      exact nd r1 r4 r2 r3 nd3 A41.symm A32.symm
  · obtain ⟨A13, A14, A23, A24⟩ := key r1 r2 r3 r4 h21 h31 h41 h32 h42 h43 A12
    exact nd r1 r4 r2 r3 nd3 A14 A23
