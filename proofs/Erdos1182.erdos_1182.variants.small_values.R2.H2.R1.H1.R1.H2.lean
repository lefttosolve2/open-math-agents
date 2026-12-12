import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1

/-
Elementary structural proof of Erdos1182 H2 (mask 33688088 on Fin 7).
Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H1.R1.H2:
every triangle-free graph C on Fin 13 satisfies G <= C^c for G isomorphic to K_2 + P_5.
Proved via a five-lemma structural argument (zero search, zero native_decide, standard axioms).
-/

-- Credit: @whomewhat

namespace Erdos1182H2Proof

open SimpleGraph Finset

abbrev TargetG : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
  loopless := ⟨by simp⟩

abbrev IsIndep (C : SimpleGraph (Fin 13)) (S : Finset (Fin 13)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ¬ C.Adj a b

abbrev degIn (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj]
    (S : Finset (Fin 13)) (v : Fin 13) : ℕ :=
  (S.filter (C.Adj v)).card

abbrev degSum (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj]
    (S : Finset (Fin 13)) : ℕ :=
  ∑ v ∈ S, degIn C S v

lemma not_adj_of_common_nbr {C : SimpleGraph (Fin 13)} (hC : C.CliqueFree 3)
    {u v w : Fin 13} (huw : C.Adj u w) (hvw : C.Adj v w) : ¬ C.Adj u v := by
  intro huv
  have hcl : C.IsNClique 3 ({u, v, w} : Finset (Fin 13)) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact huv
      · exact huw
      · exact huv.symm
      · exact (hxy rfl).elim
      · exact hvw
      · exact huw.symm
      · exact hvw.symm
      · exact (hxy rfl).elim
    · have huv' : u ≠ v := huv.ne
      have huw' : u ≠ w := huw.ne
      have hvw' : v ≠ w := hvw.ne
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨huv', huw'⟩),
        card_insert_of_notMem (by simp only [mem_singleton]; exact hvw'), card_singleton]
  exact hC {u, v, w} hcl

lemma indep_nbrs {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (hC : C.CliqueFree 3) (S : Finset (Fin 13)) (v : Fin 13) :
    IsIndep C (S.filter (C.Adj v)) := by
  intro a ha b hb
  rw [mem_filter] at ha hb
  exact not_adj_of_common_nbr hC ha.2.symm hb.2.symm

lemma card_filter_adj_le_of_indep {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (hC : C.CliqueFree 3) (hα : ∀ I : Finset (Fin 13), IsIndep C I → I.card ≤ 5)
    (v : Fin 13) : (univ.filter (C.Adj v)).card ≤ 5 :=
  hα _ (indep_nbrs hC univ v)

lemma embed_of_seven {C : SimpleGraph (Fin 13)}
    (v0 v1 v2 v3 v4 v5 v6 : Fin 13)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 13)).Nodup)
    (h56 : ¬ C.Adj v5 v6)
    (h5 : ¬ C.Adj v5 v0 ∧ ¬ C.Adj v5 v1 ∧ ¬ C.Adj v5 v2 ∧ ¬ C.Adj v5 v3 ∧ ¬ C.Adj v5 v4)
    (h6 : ¬ C.Adj v6 v0 ∧ ¬ C.Adj v6 v1 ∧ ¬ C.Adj v6 v2 ∧ ¬ C.Adj v6 v3 ∧ ¬ C.Adj v6 v4)
    (h01 : ¬ C.Adj v0 v1) (h02 : ¬ C.Adj v0 v2)
    (h13 : ¬ C.Adj v1 v3) (h24 : ¬ C.Adj v2 v4) :
    TargetG ⊑ Cᶜ := by
  let f : Fin 7 → Fin 13 := ![v0, v1, v2, v3, v4, v5, v6]
  have hfinj : Function.Injective f := by
    intro i j hij
    have hget : ∀ k : Fin 7, f k = ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 13))[k.val] := by
      intro k; fin_cases k <;> rfl
    rw [hget i, hget j] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro i j hij
  refine ⟨fun heq => hij.1 (hfinj heq), ?_⟩
  have hbit := hij.2
  have hne := hij.1
  fin_cases i <;> fin_cases j <;> simp only [f] at hbit hne ⊢
  all_goals first
    | exact (hne rfl).elim
    | (exfalso; revert hbit; decide)
    | exact h01 | exact fun h => h01 h.symm
    | exact h02 | exact fun h => h02 h.symm
    | exact h13 | exact fun h => h13 h.symm
    | exact h24 | exact fun h => h24 h.symm
    | exact h56 | exact fun h => h56 h.symm
    | exact h5.1 | exact fun h => h5.1 h.symm
    | exact h5.2.1 | exact fun h => h5.2.1 h.symm
    | exact h5.2.2.1 | exact fun h => h5.2.2.1 h.symm
    | exact h5.2.2.2.1 | exact fun h => h5.2.2.2.1 h.symm
    | exact h5.2.2.2.2 | exact fun h => h5.2.2.2.2 h.symm
    | exact h6.1 | exact fun h => h6.1 h.symm
    | exact h6.2.1 | exact fun h => h6.2.1 h.symm
    | exact h6.2.2.1 | exact fun h => h6.2.2.1 h.symm
    | exact h6.2.2.2.1 | exact fun h => h6.2.2.2.1 h.symm
    | exact h6.2.2.2.2 | exact fun h => h6.2.2.2.2 h.symm

lemma embed_of_indep_seven {C : SimpleGraph (Fin 13)}
    {I : Finset (Fin 13)} (hcard : I.card = 7) (hI : IsIndep C I) :
    TargetG ⊑ Cᶜ := by
  have he : Nonempty (Fin 7 ≃ I) := by
    rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hcard]
  obtain ⟨e⟩ := he
  refine ⟨⟨⟨fun i => (e i).val, ?_⟩, ?_⟩⟩
  · intro i j hij
    refine ⟨fun h => hij.1 (e.injective (Subtype.ext h)), ?_⟩
    exact hI (e i).val (e i).property (e j).val (e j).property
  · intro i j h
    exact e.injective (Subtype.ext h)

lemma degSum_even (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj] (S : Finset (Fin 13)) :
    Even (degSum C S) := by
  classical
  let E := (S ×ˢ S).filter (fun p : Fin 13 × Fin 13 => C.Adj p.1 p.2)
  have hE : degSum C S = E.card := by
    simp only [degSum, degIn, E, card_filter, sum_product]
  rw [hE]
  let E1 := E.filter (fun p : Fin 13 × Fin 13 => p.1 < p.2)
  let E2 := E.filter (fun p : Fin 13 × Fin 13 => p.2 < p.1)
  have hpart : E = E1 ∪ E2 := by
    ext ⟨u, v⟩
    simp only [E1, E2, E, mem_union, mem_filter, mem_product]
    constructor
    · intro ⟨huv, hadj⟩
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact Or.inl ⟨⟨huv, hadj⟩, hlt⟩
      · exact (C.irrefl hadj).elim
      · exact Or.inr ⟨⟨huv, hadj⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [E1, E2, mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hcard : E1.card = E2.card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [E1, E2, E, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro ⟨u, v⟩ hp
      refine ⟨(v, u), ?_, rfl⟩
      simp only [E1, E2, E, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
  rw [hpart, card_union_of_disjoint hdisj, ← hcard]
  exact ⟨E1.card, by ring⟩

lemma degSum_eq_twice_star_of_deg3 {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (hC : C.CliqueFree 3) {S : Finset (Fin 13)} (hS : S.card = 5)
    {v : Fin 13} (hv : v ∈ S) (hdv : degIn C S v = 3) :
    ∃ w ∈ S, w ≠ v ∧ ¬ C.Adj v w ∧
      S = insert v (insert w (S.filter (C.Adj v))) ∧
      degSum C S = 2 * (3 + degIn C S w) := by
  let N := S.filter (C.Adj v)
  have hNsub : N ⊆ S := filter_subset _ _
  have hvN : v ∉ N := by simp [N]
  have hNcard : N.card = 3 := hdv
  have hSvN : (S \ insert v N).card = 1 := by
    have hsub : insert v N ⊆ S := insert_subset hv hNsub
    rw [card_sdiff_of_subset hsub, card_insert_of_notMem hvN, hS, hNcard]
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp hSvN
  have hw_mem : w ∈ S \ insert v N := by rw [hw_eq]; exact mem_singleton_self w
  rw [mem_sdiff, mem_insert] at hw_mem
  have hwS : w ∈ S := hw_mem.1
  have hwv : w ≠ v := fun h => hw_mem.2 (Or.inl h)
  have hwN : w ∉ N := fun h => hw_mem.2 (Or.inr h)
  have hvw : ¬ C.Adj v w := fun h => hwN (mem_filter.mpr ⟨hwS, h⟩)
  have hSequiv : S = insert v (insert w N) := by
    ext u
    constructor
    · intro hu
      by_cases hu' : u ∈ insert v N
      · rw [mem_insert] at hu' ⊢
        rcases hu' with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (mem_insert_of_mem h)
      · have hmem : u ∈ S \ insert v N := mem_sdiff.mpr ⟨hu, hu'⟩
        rw [hw_eq, mem_singleton] at hmem
        subst hmem
        exact mem_insert_of_mem (mem_insert_self u N)
    · intro hu
      simp only [mem_insert] at hu
      rcases hu with rfl | rfl | h
      · exact hv
      · exact hwS
      · exact hNsub h
  have hNind : IsIndep C N := indep_nbrs hC S v
  have hdeg_N : ∀ a ∈ N, degIn C S a = 1 + if C.Adj w a then 1 else 0 := by
    intro a ha
    have hva : C.Adj v a := (mem_filter.mp ha).2
    have hfilt : S.filter (C.Adj a) = if C.Adj w a then {v, w} else {v} := by
      ext u
      simp only [mem_filter]
      by_cases hwa : C.Adj w a
      · rw [if_pos hwa]
        simp only [mem_insert, mem_singleton]
        constructor
        · intro ⟨huS, hau⟩
          rw [hSequiv] at huS
          simp only [mem_insert] at huS
          rcases huS with rfl | rfl | huN
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hNind a ha u huN hau).elim
        · rintro (rfl | rfl)
          · exact ⟨hv, hva.symm⟩
          · exact ⟨hwS, hwa.symm⟩
      · rw [if_neg hwa]
        simp only [mem_singleton]
        constructor
        · intro ⟨huS, hau⟩
          rw [hSequiv] at huS
          simp only [mem_insert] at huS
          rcases huS with rfl | rfl | huN
          · exact rfl
          · exact (hwa hau.symm).elim
          · exact (hNind a ha u huN hau).elim
        · rintro rfl
          exact ⟨hv, hva.symm⟩
    change (S.filter (C.Adj a)).card = _
    rw [hfilt]
    split_ifs with hwa
    · rw [card_pair hwv.symm]
    · simp
  have hw_deg : degIn C S w = (N.filter (C.Adj w)).card := by
    change (S.filter (C.Adj w)).card = _
    congr 1
    ext u
    simp only [mem_filter]
    constructor
    · intro ⟨huS, hwu⟩
      rw [hSequiv] at huS
      simp only [mem_insert] at huS
      rcases huS with rfl | rfl | huN
      · exact (hvw hwu.symm).elim
      · exact (C.irrefl hwu).elim
      · exact ⟨huN, hwu⟩
    · intro ⟨huN, hwu⟩
      exact ⟨hNsub huN, hwu⟩
  have hsum : degSum C S = 2 * (3 + degIn C S w) := by
    have hv_not : v ∉ insert w N := by simp [hwv.symm, hvN]
    calc degSum C S
        = ∑ u ∈ insert v (insert w N), degIn C S u := by rw [← hSequiv]
      _ = degIn C S v + (degIn C S w + ∑ a ∈ N, degIn C S a) := by
          rw [sum_insert hv_not, sum_insert hwN]
      _ = 3 + (degIn C S w + (3 + degIn C S w)) := by
          rw [hdv]
          congr 2
          trans (∑ a ∈ N, (1 + if C.Adj w a then 1 else 0))
          · exact sum_congr rfl hdeg_N
          · rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hNcard, ← card_filter, ← hw_deg]
      _ = 2 * (3 + degIn C S w) := by omega
  exact ⟨w, hwS, hwv, hvw, hSequiv, hsum⟩

lemma embed_of_five_deg2 {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (hC : C.CliqueFree 3)
    {x y : Fin 13} (hxy_ne : x ≠ y) (hxy : ¬ C.Adj x y)
    {S : Finset (Fin 13)} (hS : S.card = 5)
    (hxS : x ∉ S) (hyS : y ∉ S)
    (hx : ∀ s ∈ S, ¬ C.Adj x s) (hy : ∀ s ∈ S, ¬ C.Adj y s)
    (hdeg2 : ∀ v ∈ S, degIn C S v ≤ 2) :
    TargetG ⊑ Cᶜ := by
  have finish : ∀ v0 v1 v2 v3 v4 : Fin 13,
      v0 ∈ S → v1 ∈ S → v2 ∈ S → v3 ∈ S → v4 ∈ S →
      ([v0, v1, v2, v3, v4] : List (Fin 13)).Nodup →
      ¬ C.Adj v0 v1 → ¬ C.Adj v0 v2 → ¬ C.Adj v1 v3 → ¬ C.Adj v2 v4 →
      TargetG ⊑ Cᶜ := by
    intro v0 v1 v2 v3 v4 hv0 hv1 hv2 hv3 hv4 hnd5 h01 h02 h13 h24
    have hnd7 : ([v0, v1, v2, v3, v4, x, y] : List (Fin 13)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5 ⊢
      refine ⟨⟨hnd5.1.1, hnd5.1.2.1, hnd5.1.2.2.1, hnd5.1.2.2.2, fun h => hxS (h ▸ hv0), fun h => hyS (h ▸ hv0)⟩,
        ⟨hnd5.2.1.1, hnd5.2.1.2.1, hnd5.2.1.2.2, fun h => hxS (h ▸ hv1), fun h => hyS (h ▸ hv1)⟩,
        ⟨hnd5.2.2.1.1, hnd5.2.2.1.2, fun h => hxS (h ▸ hv2), fun h => hyS (h ▸ hv2)⟩,
        ⟨hnd5.2.2.2.1, fun h => hxS (h ▸ hv3), fun h => hyS (h ▸ hv3)⟩,
        ⟨fun h => hxS (h ▸ hv4), fun h => hyS (h ▸ hv4)⟩,
        hxy_ne, not_false, List.nodup_nil⟩
    exact embed_of_seven v0 v1 v2 v3 v4 x y hnd7 hxy
      ⟨hx v0 hv0, hx v1 hv1, hx v2 hv2, hx v3 hv3, hx v4 hv4⟩
      ⟨hy v0 hv0, hy v1 hv1, hy v2 hv2, hy v3 hv3, hy v4 hv4⟩
      h01 h02 h13 h24
  -- Case 1: there exists a vertex v0 in S of degree 0 in S
  by_cases h0 : ∃ v0 ∈ S, degIn C S v0 = 0
  · obtain ⟨v0, hv0, hd0⟩ := h0
    have hv0_na : ∀ u ∈ S, ¬ C.Adj v0 u := by
      intro u hu hadj
      have hpos : 0 < degIn C S v0 := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hadj⟩⟩
      omega
    let S4 := S.erase v0
    have hS4card : S4.card = 4 := by rw [card_erase_of_mem hv0, hS]
    have h4 : ∃ a b c d : Fin 13, a ∈ S4 ∧ b ∈ S4 ∧ c ∈ S4 ∧ d ∈ S4 ∧
        ([a, b, c, d] : List (Fin 13)).Nodup ∧ ¬ C.Adj a c ∧ ¬ C.Adj b d := by
      by_cases h4_0 : ∃ a ∈ S4, (S4.filter (C.Adj a)).card = 0
      · obtain ⟨a, ha, hda⟩ := h4_0
        have ha_na : ∀ u ∈ S4, ¬ C.Adj a u := by
          intro u hu hadj
          have : 0 < (S4.filter (C.Adj a)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hadj⟩⟩
          omega
        let S3 := S4.erase a
        have hS3card : S3.card = 3 := by rw [card_erase_of_mem ha, hS4card]
        obtain ⟨x1, x2, x3, h12, h13, h23, hS3eq⟩ := card_eq_three.mp hS3card
        have hx1' : x1 ∈ S3 := by rw [hS3eq]; simp
        have hx2' : x2 ∈ S3 := by rw [hS3eq]; simp
        have hx3' : x3 ∈ S3 := by rw [hS3eq]; simp
        have hmem4 : ∀ z ∈ S3, z ∈ S4 := fun z hz => mem_of_mem_erase hz
        have hnea : ∀ z ∈ S3, a ≠ z := fun z hz h => by subst h; exact notMem_erase a S4 hz
        by_cases h_12 : C.Adj x1 x2
        · by_cases h_13 : C.Adj x1 x3
          · have h_23 : ¬ C.Adj x2 x3 := not_adj_of_common_nbr hC h_12.symm h_13.symm
            exact ⟨a, x2, x1, x3, ha, hmem4 x2 hx2', hmem4 x1 hx1', hmem4 x3 hx3',
              by simp [hnea x1 hx1', hnea x2 hx2', hnea x3 hx3', h12.symm, h13, h23],
              ha_na x1 (hmem4 x1 hx1'), h_23⟩
          · exact ⟨a, x1, x2, x3, ha, hmem4 x1 hx1', hmem4 x2 hx2', hmem4 x3 hx3',
              by simp [hnea x1 hx1', hnea x2 hx2', hnea x3 hx3', h12, h13, h23],
              ha_na x2 (hmem4 x2 hx2'), h_13⟩
        · exact ⟨a, x1, x3, x2, ha, hmem4 x1 hx1', hmem4 x3 hx3', hmem4 x2 hx2',
            by simp [hnea x1 hx1', hnea x2 hx2', hnea x3 hx3', h12, h13, h23.symm],
            ha_na x3 (hmem4 x3 hx3'), h_12⟩
      · push Not at h4_0
        have hne : S4.Nonempty := card_pos.mp (by omega)
        obtain ⟨u, hu⟩ := hne
        have hu_pos : 0 < (S4.filter (C.Adj u)).card := Nat.pos_of_ne_zero (h4_0 u hu)
        obtain ⟨w, hw⟩ := card_pos.mp hu_pos
        rw [mem_filter] at hw
        have huw : C.Adj u w := hw.2
        have hw4 : w ∈ S4 := hw.1
        have huw_ne : u ≠ w := huw.ne
        have h2card : ((S4.erase u).erase w).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨huw_ne.symm, hw4⟩), card_erase_of_mem hu, hS4card]
        obtain ⟨p, q, hpq, h2eq⟩ := card_eq_two.mp h2card
        have hp_in : p ∈ (S4.erase u).erase w := by rw [h2eq]; simp
        have hq_in : q ∈ (S4.erase u).erase w := by rw [h2eq]; simp
        have hp4 : p ∈ S4 := mem_of_mem_erase (mem_of_mem_erase hp_in)
        have hq4 : q ∈ S4 := mem_of_mem_erase (mem_of_mem_erase hq_in)
        have hpw : p ≠ w := (mem_erase.mp hp_in).1
        have hpu : p ≠ u := (mem_erase.mp (mem_of_mem_erase hp_in)).1
        have hqw : q ≠ w := (mem_erase.mp hq_in).1
        have hqu : q ≠ u := (mem_erase.mp (mem_of_mem_erase hq_in)).1
        have hdu : (S4.filter (C.Adj u)).card ≤ 2 :=
          (card_le_card (filter_subset_filter _ (erase_subset v0 S))).trans (hdeg2 u (mem_of_mem_erase hu))
        have hdw : (S4.filter (C.Adj w)).card ≤ 2 :=
          (card_le_card (filter_subset_filter _ (erase_subset v0 S))).trans (hdeg2 w (mem_of_mem_erase hw4))
        have hu_not_both : ¬ C.Adj u p ∨ ¬ C.Adj u q := by
          by_contra hboth
          push Not at hboth
          have hsub : ({w, p, q} : Finset (Fin 13)) ⊆ S4.filter (C.Adj u) := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact mem_filter.mpr ⟨hw4, huw⟩
            · exact mem_filter.mpr ⟨hp4, hboth.1⟩
            · exact mem_filter.mpr ⟨hq4, hboth.2⟩
          have hc3 : ({w, p, q} : Finset (Fin 13)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hpw.symm, hqw.symm]),
              card_insert_of_notMem (by simp [hpq]), card_singleton]
          have := (card_le_card hsub).trans hdu
          omega
        have hw_not_both : ¬ C.Adj w p ∨ ¬ C.Adj w q := by
          by_contra hboth
          push Not at hboth
          have hsub : ({u, p, q} : Finset (Fin 13)) ⊆ S4.filter (C.Adj w) := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact mem_filter.mpr ⟨hu, huw.symm⟩
            · exact mem_filter.mpr ⟨hp4, hboth.1⟩
            · exact mem_filter.mpr ⟨hq4, hboth.2⟩
          have hc3 : ({u, p, q} : Finset (Fin 13)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hpu.symm, hqu.symm]),
              card_insert_of_notMem (by simp [hpq]), card_singleton]
          have := (card_le_card hsub).trans hdw
          omega
        by_cases hup : C.Adj u p
        · have huq : ¬ C.Adj u q := hu_not_both.resolve_left (not_not.mpr hup)
          have hwp : ¬ C.Adj w p := not_adj_of_common_nbr hC huw.symm hup.symm
          exact ⟨u, w, q, p, hu, hw4, hq4, hp4,
            by simp [huw_ne, hqu.symm, hpu.symm, hqw.symm, hpw.symm, hpq.symm], huq, hwp⟩
        · by_cases hwq : C.Adj w q
          · have hwp : ¬ C.Adj w p := hw_not_both.resolve_right (not_not.mpr hwq)
            have huq : ¬ C.Adj u q := not_adj_of_common_nbr hC huw hwq.symm
            exact ⟨u, w, q, p, hu, hw4, hq4, hp4,
              by simp [huw_ne, hqu.symm, hpu.symm, hqw.symm, hpw.symm, hpq.symm], huq, hwp⟩
          · exact ⟨u, w, p, q, hu, hw4, hp4, hq4,
              by simp [huw_ne, hpu.symm, hqu.symm, hpw.symm, hqw.symm, hpq], hup, hwq⟩
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hnd4, hac, hbd⟩ := h4
    have hmemS : ∀ z ∈ S4, z ∈ S := fun z hz => mem_of_mem_erase hz
    have hnev0 : ∀ z ∈ S4, v0 ≠ z := fun z hz h => by subst h; exact notMem_erase v0 S hz
    refine finish v0 a b c d hv0 (hmemS a ha) (hmemS b hb) (hmemS c hc) (hmemS d hd) ?_
      (hv0_na a (hmemS a ha)) (hv0_na b (hmemS b hb)) hac hbd
    exact List.nodup_cons.mpr ⟨by simp [hnev0 a ha, hnev0 b hb, hnev0 c hc, hnev0 d hd], hnd4⟩
  -- Case 2: every vertex in S has degree 1 or 2 in S
  push Not at h0
  by_cases h1 : ∃ v0 ∈ S, degIn C S v0 = 1
  · obtain ⟨v0, hv0, hd1⟩ := h1
    obtain ⟨v3, hv3_eq⟩ := card_eq_one.mp hd1
    have hv3_in : v3 ∈ S.filter (C.Adj v0) := by rw [hv3_eq]; exact mem_singleton_self v3
    rw [mem_filter] at hv3_in
    have hv3 : v3 ∈ S := hv3_in.1
    have hv03 : C.Adj v0 v3 := hv3_in.2
    have hv03_ne : v0 ≠ v3 := hv03.ne
    have hv0_only : ∀ u ∈ S, C.Adj v0 u → u = v3 := by
      intro u hu hadj
      have : u ∈ S.filter (C.Adj v0) := mem_filter.mpr ⟨hu, hadj⟩
      rw [hv3_eq, mem_singleton] at this
      exact this
    let S3 := (S.erase v0).erase v3
    have hS3card : S3.card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hv03_ne.symm, hv3⟩), card_erase_of_mem hv0, hS]
    by_cases hv3_nbr : ∃ v4 ∈ S3, C.Adj v3 v4
    · obtain ⟨v4, hv4_in, hv34⟩ := hv3_nbr
      have hv4 : v4 ∈ S := mem_of_mem_erase (mem_of_mem_erase hv4_in)
      have hv4_ne3 : v4 ≠ v3 := (mem_erase.mp hv4_in).1
      have hv4_ne0 : v4 ≠ v0 := (mem_erase.mp (mem_of_mem_erase hv4_in)).1
      have h2card : (S3.erase v4).card = 2 := by rw [card_erase_of_mem hv4_in, hS3card]
      obtain ⟨u1, u2, hu12, h2eq⟩ := card_eq_two.mp h2card
      have hu1_in : u1 ∈ S3.erase v4 := by rw [h2eq]; simp
      have hu2_in : u2 ∈ S3.erase v4 := by rw [h2eq]; simp
      have hu1_3 : u1 ∈ S3 := mem_of_mem_erase hu1_in
      have hu2_3 : u2 ∈ S3 := mem_of_mem_erase hu2_in
      have hu1 : u1 ∈ S := mem_of_mem_erase (mem_of_mem_erase hu1_3)
      have hu2 : u2 ∈ S := mem_of_mem_erase (mem_of_mem_erase hu2_3)
      have hu1_ne4 : u1 ≠ v4 := (mem_erase.mp hu1_in).1
      have hu2_ne4 : u2 ≠ v4 := (mem_erase.mp hu2_in).1
      have hu1_ne3 : u1 ≠ v3 := (mem_erase.mp hu1_3).1
      have hu2_ne3 : u2 ≠ v3 := (mem_erase.mp hu2_3).1
      have hu1_ne0 : u1 ≠ v0 := (mem_erase.mp (mem_of_mem_erase hu1_3)).1
      have hu2_ne0 : u2 ≠ v0 := (mem_erase.mp (mem_of_mem_erase hu2_3)).1
      have hv3_na : ∀ u ∈ S, u ≠ v0 → u ≠ v4 → ¬ C.Adj v3 u := by
        intro u hu hu0 hu4 hadj
        have hsub : ({v0, v4, u} : Finset (Fin 13)) ⊆ S.filter (C.Adj v3) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hv0, hv03.symm⟩
          · exact mem_filter.mpr ⟨hv4, hv34⟩
          · exact mem_filter.mpr ⟨hu, hadj⟩
        have hc3 : ({v0, v4, u} : Finset (Fin 13)).card = 3 := by
          rw [card_insert_of_notMem (by simp [hv4_ne0.symm, hu0.symm]),
            card_insert_of_notMem (by simp [hu4.symm]), card_singleton]
        have := (card_le_card hsub).trans (hdeg2 v3 hv3)
        omega
      have hv4_not_both : ¬ C.Adj v4 u1 ∨ ¬ C.Adj v4 u2 := by
        by_contra hboth
        push Not at hboth
        have hsub : ({v3, u1, u2} : Finset (Fin 13)) ⊆ S.filter (C.Adj v4) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hv3, hv34.symm⟩
          · exact mem_filter.mpr ⟨hu1, hboth.1⟩
          · exact mem_filter.mpr ⟨hu2, hboth.2⟩
        have hc3 : ({v3, u1, u2} : Finset (Fin 13)).card = 3 := by
          rw [card_insert_of_notMem (by simp [hu1_ne3.symm, hu2_ne3.symm]),
            card_insert_of_notMem (by simp [hu12]), card_singleton]
        have := (card_le_card hsub).trans (hdeg2 v4 hv4)
        omega
      rcases hv4_not_both with hna1 | hna2
      · refine finish v0 u2 u1 v3 v4 hv0 hu2 hu1 hv3 hv4 ?_
          (fun h => hu2_ne3 (hv0_only u2 hu2 h))
          (fun h => hu1_ne3 (hv0_only u1 hu1 h))
          (fun h => hv3_na u2 hu2 hu2_ne0 hu2_ne4 h.symm)
          (fun h => hna1 h.symm)
        simp [hu2_ne0.symm, hu1_ne0.symm, hv03_ne, hv4_ne0.symm, hu12.symm, hu2_ne3, hu2_ne4,
          hu1_ne3, hu1_ne4, hv4_ne3.symm]
      · refine finish v0 u1 u2 v3 v4 hv0 hu1 hu2 hv3 hv4 ?_
          (fun h => hu1_ne3 (hv0_only u1 hu1 h))
          (fun h => hu2_ne3 (hv0_only u2 hu2 h))
          (fun h => hv3_na u1 hu1 hu1_ne0 hu1_ne4 h.symm)
          (fun h => hna2 h.symm)
        simp [hu1_ne0.symm, hu2_ne0.symm, hv03_ne, hv4_ne0.symm, hu12, hu1_ne3, hu1_ne4,
          hu2_ne3, hu2_ne4, hv4_ne3.symm]
    · push Not at hv3_nbr
      obtain ⟨a, b, c, hab, hac, hbc, hS3eq⟩ := card_eq_three.mp hS3card
      have ha3 : a ∈ S3 := by rw [hS3eq]; simp
      have hb3 : b ∈ S3 := by rw [hS3eq]; simp
      have hc3 : c ∈ S3 := by rw [hS3eq]; simp
      have hmemS : ∀ z ∈ S3, z ∈ S := fun z hz => mem_of_mem_erase (mem_of_mem_erase hz)
      have hne3 : ∀ z ∈ S3, z ≠ v3 := fun z hz => (mem_erase.mp hz).1
      have hne0 : ∀ z ∈ S3, z ≠ v0 := fun z hz => (mem_erase.mp (mem_of_mem_erase hz)).1
      have hna0 : ∀ z ∈ S3, ¬ C.Adj v0 z := fun z hz h => (hne3 z hz) (hv0_only z (hmemS z hz) h)
      have hna3 : ∀ z ∈ S3, ¬ C.Adj v3 z := hv3_nbr
      have hna_pair : ∃ p q r : Fin 13, p ∈ S3 ∧ q ∈ S3 ∧ r ∈ S3 ∧
          p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ¬ C.Adj p q := by
        by_cases h_ab : C.Adj a b
        · by_cases h_ac : C.Adj a c
          · exact ⟨b, c, a, hb3, hc3, ha3, hbc, hab.symm, hac.symm,
              not_adj_of_common_nbr hC h_ab.symm h_ac.symm⟩
          · exact ⟨a, c, b, ha3, hc3, hb3, hac, hab, hbc.symm, h_ac⟩
        · exact ⟨a, b, c, ha3, hb3, hc3, hab, hac, hbc, h_ab⟩
      obtain ⟨p, q, r, hp3, hq3, hr3, hpq, hpr, hqr, hna_pq⟩ := hna_pair
      refine finish p v0 q r v3 (hmemS p hp3) hv0 (hmemS q hq3) (hmemS r hr3) hv3 ?_
        (fun h => hna0 p hp3 h.symm) hna_pq (hna0 r hr3) (fun h => hna3 q hq3 h.symm)
      simp [hne0 p hp3, hpq, hpr, hne3 p hp3, (hne0 q hq3).symm, (hne0 r hr3).symm, hv03_ne,
        hqr, hne3 q hq3, hne3 r hr3]
  -- Case 3: every vertex in S has degree exactly 2 in S (so S is a 5-cycle)
  push Not at h1
  have hdeg_eq2 : ∀ v ∈ S, degIn C S v = 2 := by
    intro v hv
    have hle := hdeg2 v hv
    have hne0 := h0 v hv
    have hne1 := h1 v hv
    omega
  obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨v3, v4, hv34, hN0eq⟩ := card_eq_two.mp (hdeg_eq2 v0 hv0)
  have hv3_in : v3 ∈ S.filter (C.Adj v0) := by rw [hN0eq]; simp
  have hv4_in : v4 ∈ S.filter (C.Adj v0) := by rw [hN0eq]; simp
  have hv3 : v3 ∈ S := (mem_filter.mp hv3_in).1
  have hv4 : v4 ∈ S := (mem_filter.mp hv4_in).1
  have hv03 : C.Adj v0 v3 := (mem_filter.mp hv3_in).2
  have hv04 : C.Adj v0 v4 := (mem_filter.mp hv4_in).2
  have hS2card : (S \ {v0, v3, v4}).card = 2 := by
    have hsub : ({v0, v3, v4} : Finset (Fin 13)) ⊆ S := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc3 : ({v0, v3, v4} : Finset (Fin 13)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hv03.ne, hv04.ne]),
        card_insert_of_notMem (by simp [hv34]), card_singleton]
    rw [card_sdiff_of_subset hsub, hS, hc3]
  obtain ⟨u1, u2, hu12, h2eq⟩ := card_eq_two.mp hS2card
  have hu1_in : u1 ∈ S \ {v0, v3, v4} := by rw [h2eq]; simp
  have hu2_in : u2 ∈ S \ {v0, v3, v4} := by rw [h2eq]; simp
  rw [mem_sdiff] at hu1_in hu2_in
  have hu1 : u1 ∈ S := hu1_in.1
  have hu2 : u2 ∈ S := hu2_in.1
  have hu1_ne : u1 ≠ v0 ∧ u1 ≠ v3 ∧ u1 ≠ v4 := by simpa using hu1_in.2
  have hu2_ne : u2 ≠ v0 ∧ u2 ≠ v3 ∧ u2 ≠ v4 := by simpa using hu2_in.2
  have hna01 : ¬ C.Adj v0 u1 := by
    intro h
    have : u1 ∈ S.filter (C.Adj v0) := mem_filter.mpr ⟨hu1, h⟩
    rw [hN0eq] at this; simp [hu1_ne.2.1, hu1_ne.2.2] at this
  have hna02 : ¬ C.Adj v0 u2 := by
    intro h
    have : u2 ∈ S.filter (C.Adj v0) := mem_filter.mpr ⟨hu2, h⟩
    rw [hN0eq] at this; simp [hu2_ne.2.1, hu2_ne.2.2] at this
  have hv34_na : ¬ C.Adj v3 v4 := not_adj_of_common_nbr hC hv03.symm hv04.symm
  have hS_parts : S = {v0, v3, v4, u1, u2} := by
    ext z
    constructor
    · intro hz
      by_cases h : z ∈ ({v0, v3, v4} : Finset (Fin 13))
      · simp only [mem_insert, mem_singleton] at h ⊢
        rcases h with rfl | rfl | rfl <;> simp
      · have : z ∈ S \ {v0, v3, v4} := mem_sdiff.mpr ⟨hz, h⟩
        rw [h2eq] at this
        simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
    · intro hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hv3_xor : (C.Adj v3 u1 ∧ ¬ C.Adj v3 u2) ∨ (C.Adj v3 u2 ∧ ¬ C.Adj v3 u1) := by
    have hfilt : S.filter (C.Adj v3) ⊆ {v0, u1, u2} := by
      intro z hz
      rw [mem_filter] at hz; rw [hS_parts] at hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz.1 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (C.irrefl hz.2).elim
      · exact (hv34_na hz.2).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    by_cases h31 : C.Adj v3 u1
    · by_cases h32 : C.Adj v3 u2
      · exfalso
        have hsub : ({v0, u1, u2} : Finset (Fin 13)) ⊆ S.filter (C.Adj v3) := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hv0, hv03.symm⟩
          · exact mem_filter.mpr ⟨hu1, h31⟩
          · exact mem_filter.mpr ⟨hu2, h32⟩
        have hc3 : ({v0, u1, u2} : Finset (Fin 13)).card = 3 := by
          rw [card_insert_of_notMem (by simp [hu1_ne.1.symm, hu2_ne.1.symm]),
            card_insert_of_notMem (by simp [hu12]), card_singleton]
        have := (card_le_card hsub).trans (hdeg2 v3 hv3)
        omega
      · exact Or.inl ⟨h31, h32⟩
    · by_cases h32 : C.Adj v3 u2
      · exact Or.inr ⟨h32, h31⟩
      · exfalso
        have hsub : S.filter (C.Adj v3) ⊆ {v0} := by
          intro z hz
          have := hfilt hz
          simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · rfl
          · exact (h31 (mem_filter.mp hz).2).elim
          · exact (h32 (mem_filter.mp hz).2).elim
        have : degIn C S v3 ≤ 1 := (card_le_card hsub).trans (by simp)
        have := hdeg_eq2 v3 hv3
        omega
  have hv4_xor : (C.Adj v4 u1 ∧ ¬ C.Adj v4 u2) ∨ (C.Adj v4 u2 ∧ ¬ C.Adj v4 u1) := by
    have hfilt : S.filter (C.Adj v4) ⊆ {v0, u1, u2} := by
      intro z hz
      rw [mem_filter] at hz; rw [hS_parts] at hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz.1 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hv34_na hz.2.symm).elim
      · exact (C.irrefl hz.2).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    by_cases h41 : C.Adj v4 u1
    · by_cases h42 : C.Adj v4 u2
      · exfalso
        have hsub : ({v0, u1, u2} : Finset (Fin 13)) ⊆ S.filter (C.Adj v4) := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hv0, hv04.symm⟩
          · exact mem_filter.mpr ⟨hu1, h41⟩
          · exact mem_filter.mpr ⟨hu2, h42⟩
        have hc3 : ({v0, u1, u2} : Finset (Fin 13)).card = 3 := by
          rw [card_insert_of_notMem (by simp [hu1_ne.1.symm, hu2_ne.1.symm]),
            card_insert_of_notMem (by simp [hu12]), card_singleton]
        have := (card_le_card hsub).trans (hdeg2 v4 hv4)
        omega
      · exact Or.inl ⟨h41, h42⟩
    · by_cases h42 : C.Adj v4 u2
      · exact Or.inr ⟨h42, h41⟩
      · exfalso
        have hsub : S.filter (C.Adj v4) ⊆ {v0} := by
          intro z hz
          have := hfilt hz
          simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · rfl
          · exact (h41 (mem_filter.mp hz).2).elim
          · exact (h42 (mem_filter.mp hz).2).elim
        have : degIn C S v4 ≤ 1 := (card_le_card hsub).trans (by simp)
        have := hdeg_eq2 v4 hv4
        omega
  rcases hv3_xor with ⟨h31, h32⟩ | ⟨h32, h31⟩
  · rcases hv4_xor with ⟨h41, h42⟩ | ⟨h42, h41⟩
    · exfalso
      have hsub : S.filter (C.Adj u2) ⊆ {u1} := by
        intro z hz
        rw [mem_filter] at hz; rw [hS_parts] at hz
        simp only [mem_insert, mem_singleton] at hz ⊢
        rcases hz.1 with rfl | rfl | rfl | rfl | rfl
        · exact (hna02 hz.2.symm).elim
        · exact (h32 hz.2.symm).elim
        · exact (h42 hz.2.symm).elim
        · rfl
        · exact (C.irrefl hz.2).elim
      have : degIn C S u2 ≤ 1 := (card_le_card hsub).trans (by simp)
      have := hdeg_eq2 u2 hu2
      omega
    · refine finish v0 u2 u1 v3 v4 hv0 hu2 hu1 hv3 hv4 ?_ hna02 hna01
        (fun h => h32 h.symm) (fun h => h41 h.symm)
      simp [hu2_ne.1.symm, hu1_ne.1.symm, hv03.ne, hv04.ne, hu12.symm, hu2_ne.2.1, hu2_ne.2.2,
        hu1_ne.2.1, hu1_ne.2.2, hv34]
  · rcases hv4_xor with ⟨h41, h42⟩ | ⟨h42, h41⟩
    · refine finish v0 u1 u2 v3 v4 hv0 hu1 hu2 hv3 hv4 ?_ hna01 hna02
        (fun h => h31 h.symm) (fun h => h42 h.symm)
      simp [hu1_ne.1.symm, hu2_ne.1.symm, hv03.ne, hv04.ne, hu12, hu1_ne.2.1, hu1_ne.2.2,
        hu2_ne.2.1, hu2_ne.2.2, hv34]
    · exfalso
      have hsub : S.filter (C.Adj u1) ⊆ {u2} := by
        intro z hz
        rw [mem_filter] at hz; rw [hS_parts] at hz
        simp only [mem_insert, mem_singleton] at hz ⊢
        rcases hz.1 with rfl | rfl | rfl | rfl | rfl
        · exact (hna01 hz.2.symm).elim
        · exact (h31 hz.2.symm).elim
        · exact (h41 hz.2.symm).elim
        · exact (C.irrefl hz.2).elim
        · rfl
      have : degIn C S u1 ≤ 1 := (card_le_card hsub).trans (by simp)
      have := hdeg_eq2 u1 hu1
      omega

lemma embed_of_five_deg3_sum10 {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (hC : C.CliqueFree 3)
    {x y : Fin 13} (hxy_ne : x ≠ y) (hxy : ¬ C.Adj x y)
    {S : Finset (Fin 13)} (hS : S.card = 5)
    (hxS : x ∉ S) (hyS : y ∉ S)
    (hx : ∀ s ∈ S, ¬ C.Adj x s) (hy : ∀ s ∈ S, ¬ C.Adj y s)
    (hdeg3 : ∀ v ∈ S, degIn C S v ≤ 3)
    (hsum10 : degSum C S ≤ 10) :
    TargetG ⊑ Cᶜ := by
  by_cases h3 : ∃ v ∈ S, degIn C S v = 3
  · obtain ⟨v, hv, hdv⟩ := h3
    obtain ⟨w, hwS, hwv, hvw, _, hsum⟩ := degSum_eq_twice_star_of_deg3 hC hS hv hdv
    have hdw2 : degIn C S w ≤ 2 := by omega
    let N := S.filter (C.Adj v)
    have hNcard : N.card = 3 := hdv
    have hNind : IsIndep C N := indep_nbrs hC S v
    have hNw : (N.filter (C.Adj w)).card ≤ 2 := by
      have : N.filter (C.Adj w) ⊆ S.filter (C.Adj w) := filter_subset_filter _ (filter_subset _ _)
      exact (card_le_card this).trans hdw2
    have hdiff_pos : 0 < (N \ N.filter (C.Adj w)).card := by
      rw [card_sdiff_of_subset (filter_subset _ _)]
      omega
    obtain ⟨a, ha_diff⟩ := card_pos.mp hdiff_pos
    rw [mem_sdiff] at ha_diff
    have haN : a ∈ N := ha_diff.1
    have hwa : ¬ C.Adj w a := fun h => ha_diff.2 (mem_filter.mpr ⟨haN, h⟩)
    have h2card : (N.erase a).card = 2 := by rw [card_erase_of_mem haN, hNcard]
    obtain ⟨b, c, hbc, h2eq⟩ := card_eq_two.mp h2card
    have hb_in : b ∈ N.erase a := by rw [h2eq]; simp
    have hc_in : c ∈ N.erase a := by rw [h2eq]; simp
    have hbN : b ∈ N := mem_of_mem_erase hb_in
    have hcN : c ∈ N := mem_of_mem_erase hc_in
    have hba : b ≠ a := (mem_erase.mp hb_in).1
    have hca : c ≠ a := (mem_erase.mp hc_in).1
    have haS : a ∈ S := (mem_filter.mp haN).1
    have hbS : b ∈ S := (mem_filter.mp hbN).1
    have hcS : c ∈ S := (mem_filter.mp hcN).1
    have hva : C.Adj v a := (mem_filter.mp haN).2
    have hvb : C.Adj v b := (mem_filter.mp hbN).2
    have hvc : C.Adj v c := (mem_filter.mp hcN).2
    have hwN : w ∉ N := fun h => hvw (mem_filter.mp h).2
    have hwa_ne : w ≠ a := fun h => hwN (h ▸ haN)
    have hwb_ne : w ≠ b := fun h => hwN (h ▸ hbN)
    have hwc_ne : w ≠ c := fun h => hwN (h ▸ hcN)
    have hax : a ≠ x := fun h => hxS (h ▸ haS)
    have hay : a ≠ y := fun h => hyS (h ▸ haS)
    have hwx : w ≠ x := fun h => hxS (h ▸ hwS)
    have hwy : w ≠ y := fun h => hyS (h ▸ hwS)
    have hbx : b ≠ x := fun h => hxS (h ▸ hbS)
    have hby : b ≠ y := fun h => hyS (h ▸ hbS)
    have hvx : v ≠ x := fun h => hxS (h ▸ hv)
    have hvy : v ≠ y := fun h => hyS (h ▸ hv)
    have hcx : c ≠ x := fun h => hxS (h ▸ hcS)
    have hcy : c ≠ y := fun h => hyS (h ▸ hcS)
    have hnd7 : ([a, w, b, v, c, x, y] : List (Fin 13)).Nodup := by
      simp [hwa_ne.symm, hba.symm, hva.ne.symm, hca.symm, hax, hay,
        hwb_ne, hwv, hwc_ne, hwx, hwy, hvb.ne.symm, hbc, hbx, hby,
        hvc.ne, hvx, hvy, hcx, hcy, hxy_ne]
    exact embed_of_seven a w b v c x y hnd7 hxy
      ⟨hx a haS, hx w hwS, hx b hbS, hx v hv, hx c hcS⟩
      ⟨hy a haS, hy w hwS, hy b hbS, hy v hv, hy c hcS⟩
      (fun h => hwa h.symm)
      (hNind a haN b hbN)
      (fun h => hvw h.symm)
      (hNind b hbN c hcN)
  · push Not at h3
    refine embed_of_five_deg2 hC hxy_ne hxy hS hxS hyS hx hy fun v hv => ?_
    have hle := hdeg3 v hv
    have hne := h3 v hv
    omega

lemma degSum_four_le_eight {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (hC : C.CliqueFree 3) {S4 : Finset (Fin 13)} (hS4 : S4.card = 4) :
    degSum C S4 ≤ 8 := by
  by_cases h3 : ∃ v ∈ S4, degIn C S4 v = 3
  · obtain ⟨v, hv, hdv⟩ := h3
    let N := S4.filter (C.Adj v)
    have hNind : IsIndep C N := indep_nbrs hC S4 v
    have hvN : v ∉ N := by simp [N]
    have hSeq : S4 = insert v N := by
      symm
      refine eq_of_subset_of_card_le (insert_subset hv (filter_subset _ _)) ?_
      rw [card_insert_of_notMem hvN, hS4]
      have hN3 : N.card = 3 := hdv
      omega
    have hdegN : ∀ a ∈ N, degIn C S4 a = 1 := by
      intro a ha
      have hva : C.Adj v a := (mem_filter.mp ha).2
      have hf : S4.filter (C.Adj a) = {v} := by
        ext u
        simp only [mem_filter, mem_singleton]
        constructor
        · intro ⟨hu, hau⟩
          rw [hSeq, mem_insert] at hu
          rcases hu with rfl | huN
          · rfl
          · exact (hNind a ha u huN hau).elim
        · rintro rfl
          exact ⟨hv, hva.symm⟩
      change (S4.filter (C.Adj a)).card = 1
      rw [hf]; simp
    have hsumN : ∑ a ∈ N, degIn C S4 a = 3 := by
      rw [sum_congr rfl hdegN, sum_const, smul_eq_mul, mul_one]
      exact hdv
    calc degSum C S4 = ∑ u ∈ insert v N, degIn C S4 u := by rw [← hSeq]
      _ = degIn C S4 v + ∑ a ∈ N, degIn C S4 a := sum_insert hvN
      _ = 6 := by rw [hdv, hsumN]
      _ ≤ 8 := by omega
  · push Not at h3
    have hle2 : ∀ v ∈ S4, degIn C S4 v ≤ 2 := by
      intro v hv
      have hsub : S4.filter (C.Adj v) ⊆ S4.erase v := by
        intro u hu
        rw [mem_filter] at hu
        exact mem_erase.mpr ⟨hu.2.ne.symm, hu.1⟩
      have hle3 : degIn C S4 v ≤ 3 := by
        have := card_le_card hsub
        rw [card_erase_of_mem hv, hS4] at this
        exact this
      have hne3 := h3 v hv
      omega
    calc degSum C S4 ≤ ∑ _v ∈ S4, 2 := sum_le_sum hle2
      _ = 8 := by rw [sum_const, smul_eq_mul, hS4]

lemma embed_of_alpha_ge_six {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (hC : C.CliqueFree 3)
    {I0 : Finset (Fin 13)} (hI0card : 6 ≤ I0.card) (hI0 : IsIndep C I0) :
    TargetG ⊑ Cᶜ := by
  obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq hI0card
  have hI : IsIndep C I := fun a ha b hb => hI0 a (hIsub ha) b (hIsub hb)
  let R := univ \ I
  have hRcard : R.card = 7 := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hIcard]
  by_cases hw : ∃ w ∈ R, (I.filter (C.Adj w)).card ≤ 3
  · obtain ⟨w, hwR, hdw⟩ := hw
    have hwI : w ∉ I := (mem_sdiff.mp hwR).2
    have hnon_card : 3 ≤ (I \ I.filter (C.Adj w)).card := by
      rw [card_sdiff_of_subset (filter_subset _ _), hIcard]
      omega
    obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq (by omega : 2 ≤ (I \ I.filter (C.Adj w)).card)
    obtain ⟨x, y, hxy_ne, hPeq⟩ := card_eq_two.mp hPcard
    have hxP : x ∈ I \ I.filter (C.Adj w) := hPsub (by rw [hPeq]; simp)
    have hyP : y ∈ I \ I.filter (C.Adj w) := hPsub (by rw [hPeq]; simp)
    rw [mem_sdiff] at hxP hyP
    have hxI : x ∈ I := hxP.1
    have hyI : y ∈ I := hyP.1
    have hwx : ¬ C.Adj w x := fun h => hxP.2 (mem_filter.mpr ⟨hxI, h⟩)
    have hwy : ¬ C.Adj w y := fun h => hyP.2 (mem_filter.mpr ⟨hyI, h⟩)
    let S4 := (I.erase x).erase y
    let S := insert w S4
    have hS4card : S4.card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy_ne.symm, hyI⟩), card_erase_of_mem hxI, hIcard]
    have hw_not_S4 : w ∉ S4 := fun h => hwI (mem_of_mem_erase (mem_of_mem_erase h))
    have hScard : S.card = 5 := by rw [card_insert_of_notMem hw_not_S4, hS4card]
    have hxS : x ∉ S := by
      intro h
      simp only [S, S4, mem_insert, mem_erase] at h
      rcases h with hxw | ⟨_, hxx, _⟩
      · exact hwI (hxw ▸ hxI)
      · exact hxx rfl
    have hyS : y ∉ S := by
      intro h
      simp only [S, S4, mem_insert, mem_erase] at h
      rcases h with hyw | ⟨hyy, _, _⟩
      · exact hwI (hyw ▸ hyI)
      · exact hyy rfl
    have hx_na : ∀ s ∈ S, ¬ C.Adj x s := by
      intro s hs
      simp only [S, mem_insert] at hs
      rcases hs with hsw | hs4
      · rw [hsw]; exact fun h => hwx h.symm
      · exact hI x hxI s (mem_of_mem_erase (mem_of_mem_erase hs4))
    have hy_na : ∀ s ∈ S, ¬ C.Adj y s := by
      intro s hs
      simp only [S, mem_insert] at hs
      rcases hs with hsw | hs4
      · rw [hsw]; exact fun h => hwy h.symm
      · exact hI y hyI s (mem_of_mem_erase (mem_of_mem_erase hs4))
    have hdeg_S : ∀ s ∈ S, degIn C S s ≤ 3 := by
      intro s hs
      simp only [S, mem_insert] at hs
      rcases hs with hsw | hs4
      · rw [hsw]
        have hsub : S.filter (C.Adj w) ⊆ I.filter (C.Adj w) := by
          intro u hu
          rw [mem_filter] at hu ⊢
          simp only [S, mem_insert] at hu
          rcases hu.1 with huw | hu4
          · exact (C.irrefl (huw ▸ hu.2)).elim
          · exact ⟨mem_of_mem_erase (mem_of_mem_erase hu4), hu.2⟩
        exact (card_le_card hsub).trans hdw
      · have hsub : S.filter (C.Adj s) ⊆ {w} := by
          intro u hu
          rw [mem_filter] at hu
          simp only [S, mem_insert] at hu
          rcases hu.1 with huw | hu4
          · rw [huw]; exact mem_singleton_self w
          · exact (hI s (mem_of_mem_erase (mem_of_mem_erase hs4)) u
              (mem_of_mem_erase (mem_of_mem_erase hu4)) hu.2).elim
        exact (card_le_card hsub).trans (by simp)
    have hsum_S : degSum C S ≤ 10 := by
      have hdwS : degIn C S w ≤ 3 := hdeg_S w (mem_insert_self w _)
      have hrest : ∑ s ∈ S4, degIn C S s ≤ 4 := by
        calc ∑ s ∈ S4, degIn C S s
            ≤ ∑ _s ∈ S4, 1 := by
              refine sum_le_sum fun s hs4 => ?_
              have hsub : S.filter (C.Adj s) ⊆ {w} := by
                intro u hu
                rw [mem_filter] at hu
                simp only [S, mem_insert] at hu
                rcases hu.1 with huw | hu4
                · rw [huw]; exact mem_singleton_self w
                · exact (hI s (mem_of_mem_erase (mem_of_mem_erase hs4)) u
                    (mem_of_mem_erase (mem_of_mem_erase hu4)) hu.2).elim
              exact (card_le_card hsub).trans (by simp)
          _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, hS4card]
      calc degSum C S = degIn C S w + ∑ s ∈ S4, degIn C S s := sum_insert hw_not_S4
        _ ≤ 10 := by omega
    exact embed_of_five_deg3_sum10 hC hxy_ne (hI x hxI y hyI) hScard hxS hyS hx_na hy_na hdeg_S hsum_S
  · push Not at hw
    have hRind : IsIndep C R := by
      intro u hu v hv
      have hu4 : 4 ≤ (I.filter (C.Adj u)).card := hw u hu
      have hv4 : 4 ≤ (I.filter (C.Adj v)).card := hw v hv
      have hinter : ((I.filter (C.Adj u)) ∩ (I.filter (C.Adj v))).Nonempty := by
        rw [← card_pos]
        have hunion : ((I.filter (C.Adj u)) ∪ (I.filter (C.Adj v))).card ≤ I.card :=
          card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        have hadd := card_union_add_card_inter (I.filter (C.Adj u)) (I.filter (C.Adj v))
        omega
      obtain ⟨z, hz⟩ := hinter
      rw [mem_inter, mem_filter, mem_filter] at hz
      exact not_adj_of_common_nbr hC hz.1.2 hz.2.2
    exact embed_of_indep_seven hRcard hRind

lemma embed_of_nonadj_W_ge_5 {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (hC : C.CliqueFree 3)
    (hα : ∀ I : Finset (Fin 13), IsIndep C I → I.card ≤ 5)
    {x y : Fin 13} (hxy_ne : x ≠ y) (hxy : ¬ C.Adj x y)
    (hW : 5 ≤ (univ.filter (fun u => u ≠ x ∧ u ≠ y ∧ ¬ C.Adj x u ∧ ¬ C.Adj y u)).card) :
    TargetG ⊑ Cᶜ := by
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hW
  have hxS : x ∉ S := fun h => (mem_filter.mp (hSsub h)).2.1 rfl
  have hyS : y ∉ S := fun h => (mem_filter.mp (hSsub h)).2.2.1 rfl
  have hx_na : ∀ s ∈ S, ¬ C.Adj x s := fun s hs => (mem_filter.mp (hSsub hs)).2.2.2.1
  have hy_na : ∀ s ∈ S, ¬ C.Adj y s := fun s hs => (mem_filter.mp (hSsub hs)).2.2.2.2
  have hdeg3 : ∀ s ∈ S, degIn C S s ≤ 3 := by
    intro s hs
    by_contra hgt
    push Not at hgt
    let I6 := insert x (insert y (S.filter (C.Adj s)))
    have hx_not : x ∉ insert y (S.filter (C.Adj s)) := by
      simp only [mem_insert, mem_filter, not_or, not_and]
      exact ⟨hxy_ne, fun h => (hxS h).elim⟩
    have hy_not : y ∉ S.filter (C.Adj s) := fun h => hyS (mem_filter.mp h).1
    have hI6card : 6 ≤ I6.card := by
      rw [card_insert_of_notMem hx_not, card_insert_of_notMem hy_not]
      have h4 : 4 ≤ (S.filter (C.Adj s)).card := hgt
      omega
    have hI6ind : IsIndep C I6 := by
      intro a ha b hb
      have hNind := indep_nbrs hC S s
      simp only [I6, mem_insert] at ha hb
      rcases ha with rfl | rfl | haN <;> rcases hb with rfl | rfl | hbN
      · exact C.irrefl
      · exact hxy
      · exact hx_na b (mem_filter.mp hbN).1
      · exact fun h => hxy h.symm
      · exact C.irrefl
      · exact hy_na b (mem_filter.mp hbN).1
      · exact fun h => hx_na a (mem_filter.mp haN).1 h.symm
      · exact fun h => hy_na a (mem_filter.mp haN).1 h.symm
      · exact hNind a haN b hbN
    have := hα I6 hI6ind
    omega
  by_cases hsum10 : degSum C S ≤ 10
  · exact embed_of_five_deg3_sum10 hC hxy_ne hxy hScard hxS hyS hx_na hy_na hdeg3 hsum10
  · push Not at hsum10
    have h3 : ∃ a1 ∈ S, degIn C S a1 = 3 := by
      by_contra hno
      push Not at hno
      have hle2 : ∀ v ∈ S, degIn C S v ≤ 2 := fun v hv => by
        have := hdeg3 v hv; have := hno v hv; omega
      have : degSum C S ≤ 10 := calc degSum C S ≤ ∑ _v ∈ S, 2 := sum_le_sum hle2
        _ = 10 := by rw [sum_const, smul_eq_mul, hScard]
      omega
    obtain ⟨a1, ha1, hda1⟩ := h3
    obtain ⟨a2, ha2, ha21, ha12_na, hSeq, hsum_eq⟩ := degSum_eq_twice_star_of_deg3 hC hScard ha1 hda1
    have hda2 : degIn C S a2 = 3 := by
      have := hdeg3 a2 ha2
      omega
    let B := S.filter (C.Adj a1)
    have hBcard : B.card = 3 := hda1
    have hBind : IsIndep C B := indep_nbrs hC S a1
    have hBsub : B ⊆ S := filter_subset _ _
    have ha2_allB : ∀ b ∈ B, C.Adj a2 b := by
      have hsub : S.filter (C.Adj a2) ⊆ B := by
        intro u hu
        rw [mem_filter] at hu
        rw [hSeq] at hu
        simp only [mem_insert] at hu
        rcases hu.1 with rfl | rfl | huB
        · exact (ha12_na hu.2.symm).elim
        · exact (C.irrefl hu.2).elim
        · exact huB
      have heq : S.filter (C.Adj a2) = B := by
        refine eq_of_subset_of_card_le hsub ?_
        have h3 : (S.filter (C.Adj a2)).card = 3 := hda2
        omega
      intro b hb
      rw [← heq, mem_filter] at hb
      exact hb.2
    let U := (univ.filter (fun u => C.Adj a1 u ∨ C.Adj a2 u)) \ B
    have hU_na_B : ∀ u ∈ U, ∀ b ∈ B, ¬ C.Adj u b := by
      intro u hu b hb
      rw [mem_sdiff, mem_filter] at hu
      have hb1 : C.Adj a1 b := (mem_filter.mp hb).2
      have hb2 : C.Adj a2 b := ha2_allB b hb
      rcases hu.1.2 with h1 | h2
      · exact not_adj_of_common_nbr hC h1.symm hb1.symm
      · exact not_adj_of_common_nbr hC h2.symm hb2.symm
    by_cases hU2 : 2 ≤ U.card
    · obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq hU2
      obtain ⟨u1, u2, hu12, hPeq⟩ := card_eq_two.mp hPcard
      have hu1U : u1 ∈ U := hPsub (by rw [hPeq]; simp)
      have hu2U : u2 ∈ U := hPsub (by rw [hPeq]; simp)
      obtain ⟨b1, b2, b3, hb12, hb13, hb23, hBeq⟩ := card_eq_three.mp hBcard
      have hb1 : b1 ∈ B := by rw [hBeq]; simp
      have hb2 : b2 ∈ B := by rw [hBeq]; simp
      have hb3 : b3 ∈ B := by rw [hBeq]; simp
      have hU_not_xy : ∀ u ∈ U, u ≠ x ∧ u ≠ y := by
        intro u hu
        rw [mem_sdiff, mem_filter] at hu
        refine ⟨?_, ?_⟩
        · rintro rfl
          rcases hu.1.2 with h1 | h2
          · exact hx_na a1 ha1 h1.symm
          · exact hx_na a2 ha2 h2.symm
        · rintro rfl
          rcases hu.1.2 with h1 | h2
          · exact hy_na a1 ha1 h1.symm
          · exact hy_na a2 ha2 h2.symm
      have hU_not_B : ∀ u ∈ U, u ∉ B := fun u hu => (mem_sdiff.mp hu).2
      have hB_not_xy : ∀ b ∈ B, b ≠ x ∧ b ≠ y := fun b hb =>
        ⟨fun h => hxS (h ▸ hBsub hb), fun h => hyS (h ▸ hBsub hb)⟩
      let S4 : Finset (Fin 13) := {x, y, u1, u2}
      have hS4card : S4.card = 4 := by
        rw [card_insert_of_notMem (by simp [hxy_ne, (hU_not_xy u1 hu1U).1.symm, (hU_not_xy u2 hu2U).1.symm]),
          card_insert_of_notMem (by simp [(hU_not_xy u1 hu1U).2.symm, (hU_not_xy u2 hu2U).2.symm]),
          card_insert_of_notMem (by simp [hu12]), card_singleton]
      have hb3_not_S4 : b3 ∉ S4 := by
        simp only [S4, mem_insert, mem_singleton, not_or]
        exact ⟨(hB_not_xy b3 hb3).1, (hB_not_xy b3 hb3).2,
          fun h => hU_not_B u1 hu1U (h ▸ hb3), fun h => hU_not_B u2 hu2U (h ▸ hb3)⟩
      let S' := insert b3 S4
      have hS'card : S'.card = 5 := by rw [card_insert_of_notMem hb3_not_S4, hS4card]
      have hb1_not_S' : b1 ∉ S' := by
        simp only [S', S4, mem_insert, mem_singleton, not_or]
        exact ⟨hb13, (hB_not_xy b1 hb1).1, (hB_not_xy b1 hb1).2,
          fun h => hU_not_B u1 hu1U (h ▸ hb1), fun h => hU_not_B u2 hu2U (h ▸ hb1)⟩
      have hb2_not_S' : b2 ∉ S' := by
        simp only [S', S4, mem_insert, mem_singleton, not_or]
        exact ⟨hb23, (hB_not_xy b2 hb2).1, (hB_not_xy b2 hb2).2,
          fun h => hU_not_B u1 hu1U (h ▸ hb2), fun h => hU_not_B u2 hu2U (h ▸ hb2)⟩
      have hb_na_S' : ∀ b ∈ B, ∀ s ∈ S', ¬ C.Adj b s := by
        intro b hb s hs
        simp only [S', S4, mem_insert, mem_singleton] at hs
        rcases hs with h | h | h | h | h <;> rw [h]
        · exact hBind b hb b3 hb3
        · exact fun hadj => hx_na b (hBsub hb) hadj.symm
        · exact fun hadj => hy_na b (hBsub hb) hadj.symm
        · exact fun hadj => hU_na_B u1 hu1U b hb hadj.symm
        · exact fun hadj => hU_na_B u2 hu2U b hb hadj.symm
      have hb1_na : ∀ s ∈ S', ¬ C.Adj b1 s := hb_na_S' b1 hb1
      have hb2_na : ∀ s ∈ S', ¬ C.Adj b2 s := hb_na_S' b2 hb2
      have hb3_iso : ∀ s ∈ S', ¬ C.Adj b3 s := hb_na_S' b3 hb3
      have hdeg_b3 : degIn C S' b3 = 0 := by
        change (S'.filter (C.Adj b3)).card = 0
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun s hs => hb3_iso s hs
      have hdeg_S4_eq : ∀ s ∈ S4, degIn C S' s = degIn C S4 s := by
        intro s hs
        change (S'.filter (C.Adj s)).card = (S4.filter (C.Adj s)).card
        congr 1
        ext u
        simp only [S', mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hu4, hadj⟩
          · exact (hb3_iso s (mem_insert_of_mem hs) hadj.symm).elim
          · exact ⟨hu4, hadj⟩
        · rintro ⟨hu4, hadj⟩
          exact ⟨Or.inr hu4, hadj⟩
      have hdeg3' : ∀ s ∈ S', degIn C S' s ≤ 3 := by
        intro s hs
        simp only [S', mem_insert] at hs
        rcases hs with rfl | hs4
        · omega
        · rw [hdeg_S4_eq s hs4]
          have hsub : S4.filter (C.Adj s) ⊆ S4.erase s := fun u hu =>
            mem_erase.mpr ⟨(mem_filter.mp hu).2.ne.symm, (mem_filter.mp hu).1⟩
          have := card_le_card hsub
          rw [card_erase_of_mem hs4, hS4card] at this
          exact this
      have hsum' : degSum C S' ≤ 10 := by
        calc degSum C S' = degIn C S' b3 + ∑ s ∈ S4, degIn C S' s := sum_insert hb3_not_S4
          _ = ∑ s ∈ S4, degIn C S4 s := by rw [hdeg_b3, zero_add, sum_congr rfl hdeg_S4_eq]
          _ ≤ 8 := degSum_four_le_eight hC hS4card
          _ ≤ 10 := by omega
      exact embed_of_five_deg3_sum10 hC hb12 (hBind b1 hb1 b2 hb2) hS'card
        hb1_not_S' hb2_not_S' hb1_na hb2_na hdeg3' hsum'
    · push Not at hU2
      let Wa := univ.filter (fun u => u ≠ a1 ∧ u ≠ a2 ∧ ¬ C.Adj a1 u ∧ ¬ C.Adj a2 u)
      have hWa_card : 7 ≤ Wa.card := by
        let Bad := insert a1 (insert a2 (univ.filter (fun u => C.Adj a1 u ∨ C.Adj a2 u)))
        have hBad_card : Bad.card ≤ 6 := by
          have hfilt_sub : univ.filter (fun u => C.Adj a1 u ∨ C.Adj a2 u) ⊆ B ∪ U := by
            intro u hu
            by_cases huB : u ∈ B
            · exact mem_union_left U huB
            · exact mem_union_right B (mem_sdiff.mpr ⟨hu, huB⟩)
          have hfc : (univ.filter (fun u => C.Adj a1 u ∨ C.Adj a2 u)).card ≤ 4 := by
            calc (univ.filter (fun u => C.Adj a1 u ∨ C.Adj a2 u)).card
                ≤ (B ∪ U).card := card_le_card hfilt_sub
              _ ≤ B.card + U.card := card_union_le B U
              _ ≤ 4 := by omega
          have h1 := card_insert_le a1 (insert a2 (univ.filter (fun u => C.Adj a1 u ∨ C.Adj a2 u)))
          have h2 := card_insert_le a2 (univ.filter (fun u => C.Adj a1 u ∨ C.Adj a2 u))
          dsimp only [Bad]
          omega
        have hWa_eq : Wa = univ \ Bad := by
          ext u
          simp only [Wa, Bad, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, not_or]
        rw [hWa_eq, card_sdiff_of_subset (subset_univ Bad), card_univ, Fintype.card_fin]
        omega
      obtain ⟨H7, hH7sub, hH7card⟩ := exists_subset_card_eq hWa_card
      have ha1_not_H7 : a1 ∉ H7 := fun h => (mem_filter.mp (hH7sub h)).2.1 rfl
      have ha2_not_H7 : a2 ∉ H7 := fun h => (mem_filter.mp (hH7sub h)).2.2.1 rfl
      have ha1_na_H7 : ∀ s ∈ H7, ¬ C.Adj a1 s := fun s hs => (mem_filter.mp (hH7sub hs)).2.2.2.1
      have ha2_na_H7 : ∀ s ∈ H7, ¬ C.Adj a2 s := fun s hs => (mem_filter.mp (hH7sub hs)).2.2.2.2
      have hdeg3_T : ∀ T ∈ H7.powersetCard 5, ∀ s ∈ T, degIn C T s ≤ 3 := by
        intro T hT s hs
        rw [mem_powersetCard] at hT
        by_contra hgt
        push Not at hgt
        let I6 := insert a1 (insert a2 (T.filter (C.Adj s)))
        have ha1_n : a1 ∉ insert a2 (T.filter (C.Adj s)) := by
          simp only [mem_insert, mem_filter, not_or, not_and]
          exact ⟨ha21.symm, fun h => (ha1_not_H7 (hT.1 h)).elim⟩
        have ha2_n : a2 ∉ T.filter (C.Adj s) := fun h => ha2_not_H7 (hT.1 (mem_filter.mp h).1)
        have hI6card : 6 ≤ I6.card := by
          rw [card_insert_of_notMem ha1_n, card_insert_of_notMem ha2_n]
          have h4 : 4 ≤ (T.filter (C.Adj s)).card := hgt
          omega
        have hI6ind : IsIndep C I6 := by
          intro p hp q hq
          have hNind := indep_nbrs hC T s
          simp only [I6, mem_insert] at hp hq
          rcases hp with rfl | rfl | hpN <;> rcases hq with rfl | rfl | hqN
          · exact C.irrefl
          · exact ha12_na
          · exact ha1_na_H7 q (hT.1 (mem_filter.mp hqN).1)
          · exact fun h => ha12_na h.symm
          · exact C.irrefl
          · exact ha2_na_H7 q (hT.1 (mem_filter.mp hqN).1)
          · exact fun h => ha1_na_H7 p (hT.1 (mem_filter.mp hpN).1) h.symm
          · exact fun h => ha2_na_H7 p (hT.1 (mem_filter.mp hpN).1) h.symm
          · exact hNind p hpN q hqN
        have := hα I6 hI6ind
        omega
      have hex_T : ∃ T ∈ H7.powersetCard 5, degSum C T ≤ 10 := by
        by_contra hall
        push Not at hall
        have hall12 : ∀ T ∈ H7.powersetCard 5, degSum C T = 12 := by
          intro T hT
          have hgt10 := hall T hT
          have hev := degSum_even C T
          have hTcard := (mem_powersetCard.mp hT).2
          have hd3 := hdeg3_T T hT
          have hle12 : degSum C T ≤ 12 := by
            by_cases h3' : ∃ v ∈ T, degIn C T v = 3
            · obtain ⟨v, hv, hdv⟩ := h3'
              obtain ⟨w, hwT, _, _, _, hsum⟩ := degSum_eq_twice_star_of_deg3 hC hTcard hv hdv
              have := hd3 w hwT
              omega
            · push Not at h3'
              have hle2 : ∀ v ∈ T, degIn C T v ≤ 2 := fun v hv => by
                have := hd3 v hv; have := h3' v hv; omega
              calc degSum C T ≤ ∑ _v ∈ T, 2 := sum_le_sum hle2
                _ = 10 := by rw [sum_const, smul_eq_mul, hTcard]
                _ ≤ 12 := by omega
          rcases hev with ⟨m, hm⟩
          omega
        have hLHS : ∑ T ∈ H7.powersetCard 5, degSum C T = 252 := by
          rw [sum_congr rfl hall12, sum_const, smul_eq_mul, card_powersetCard, hH7card]
          decide
        have hRHS : ∑ T ∈ H7.powersetCard 5, degSum C T = 10 * degSum C H7 := by
          have hstep : ∀ T ∈ H7.powersetCard 5,
              degSum C T = ∑ u ∈ H7, ∑ v ∈ H7, if u ∈ T ∧ v ∈ T ∧ C.Adj u v then 1 else 0 := by
            intro T hT
            have hTsub := (mem_powersetCard.mp hT).1
            simp only [degSum, degIn, card_filter]
            rw [← sum_subset hTsub]
            · refine sum_congr rfl fun u hu => ?_
              rw [← sum_subset hTsub]
              · refine sum_congr rfl fun v hv => by simp [hu, hv]
              · intro v _ hvT; simp [hvT]
            · intro u _ huT
              simp [huT]
          calc ∑ T ∈ H7.powersetCard 5, degSum C T
              = ∑ T ∈ H7.powersetCard 5, ∑ u ∈ H7, ∑ v ∈ H7,
                  if u ∈ T ∧ v ∈ T ∧ C.Adj u v then 1 else 0 := sum_congr rfl hstep
            _ = ∑ u ∈ H7, ∑ v ∈ H7, ∑ T ∈ H7.powersetCard 5,
                  if u ∈ T ∧ v ∈ T ∧ C.Adj u v then 1 else 0 := by
                rw [sum_comm]
                refine sum_congr rfl fun u _ => sum_comm
            _ = ∑ u ∈ H7, ∑ v ∈ H7, if C.Adj u v then 10 else 0 := by
                refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
                by_cases huv : C.Adj u v
                · rw [if_pos huv]
                  have huv_ne : u ≠ v := huv.ne
                  have hcard10 : ((H7.powersetCard 5).filter (fun T => u ∈ T ∧ v ∈ T)).card = 10 := by
                    let H5 := (H7.erase u).erase v
                    have hH5card : H5.card = 5 := by
                      rw [card_erase_of_mem (mem_erase.mpr ⟨huv_ne.symm, hv⟩), card_erase_of_mem hu, hH7card]
                    have hbij : ((H7.powersetCard 5).filter (fun T => u ∈ T ∧ v ∈ T)).card =
                        (H5.powersetCard 3).card := by
                      refine card_bij (fun T _ => (T.erase u).erase v) ?_ ?_ ?_
                      · intro T hT
                        rw [mem_filter, mem_powersetCard] at hT
                        rw [mem_powersetCard]
                        refine ⟨?_, ?_⟩
                        · intro z hz
                          rw [mem_erase, mem_erase] at hz
                          exact mem_erase.mpr ⟨hz.1, mem_erase.mpr ⟨hz.2.1, hT.1.1 hz.2.2⟩⟩
                        · rw [card_erase_of_mem (mem_erase.mpr ⟨huv_ne.symm, hT.2.2⟩),
                            card_erase_of_mem hT.2.1, hT.1.2]
                      · intro T1 hT1 T2 hT2 heq
                        rw [mem_filter] at hT1 hT2
                        ext z
                        by_cases hzu : z = u
                        · subst hzu; simp [hT1.2.1, hT2.2.1]
                        · by_cases hzv : z = v
                          · subst hzv; simp [hT1.2.2, hT2.2.2]
                          · have := congrArg (fun A => z ∈ A) heq
                            simpa [mem_erase, hzu, hzv] using this
                      · intro A hA
                        rw [mem_powersetCard] at hA
                        have huA : u ∉ A := fun h => (notMem_erase u H7) (mem_of_mem_erase (hA.1 h))
                        have hvA : v ∉ A := fun h => (notMem_erase v (H7.erase u)) (hA.1 h)
                        refine ⟨insert u (insert v A), ?_, ?_⟩
                        · rw [mem_filter, mem_powersetCard]
                          refine ⟨⟨?_, ?_⟩, mem_insert_self u _, mem_insert_of_mem (mem_insert_self v _)⟩
                          · intro z hz
                            simp only [mem_insert] at hz
                            rcases hz with rfl | rfl | hzA
                            · exact hu
                            · exact hv
                            · exact mem_of_mem_erase (mem_of_mem_erase (hA.1 hzA))
                          · rw [card_insert_of_notMem (by simp [huv_ne, huA]),
                              card_insert_of_notMem hvA, hA.2]
                        · ext z
                          simp only [mem_erase, mem_insert]
                          constructor
                          · rintro ⟨hzv, hzu, rfl | rfl | hzA⟩
                            · exact (hzu rfl).elim
                            · exact (hzv rfl).elim
                            · exact hzA
                          · intro hzA
                            exact ⟨fun h => hvA (h ▸ hzA), fun h => huA (h ▸ hzA), Or.inr (Or.inr hzA)⟩
                    rw [hbij, card_powersetCard, hH5card]
                    decide
                  rw [← hcard10, card_filter]
                  refine sum_congr rfl fun T _ => by simp [huv]
                · rw [if_neg huv]
                  simp [huv]
            _ = 10 * degSum C H7 := by
                simp only [degSum, degIn, card_filter, mul_sum]
                refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> omega
        rcases degSum_even C H7 with ⟨m, hm⟩
        omega
      obtain ⟨T, hT, hTsum⟩ := hex_T
      have hTsub := (mem_powersetCard.mp hT).1
      have hTcard := (mem_powersetCard.mp hT).2
      exact embed_of_five_deg3_sum10 hC ha21.symm ha12_na hTcard
        (fun h => ha1_not_H7 (hTsub h)) (fun h => ha2_not_H7 (hTsub h))
        (fun s hs => ha1_na_H7 s (hTsub hs)) (fun s hs => ha2_na_H7 s (hTsub hs))
        (hdeg3_T T hT) hTsum

lemma quad_bound_of_sum_le (f : Fin 13 → ℕ) (hf : ∀ x, f x ≤ 5)
    (hsum : 7 * ∑ x, (12 - f x) + ∑ x, f x * (f x - 1) ≤
      ∑ x, f x * (12 - f x) + ∑ x, f x * (12 - f x)) :
    (0 : ℤ) ≤ ∑ x : Fin 13, (32 * (f x : ℤ) - 3 * ((f x : ℤ) ^ 2) - 84) := by
  have hleZ : ((7 * ∑ x, (12 - f x) + ∑ x, f x * (f x - 1) : ℕ) : ℤ) ≤
      ((∑ x, f x * (12 - f x) + ∑ x, f x * (12 - f x) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hsum
  have hterm : ∀ x : Fin 13,
      2 * ((f x * (12 - f x) : ℕ) : ℤ) - 7 * ((12 - f x : ℕ) : ℤ) - ((f x * (f x - 1) : ℕ) : ℤ) =
        32 * (f x : ℤ) - 3 * ((f x : ℤ) ^ 2) - 84 := by
    intro x
    have hx5 := hf x
    have hcases : f x = 0 ∨ f x = 1 ∨ f x = 2 ∨ f x = 3 ∨ f x = 4 ∨ f x = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> simp [h]
  have hsum_eq : ∑ x : Fin 13, (32 * (f x : ℤ) - 3 * ((f x : ℤ) ^ 2) - 84) =
      ((∑ x, f x * (12 - f x) + ∑ x, f x * (12 - f x) : ℕ) : ℤ) -
      ((7 * ∑ x, (12 - f x) + ∑ x, f x * (f x - 1) : ℕ) : ℤ) := by
    rw [← sum_congr rfl (fun x _ => hterm x)]
    simp only [sum_sub_distrib, ← mul_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    ring
  linarith

lemma no_twelve_deg5_one_deg4 {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (hC : C.CliqueFree 3)
    (hα : ∀ I : Finset (Fin 13), IsIndep C I → I.card ≤ 5)
    (hd_ge4 : ∀ v : Fin 13, 4 ≤ (univ.filter (C.Adj v)).card)
    (hd_le5 : ∀ v : Fin 13, (univ.filter (C.Adj v)).card ≤ 5)
    (hpair : ∀ x y : Fin 13, x ≠ y → ¬ C.Adj x y →
      7 + ((univ.filter (C.Adj x)) ∩ (univ.filter (C.Adj y))).card ≤
        (univ.filter (C.Adj x)).card + (univ.filter (C.Adj y)).card)
    (hD4card : (univ.filter (fun v : Fin 13 => (univ.filter (C.Adj v)).card = 4)).card = 1) :
    False := by
  let D4 := univ.filter (fun v : Fin 13 => (univ.filter (C.Adj v)).card = 4)
  have hex5 : ∃ x : Fin 13, (univ.filter (C.Adj x)).card = 5 := by
    have hD4c : D4.card = 1 := hD4card
    have hne : (univ \ D4).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ D4), card_univ, Fintype.card_fin]
      omega
    obtain ⟨x, hx⟩ := hne
    rw [mem_sdiff, mem_filter] at hx
    have h4 := hd_ge4 x; have h5 := hd_le5 x
    refine ⟨x, ?_⟩
    have : (univ.filter (C.Adj x)).card ≠ 4 := fun h => hx.2 ⟨mem_univ x, h⟩
    omega
  obtain ⟨x, hdx⟩ := hex5
  let I := univ.filter (C.Adj x)
  have hIcard : I.card = 5 := hdx
  have hIind : IsIndep C I := indep_nbrs hC univ x
  have hxI : x ∉ I := by simp [I]
  let R := univ \ insert x I
  have hRcard : R.card = 7 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hxI, hIcard]
  have he_lo : 19 ≤ ∑ u ∈ I, (R.filter (C.Adj u)).card := by
    have hu_eq : ∀ u ∈ I, (R.filter (C.Adj u)).card = (univ.filter (C.Adj u)).card - 1 := by
      intro u hu
      have hxu : C.Adj x u := (mem_filter.mp hu).2
      have hfilt : R.filter (C.Adj u) = (univ.filter (C.Adj u)).erase x := by
        ext z
        simp only [R, mem_filter, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase, not_or]
        constructor
        · intro ⟨⟨hzx, _⟩, huz⟩
          exact ⟨hzx, huz⟩
        · intro ⟨hzx, huz⟩
          exact ⟨⟨hzx, fun hzI => hIind u hu z hzI huz⟩, huz⟩
      rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨mem_univ x, hxu.symm⟩)]
    rw [sum_congr rfl hu_eq]
    have hD4I : (I ∩ D4).card ≤ 1 := (card_le_card inter_subset_right).trans (by exact Nat.le_of_eq hD4card)
    have hite : ∀ u ∈ I, ((univ.filter (C.Adj u)).card - 1) + (if u ∈ D4 then 1 else 0) = 4 := by
      intro u _
      have h4 := hd_ge4 u; have h5 := hd_le5 u
      by_cases h : u ∈ D4
      · rw [if_pos h]
        have : (univ.filter (C.Adj u)).card = 4 := (mem_filter.mp h).2
        omega
      · rw [if_neg h]
        have : (univ.filter (C.Adj u)).card ≠ 4 := fun hd4 => h (mem_filter.mpr ⟨mem_univ u, hd4⟩)
        omega
    have hadd : ∑ u ∈ I, ((univ.filter (C.Adj u)).card - 1) + (I ∩ D4).card = 20 := by
      have hcap : (I ∩ D4).card = ∑ u ∈ I, (if u ∈ D4 then 1 else 0) := by
        rw [← card_filter]
        exact congrArg Finset.card (by ext u; simp only [mem_inter, mem_filter])
      rw [hcap, ← sum_add_distrib, sum_congr rfl hite, sum_const, smul_eq_mul, hIcard]
    omega
  have hswap : ∑ u ∈ I, (R.filter (C.Adj u)).card = ∑ r ∈ R, (I.filter (C.Adj r)).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => by simp [SimpleGraph.adj_comm]
  have hr_le3 : ∀ r ∈ R, (I.filter (C.Adj r)).card ≤ 3 := by
    intro r hr
    rw [mem_sdiff, mem_insert] at hr
    have hrx : x ≠ r := fun h => hr.2 (Or.inl h.symm)
    have hxr_na : ¬ C.Adj x r := fun h => hr.2 (Or.inr (mem_filter.mpr ⟨mem_univ r, h⟩))
    have hp := hpair x r hrx hxr_na
    have hdr := hd_le5 r
    have hcap : (I.filter (C.Adj r)).card = ((univ.filter (C.Adj x)) ∩ (univ.filter (C.Adj r))).card := by
      congr 1; ext z; simp [I, mem_inter, mem_filter]
    rw [hcap]
    omega
  let B := R.filter (fun r => (I.filter (C.Adj r)).card = 3)
  have hBcard : B.card ≤ 4 := by
    have hxB : x ∉ B := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_self x I)
    have hBind : IsIndep C (insert x B) := by
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | haB <;> rcases hb with rfl | hbB
      · exact C.irrefl
      · exact fun h => (mem_sdiff.mp (mem_filter.mp hbB).1).2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ b, h⟩))
      · exact fun h => (mem_sdiff.mp (mem_filter.mp haB).1).2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ a, h.symm⟩))
      · have ha3 : (I.filter (C.Adj a)).card = 3 := (mem_filter.mp haB).2
        have hb3 : (I.filter (C.Adj b)).card = 3 := (mem_filter.mp hbB).2
        have hinter : ((I.filter (C.Adj a)) ∩ (I.filter (C.Adj b))).Nonempty := by
          rw [← card_pos]
          have hunion : ((I.filter (C.Adj a)) ∪ (I.filter (C.Adj b))).card ≤ I.card :=
            card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
          have hadd := card_union_add_card_inter (I.filter (C.Adj a)) (I.filter (C.Adj b))
          omega
        obtain ⟨z, hz⟩ := hinter
        rw [mem_inter] at hz
        exact not_adj_of_common_nbr hC (mem_filter.mp hz.1).2 (mem_filter.mp hz.2).2
    have h5 := hα (insert x B) hBind
    rw [card_insert_of_notMem hxB] at h5
    omega
  have he_hi : ∑ r ∈ R, (I.filter (C.Adj r)).card ≤ 18 := by
    have hbound : ∀ r ∈ R, (I.filter (C.Adj r)).card ≤ 2 + if r ∈ B then 1 else 0 := by
      intro r hr
      have h3 := hr_le3 r hr
      by_cases h : r ∈ B
      · rw [if_pos h]; omega
      · rw [if_neg h]
        have : (I.filter (C.Adj r)).card ≠ 3 := fun heq => h (mem_filter.mpr ⟨hr, heq⟩)
        omega
    have hsumB : ∑ r ∈ R, (if r ∈ B then 1 else 0) = B.card := by
      rw [← card_filter]
      congr 1; ext r; simp only [B, mem_filter]; exact ⟨fun ⟨_, _, h⟩ => ⟨‹_›, h⟩, fun ⟨hr, h⟩ => ⟨hr, hr, h⟩⟩
    calc ∑ r ∈ R, (I.filter (C.Adj r)).card
        ≤ ∑ r ∈ R, (2 + if r ∈ B then 1 else 0) := sum_le_sum hbound
      _ = ∑ _r ∈ R, 2 + ∑ r ∈ R, (if r ∈ B then 1 else 0) := sum_add_distrib
      _ = 14 + B.card := by rw [sum_const, smul_eq_mul, hRcard, hsumB]
      _ ≤ 18 := by omega
  omega

lemma exists_nonadj_W_ge_5 {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (hC : C.CliqueFree 3)
    (hα : ∀ I : Finset (Fin 13), IsIndep C I → I.card ≤ 5) :
    ∃ x y : Fin 13, x ≠ y ∧ ¬ C.Adj x y ∧
      5 ≤ (univ.filter (fun u => u ≠ x ∧ u ≠ y ∧ ¬ C.Adj x u ∧ ¬ C.Adj y u)).card := by
  by_contra hall
  push Not at hall
  let d : Fin 13 → ℕ := fun v => (univ.filter (C.Adj v)).card
  have hd_le5 : ∀ v : Fin 13, d v ≤ 5 := card_filter_adj_le_of_indep hC hα
  have hpair : ∀ x y : Fin 13, x ≠ y → ¬ C.Adj x y →
      7 + ((univ.filter (C.Adj x)) ∩ (univ.filter (C.Adj y))).card ≤ d x + d y := by
    intro x y hxy_ne hxy
    have hW4 : (univ.filter (fun u => u ≠ x ∧ u ≠ y ∧ ¬ C.Adj x u ∧ ¬ C.Adj y u)).card ≤ 4 := by
      have := hall x y hxy_ne hxy
      omega
    let Nx := univ.filter (C.Adj x)
    let Ny := univ.filter (C.Adj y)
    have hx_not_U : x ∉ Nx ∪ Ny := by
      simp only [Nx, Ny, mem_union, mem_filter, mem_univ, true_and, not_or]
      exact ⟨C.irrefl, fun h => hxy h.symm⟩
    have hy_not_U : y ∉ Nx ∪ Ny := by
      simp only [Nx, Ny, mem_union, mem_filter, mem_univ, true_and, not_or]
      exact ⟨hxy, C.irrefl⟩
    have hcompl : univ.filter (fun u => u ≠ x ∧ u ≠ y ∧ ¬ C.Adj x u ∧ ¬ C.Adj y u) =
        univ \ insert x (insert y (Nx ∪ Ny)) := by
      ext u
      simp only [Nx, Ny, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_union, not_or]
    have hUcard : (Nx ∪ Ny).card ≥ 7 := by
      rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem (by simp [hxy_ne, hx_not_U]),
        card_insert_of_notMem hy_not_U] at hW4
      omega
    have hadd := card_union_add_card_inter Nx Ny
    change 7 + (Nx ∩ Ny).card ≤ Nx.card + Ny.card
    omega
  let P := (univ ×ˢ univ : Finset (Fin 13 × Fin 13)).filter (fun p => p.1 ≠ p.2 ∧ ¬ C.Adj p.1 p.2)
  have hsum_le : ∑ p ∈ P, (7 + ((univ.filter (C.Adj p.1)) ∩ (univ.filter (C.Adj p.2))).card) ≤
      ∑ p ∈ P, (d p.1 + d p.2) := by
    refine sum_le_sum fun p hp => ?_
    rw [mem_filter] at hp
    exact hpair p.1 p.2 hp.2.1 hp.2.2
  have hP_row : ∀ x : Fin 13, (univ.filter (fun y => x ≠ y ∧ ¬ C.Adj x y)).card = 12 - d x := by
    intro x
    have h1 : univ.filter (fun y => x ≠ y ∧ ¬ C.Adj x y) = univ \ insert x (univ.filter (C.Adj x)) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, not_or]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2⟩⟩
    have hx_not : x ∉ univ.filter (C.Adj x) := by simp
    rw [h1, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hx_not]
    dsimp only [d]
    omega
  have hP_card : P.card = ∑ x : Fin 13, (12 - d x) := by
    change ((univ ×ˢ univ).filter _).card = _
    rw [card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter, hP_row x]
  have hsum_dx : ∑ p ∈ P, d p.1 = ∑ x : Fin 13, d x * (12 - d x) := by
    change ∑ p ∈ (univ ×ˢ univ).filter _, d p.1 = _
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    change ∑ y : Fin 13, (if x ≠ y ∧ ¬ C.Adj x y then d x else 0) = _
    rw [← sum_filter, sum_const, smul_eq_mul, hP_row x, mul_comm]
  have hsum_dy : ∑ p ∈ P, d p.2 = ∑ y : Fin 13, d y * (12 - d y) := by
    change ∑ p ∈ (univ ×ˢ univ).filter _, d p.2 = _
    rw [sum_filter, sum_product_right]
    refine sum_congr rfl fun y _ => ?_
    change ∑ x : Fin 13, (if x ≠ y ∧ ¬ C.Adj x y then d y else 0) = _
    have hcol : (univ.filter (fun x : Fin 13 => x ≠ y ∧ ¬ C.Adj x y)).card = 12 - d y := by
      rw [← hP_row y]
      congr 1; ext x; simp [ne_comm, SimpleGraph.adj_comm]
    rw [← sum_filter, sum_const, smul_eq_mul, hcol, mul_comm]
  have hsum_inter : ∑ p ∈ P, ((univ.filter (C.Adj p.1)) ∩ (univ.filter (C.Adj p.2))).card =
      ∑ z : Fin 13, d z * (d z - 1) := by
    have hstep : ∀ p ∈ P,
        ((univ.filter (C.Adj p.1)) ∩ (univ.filter (C.Adj p.2))).card =
          ∑ z : Fin 13, if C.Adj p.1 z ∧ C.Adj p.2 z then 1 else 0 := by
      intro p _
      have heq : (univ.filter (C.Adj p.1)) ∩ (univ.filter (C.Adj p.2)) =
          univ.filter (fun z => C.Adj p.1 z ∧ C.Adj p.2 z) := by
        ext z; simp [mem_inter, mem_filter]
      rw [heq, card_filter]
    rw [sum_congr rfl hstep, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    have htri : P.filter (fun p => C.Adj p.1 z ∧ C.Adj p.2 z) =
        ((univ.filter (C.Adj z)) ×ˢ (univ.filter (C.Adj z))).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨x, y⟩
      simp only [P, mem_filter, mem_product, mem_univ, true_and]
      constructor
      · intro ⟨⟨hxy_ne, _⟩, hxz, hyz⟩
        exact ⟨⟨hxz.symm, hyz.symm⟩, hxy_ne⟩
      · intro ⟨⟨hzx, hzy⟩, hxy_ne⟩
        exact ⟨⟨hxy_ne, not_adj_of_common_nbr hC hzx.symm hzy.symm⟩, hzx.symm, hzy.symm⟩
    rw [← card_filter, htri]
    let Nz := univ.filter (C.Adj z)
    have hdiag : ((Nz ×ˢ Nz).filter (fun p => p.1 ≠ p.2)).card = Nz.card * (Nz.card - 1) := by
      rw [card_filter, sum_product]
      trans (∑ x ∈ Nz, (Nz.erase x).card)
      · refine sum_congr rfl fun x _ => ?_
        rw [← card_filter]
        congr 1; ext y; simp only [mem_filter, mem_erase, ne_comm]; tauto
      · rw [sum_congr rfl fun x hx => card_erase_of_mem hx, sum_const, smul_eq_mul]
    exact hdiag
  rw [sum_add_distrib, sum_const, smul_eq_mul, hP_card, hsum_inter,
    sum_add_distrib, hsum_dx, hsum_dy] at hsum_le
  have hZ : (0 : ℤ) ≤ ∑ x : Fin 13, (32 * (d x : ℤ) - 3 * ((d x : ℤ) ^ 2) - 84) :=
    quad_bound_of_sum_le d hd_le5 (by simpa [mul_comm] using hsum_le)
  have hd_ge4 : ∀ v : Fin 13, 4 ≤ d v := by
    intro v
    by_contra hlt
    push Not at hlt
    have hv_bad : 32 * (d v : ℤ) - 3 * ((d v : ℤ) ^ 2) - 84 ≤ -15 := by
      have : d v = 0 ∨ d v = 1 ∨ d v = 2 ∨ d v = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    have hother : ∀ u ∈ (univ.erase v), 32 * (d u : ℤ) - 3 * ((d u : ℤ) ^ 2) - 84 ≤ 1 := by
      intro u _
      have : d u ≤ 5 := hd_le5 u
      have : d u = 0 ∨ d u = 1 ∨ d u = 2 ∨ d u = 3 ∨ d u = 4 ∨ d u = 5 := by omega
      rcases this with h | h | h | h | h | h <;> simp [h]
    have htot : ∑ x : Fin 13, (32 * (d x : ℤ) - 3 * ((d x : ℤ) ^ 2) - 84) ≤ -3 := by
      rw [← add_sum_erase univ _ (mem_univ v)]
      have hs := sum_le_sum hother
      rw [sum_const, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hs
      simp only [nsmul_eq_mul, mul_one] at hs
      omega
    linarith
  let D4 := univ.filter (fun v : Fin 13 => d v = 4)
  have hsum_val : ∑ x : Fin 13, (32 * (d x : ℤ) - 3 * ((d x : ℤ) ^ 2) - 84) = 13 - 5 * (D4.card : ℤ) := by
    have hite : ∀ x : Fin 13,
        32 * (d x : ℤ) - 3 * ((d x : ℤ) ^ 2) - 84 = 1 - if d x = 4 then (5 : ℤ) else 0 := by
      intro x
      have h4 := hd_ge4 x; have h5 := hd_le5 x
      have : d x = 4 ∨ d x = 5 := by omega
      rcases this with h | h <;> simp [h]
    rw [sum_congr rfl fun x _ => hite x, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
    have h5c : ∑ x : Fin 13, (if d x = 4 then (5 : ℤ) else 0) = 5 * (D4.card : ℤ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change (D4.card : ℤ) * 5 = 5 * (D4.card : ℤ)
      ring
    rw [h5c]
    simp
  have hsum_d : ∑ x : Fin 13, d x = 65 - D4.card := by
    have hite : ∀ x : Fin 13, d x + (if d x = 4 then 1 else 0) = 5 := by
      intro x; have := hd_ge4 x; have := hd_le5 x; split_ifs <;> omega
    have hadd : ∑ x : Fin 13, d x + D4.card = 65 := by
      calc ∑ x : Fin 13, d x + D4.card
          = ∑ x : Fin 13, d x + ∑ x : Fin 13, (if d x = 4 then 1 else 0) := by
            rw [← card_filter]
        _ = ∑ x : Fin 13, (d x + if d x = 4 then 1 else 0) := (sum_add_distrib).symm
        _ = ∑ _x : Fin 13, 5 := sum_congr rfl fun x _ => hite x
        _ = 65 := by simp
    omega
  have hev_d : Even (∑ x : Fin 13, d x) := degSum_even C univ
  have hD4card : D4.card = 1 := by
    rcases hev_d with ⟨m, hm⟩
    omega
  exact no_twelve_deg5_one_deg4 hC hα hd_ge4 hd_le5 hpair hD4card

end Erdos1182H2Proof

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1.H2 := by
  classical
  intro C hC
  by_cases hα6 : ∃ I : Finset (Fin 13), 6 ≤ I.card ∧ Erdos1182H2Proof.IsIndep C I
  · obtain ⟨I, hIcard, hI⟩ := hα6
    exact Erdos1182H2Proof.embed_of_alpha_ge_six hC hIcard hI
  · push Not at hα6
    have hα5 : ∀ I : Finset (Fin 13), Erdos1182H2Proof.IsIndep C I → I.card ≤ 5 := by
      intro I hI
      by_contra hlt
      push Not at hlt
      exact hα6 I hlt hI
    obtain ⟨x, y, hxy_ne, hxy, hW⟩ := Erdos1182H2Proof.exists_nonadj_W_ge_5 hC hα5
    exact Erdos1182H2Proof.embed_of_nonadj_W_ge_5 hC hα5 hxy_ne hxy hW
