import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
Reduction `Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H3.R1.H1.R1`:
proves unconditionally that a critical core at order 63 cannot have every active vertex nonfull
(using a sharpened `U_eight_three_le_27` bound), separating orders 61..62 (H1) from order-63
active full-vertex cores (H2).
-/

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H3.R1.H1.R1
-- Credit: @hkalodner

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1

private lemma lone_symm {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (h : G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b) :
    G.Adj b a ∧ ¬ ∃ z, G.Adj z b ∧ G.Adj z a :=
  ⟨h.1.symm, fun ⟨z, hzb, hza⟩ => h.2 ⟨z, hza, hzb⟩⟩

private lemma not_adj_of_lone_nbhd {n : ℕ} {G : SimpleGraph (Fin n)} {v w1 w2 : Fin n}
    (h1 : G.Adj v w1 ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w1) (h2 : G.Adj v w2) : ¬ G.Adj w1 w2 :=
  fun hadj => h1.2 ⟨w2, h2.symm, hadj.symm⟩

private lemma core_edge_in_triangle {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), C.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false))
    (hdel : ∀ e ∈ C.edgeSet, ∃ c : Sym2 (Fin n) → Bool,
      ∀ t : Finset (Fin n), (C.deleteEdges {e}).IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b := by
  intro a b hab
  by_contra hno
  have he : s(a, b) ∈ C.edgeSet := hab
  obtain ⟨c, hc⟩ := hdel s(a, b) he
  apply hbad
  refine ⟨c, fun t ht => hc t ?_⟩
  refine ⟨fun x hx y hy hxy => ?_, ht.2⟩
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨ht.1 hx hy hxy, ?_⟩
  intro hmem
  have hpair : s(x, y) = s(a, b) := Set.mem_singleton_iff.mp hmem
  have hab_mem : a ∈ t ∧ b ∈ t := by
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩
  have hlt : ({a, b} : Finset (Fin n)).card < t.card := by
    rw [ht.2]
    exact lt_of_le_of_lt card_le_two (by decide)
  obtain ⟨z, hzt, hzab⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hza : z ≠ a := fun h => hzab (by simp [h])
  have hzb : z ≠ b := fun h => hzab (by simp [h])
  exact hno ⟨z, ht.1 hzt hab_mem.1 hza, ht.1 hzt hab_mem.2 hzb⟩

private lemma U_eight_three_le_27 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno13 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (v : Fin n) (S L A : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hScard : S.card = 8) (hLcard : L.card = 3)
    (hLA : L ⊆ A)
    (hdisSA : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 27 := by
  classical
  let lone (a b : Fin n) : Prop := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  have hnoSL : ∀ u ∈ S, ∀ w ∈ L, ¬ G.Adj u w := fun u hu w hw hadj =>
    (hL w hw).2 ⟨u, (hS u hu).symm, hadj⟩
  have hLind : ∀ w1 ∈ L, ∀ w2 ∈ L, ¬ G.Adj w1 w2 := fun w1 hw1 w2 hw2 =>
    not_adj_of_lone_nbhd (hL w1 hw1) (hL w2 hw2).1
  have hStri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
    fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hG
        (hS a ha) (hS b hb) (hS c hc) hab hac hbc
  have hnoTri_SL_I : ∀ (L' I : Finset (Fin n)), L' ⊆ L → I ⊆ A →
      G.IsIndepSet (I : Set (Fin n)) →
      ∀ a ∈ S ∪ L' ∪ I, ∀ b ∈ S ∪ L' ∪ I, ∀ c ∈ S ∪ L' ∪ I,
        ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
    intro L' I hL' hIA hIind a ha b hb c hc ⟨hab, hac, hbc⟩
    have hcase : ∀ x ∈ S ∪ L' ∪ I, ∀ y ∈ S ∪ L' ∪ I, ∀ z ∈ S ∪ L' ∪ I,
        x ∈ S → y ∈ S → G.Adj x y → G.Adj x z → G.Adj y z → False := by
      intro x _ y _ z hz hxS hyS hxy hxz hyz
      rcases mem_union.mp hz with hzSL | hzI
      · rcases mem_union.mp hzSL with hzS | hzL
        · exact hStri x hxS y hyS z hzS ⟨hxy, hxz, hyz⟩
        · exact hnoSL x hxS z (hL' hzL) hxz
      · exact (hsafe z (hIA hzI)).1 ⟨hxS, hxz.symm⟩ ⟨hyS, hyz.symm⟩ hxy.ne hxy
    rcases mem_union.mp ha with haSL | haI
    · rcases mem_union.mp haSL with haS | haL
      · rcases mem_union.mp hb with hbSL | hbI
        · rcases mem_union.mp hbSL with hbS | hbL
          · exact hcase a ha b hb c hc haS hbS hab hac hbc
          · exact hnoSL a haS b (hL' hbL) hab
        · rcases mem_union.mp hc with hcSL | hcI
          · rcases mem_union.mp hcSL with hcS | hcL
            · exact hcase a ha c hc b hb haS hcS hac hab hbc.symm
            · exact hnoSL a haS c (hL' hcL) hac
          · exact hIind hbI hcI hbc.ne hbc
      · rcases mem_union.mp hb with hbSL | hbI
        · rcases mem_union.mp hbSL with hbS | hbL
          · exact hnoSL b hbS a (hL' haL) hab.symm
          · exact hLind a (hL' haL) b (hL' hbL) hab
        · rcases mem_union.mp hc with hcSL | hcI
          · rcases mem_union.mp hcSL with hcS | hcL
            · exact hnoSL c hcS a (hL' haL) hac.symm
            · exact hLind a (hL' haL) c (hL' hcL) hac
          · exact hIind hbI hcI hbc.ne hbc
    · rcases mem_union.mp hb with hbSL | hbI
      · rcases mem_union.mp hbSL with hbS | hbL
        · rcases mem_union.mp hc with hcSL | hcI
          · rcases mem_union.mp hcSL with hcS | hcL
            · exact hcase b hb c hc a ha hbS hcS hbc hab.symm hac.symm
            · exact hnoSL b hbS c (hL' hcL) hbc
          · exact hIind haI hcI hac.ne hac
        · rcases mem_union.mp hc with hcSL | hcI
          · rcases mem_union.mp hcSL with hcS | hcL
            · exact hnoSL c hcS b (hL' hbL) hbc.symm
            · exact hLind b (hL' hbL) c (hL' hcL) hbc
          · exact hIind haI hcI hac.ne hac
      · exact hIind haI hbI hab.ne hab
  have hfree_SL_I : ∀ (L' I : Finset (Fin n)), L' ⊆ L → I ⊆ A →
      G.IsIndepSet (I : Set (Fin n)) →
      (∀ w ∈ L', ∀ x ∈ I, ¬ lone w x) →
      ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S ∪ L' ∪ I := by
    intro L' I hL' hIA hIind hnoLone
    rw [Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG]
    refine ⟨hnoTri_SL_I L' I hL' hIA hIind, ?_⟩
    intro a ha b hb hab
    by_contra hnl
    have hl : lone a b := ⟨hab, hnl⟩
    rcases mem_union.mp ha with haSL | haI
    · rcases mem_union.mp haSL with haS | haL
      · rcases mem_union.mp hb with hbSL | hbI
        · rcases mem_union.mp hbSL with hbS | hbL
          · exact hnl ⟨v, hS a haS, hS b hbS⟩
          · exact hnoSL a haS b (hL' hbL) hab
        · obtain ⟨z, hzb, hza⟩ := (hsafe b (hIA hbI)).2 a haS hab.symm
          exact hnl ⟨z, hza, hzb⟩
      · rcases mem_union.mp hb with hbSL | hbI
        · rcases mem_union.mp hbSL with hbS | hbL
          · exact hnoSL b hbS a (hL' haL) hab.symm
          · exact hLind a (hL' haL) b (hL' hbL) hab
        · exact hnoLone a haL b hbI hl
    · rcases mem_union.mp hb with hbSL | hbI
      · rcases mem_union.mp hbSL with hbS | hbL
        · obtain ⟨z, hza, hzb⟩ := (hsafe a (hIA haI)).2 b hbS hab
          exact hnl ⟨z, hza, hzb⟩
        · exact hnoLone b hbL a haI (lone_symm hl)
      · exact hIind haI hbI hab.ne hab
  let Z0 := (A \ L).filter (fun x => ∀ w ∈ L, ¬ lone w x)
  have hZ0_clique : G.IsClique (Z0 : Set (Fin n)) := by
    intro x hx y hy hxy
    by_contra hnadj
    have hIind : G.IsIndepSet (({x, y} : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab hadj
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hnadj hadj
      · exact hnadj hadj.symm
      · exact hab rfl
    have hIA : ({x, y} : Finset (Fin n)) ⊆ A := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_sdiff.mp (mem_filter.mp hx).1).1
      · rw [mem_singleton.mp hz]; exact (mem_sdiff.mp (mem_filter.mp hy).1).1
    have hnoL : ∀ w ∈ L, ∀ z ∈ ({x, y} : Finset (Fin n)), ¬ lone w z := by
      intro w hw z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_filter.mp hx).2 w hw
      · rw [mem_singleton.mp hz]; exact (mem_filter.mp hy).2 w hw
    have hUfree := hfree_SL_I L {x, y} subset_rfl hIA hIind hnoL
    have hdis_xy : Disjoint (S ∪ L) ({x, y} : Finset (Fin n)) := by
      refine disjoint_union_left.mpr ⟨hdisSA.mono_right hIA, ?_⟩
      refine disjoint_right.mpr fun z hz => ?_
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_sdiff.mp (mem_filter.mp hx).1).2
      · rw [mem_singleton.mp hz]; exact (mem_sdiff.mp (mem_filter.mp hy).1).2
    have hcard := hno13 (S ∪ L ∪ {x, y}) hUfree
    rw [card_union_of_disjoint hdis_xy, card_union_of_disjoint hdisSL,
      card_pair hxy, hScard, hLcard] at hcard
    omega
  have hZ0_le3 : Z0.card ≤ 3 := by
    by_contra! h4
    obtain ⟨t, htZ, ht4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ Z0.card)
    exact hG t ⟨hZ0_clique.subset (coe_subset.mpr htZ), ht4⟩
  let AT := (A \ L) \ Z0
  let degL (x : Fin n) : ℕ := (L.filter (fun w => lone w x)).card
  have hAT_pos : ∀ x ∈ AT, 1 ≤ degL x := by
    intro x hx
    have hxAL : x ∈ A \ L := (mem_sdiff.mp hx).1
    have hxnotZ : x ∉ Z0 := (mem_sdiff.mp hx).2
    have hnotall : ¬ ∀ w ∈ L, ¬ lone w x := fun hall =>
      hxnotZ (mem_filter.mpr ⟨hxAL, hall⟩)
    push Not at hnotall
    obtain ⟨w, hwL, hwx⟩ := hnotall
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hwL, hwx⟩⟩
  let B1 := AT.filter (fun x => degL x = 1)
  let Q := AT.filter (fun x => 2 ≤ degL x)
  have hAT_split : AT.card = B1.card + Q.card := by
    have hdis : Disjoint B1 Q :=
      disjoint_left.mpr fun x h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hdis]
    congr 1; ext x
    simp only [B1, Q, mem_union, mem_filter]
    constructor
    · intro hx; have := hAT_pos x hx
      by_cases h1 : degL x = 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hNL_le4 : ∀ w ∈ L, (AT.filter (fun x => lone w x)).card ≤ 4 := by
    intro w hwL
    let NL := AT.filter (fun x => lone w x)
    have hNL_A : NL ⊆ A := ((filter_subset _ _).trans sdiff_subset).trans sdiff_subset
    have hNL_ind : G.IsIndepSet (NL : Set (Fin n)) := by
      intro x hx y hy _ hadj
      exact not_adj_of_lone_nbhd (mem_filter.mp hx).2 (mem_filter.mp hy).2.1 hadj
    have hUfree := Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free
      G hG v S NL hS
      (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hNL_ind)
      (fun x hx => hsafe x (hNL_A hx))
      (fun x hx y hy hxy => (hNL_ind hx hy hxy.ne hxy).elim)
    have hle := hno13 (S ∪ NL) hUfree
    rw [card_union_of_disjoint (hdisSA.mono_right hNL_A), hScard] at hle
    change NL.card ≤ 4
    omega
  have hB1w_le2 : ∀ w ∈ L, (B1.filter (fun x => lone w x)).card ≤ 2 := by
    intro w hwL
    let Bw := B1.filter (fun x => lone w x)
    let L' := L.erase w
    have hBw_A : Bw ⊆ A :=
      (((filter_subset _ _).trans (filter_subset _ _)).trans sdiff_subset).trans sdiff_subset
    have hBw_ind : G.IsIndepSet (Bw : Set (Fin n)) := by
      intro x hx y hy _ hadj
      exact not_adj_of_lone_nbhd (mem_filter.mp hx).2 (mem_filter.mp hy).2.1 hadj
    have hnoL' : ∀ w' ∈ L', ∀ x ∈ Bw, ¬ lone w' x := by
      intro w' hw' x hx hlw'
      have hw'ne : w' ≠ w := ne_of_mem_erase hw'
      have hw'L : w' ∈ L := mem_of_mem_erase hw'
      have hlw : lone w x := (mem_filter.mp hx).2
      have hdeg1 : degL x = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
      exact hw'ne (card_le_one_iff.mp hdeg1.le
        (mem_filter.mpr ⟨hw'L, hlw'⟩) (mem_filter.mpr ⟨hwL, hlw⟩))
    have hUfree := hfree_SL_I L' Bw (erase_subset _ _) hBw_A hBw_ind hnoL'
    have hdis_SL' : Disjoint S L' := hdisSL.mono_right (erase_subset _ _)
    have hdis_Bw : Disjoint (S ∪ L') Bw := by
      refine disjoint_union_left.mpr ⟨hdisSA.mono_right hBw_A, ?_⟩
      refine disjoint_right.mpr fun x hx hmem => ?_
      have hxAL : x ∈ A \ L := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
      exact (mem_sdiff.mp hxAL).2 (mem_of_mem_erase hmem)
    have hcard := hno13 (S ∪ L' ∪ Bw) hUfree
    rw [card_union_of_disjoint hdis_Bw, card_union_of_disjoint hdis_SL',
      card_erase_of_mem hwL, hScard, hLcard] at hcard
    change Bw.card ≤ 2
    omega
  have hB1_sum : B1.card = ∑ w ∈ L, (B1.filter (fun x => lone w x)).card := by
    have h1 : B1.card = ∑ x ∈ B1, degL x := by
      calc B1.card = ∑ _ ∈ B1, 1 := by simp
        _ = ∑ x ∈ B1, degL x := sum_congr rfl fun x hx => (mem_filter.mp hx).2.symm
    rw [h1]
    simp_rw [degL, card_filter]
    rw [sum_comm]
  have hB1_le6 : B1.card ≤ 6 := by
    rw [hB1_sum]
    calc (∑ w ∈ L, (B1.filter (fun x => lone w x)).card)
        ≤ ∑ _ ∈ L, 2 := sum_le_sum hB1w_le2
      _ = 6 := by simp [hLcard]
  have hAT_sum : B1.card + 2 * Q.card ≤ ∑ w ∈ L, (AT.filter (fun x => lone w x)).card := by
    have hswap : (∑ x ∈ AT, degL x) = ∑ w ∈ L, (AT.filter (fun x => lone w x)).card := by
      simp_rw [degL, card_filter]; rw [sum_comm]
    rw [← hswap]
    have hpt : ∀ x ∈ AT, (if degL x = 1 then 1 else 0) + (if 2 ≤ degL x then 2 else 0) ≤ degL x := by
      intro x hx; have := hAT_pos x hx; split_ifs <;> omega
    have htot := sum_le_sum hpt
    simp only [sum_add_distrib] at htot
    have hB : (∑ x ∈ AT, if degL x = 1 then 1 else 0) = B1.card := by
      rw [← sum_filter]; simp [B1]
    have hQ : (∑ x ∈ AT, if 2 ≤ degL x then 2 else 0) = 2 * Q.card := by
      rw [← sum_filter]; simp [Q, mul_comm]
    omega
  have hAT_le9 : AT.card ≤ 9 := by
    have hsum12 : (∑ w ∈ L, (AT.filter (fun x => lone w x)).card) ≤ 12 := by
      calc (∑ w ∈ L, (AT.filter (fun x => lone w x)).card)
          ≤ ∑ _ ∈ L, 4 := sum_le_sum hNL_le4
        _ = 12 := by simp [hLcard]
    omega
  have hA_le15 : A.card ≤ 15 := by
    have h1 : (A \ L).card = A.card - L.card := card_sdiff_of_subset hLA
    have h2 : AT.card = (A \ L).card - Z0.card := card_sdiff_of_subset (filter_subset _ _)
    have hZ0_le : Z0.card ≤ (A \ L).card := card_le_card (filter_subset _ _)
    have hL_le : L.card ≤ A.card := card_le_card hLA
    omega
  by_contra! hgt
  let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
  let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
  have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
    rw [hsumE]
    have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
        (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
        (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
      intro x _; split_ifs <;> omega
    have htot := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
      rw [← sum_filter]; simp [Z, mul_comm]
    have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
      rw [← sum_filter]; simp [P1]
    rw [hZ, hP1] at htot
    omega
  have hdisZP1 : Disjoint Z P1 :=
    disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hZP1_le_A : Z.card + P1.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisZP1]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  by_cases hZ14 : 14 ≤ Z.card
  · obtain ⟨T, hTZ, hTfree, hT5⟩ :=
      Erdos151.Pack_FullNeighborhood_Threshold13Support_free_five_of_fourteen G hG Z hZ14
    have hTA : T ⊆ A := hTZ.trans (filter_subset _ _)
    have hUfree := Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free
      G hG v S T hS hTfree
      (fun x hx => hsafe x (hTA hx))
      (fun x hx _ _ _ u hu hxu => by
        have h0 := (mem_filter.mp (hTZ hx)).2
        have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
        omega)
    have hle := hno13 (S ∪ T) hUfree
    rw [card_union_of_disjoint (hdisSA.mono_right hTA), hScard, hT5] at hle
    omega
  · have hP1pos : 0 < P1.card := by omega
    obtain ⟨x0, hx0⟩ := card_pos.mp hP1pos
    have hx0notZ : x0 ∉ Z := disjoint_right.mp hdisZP1 hx0
    let W := insert x0 Z
    have hW14 : 14 ≤ W.card := by
      rw [card_insert_of_notMem hx0notZ]
      omega
    have hWA : W ⊆ A := insert_subset ((filter_subset _ _) hx0) (filter_subset _ _)
    obtain ⟨T, hTW, hTfree, hT5⟩ :=
      Erdos151.Pack_FullNeighborhood_Threshold13Support_free_five_of_fourteen G hG W hW14
    have hTA : T ⊆ A := hTW.trans hWA
    have hUfree := Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free
      G hG v S T hS hTfree
      (fun x hx => hsafe x (hTA hx))
      (fun x hx y hy hxy u hu hxu hyu => by
        rcases mem_insert.mp (hTW hx) with rfl | hxZ
        · rcases mem_insert.mp (hTW hy) with rfl | hyZ
          · exact G.irrefl hxy
          · have h0 := (mem_filter.mp hyZ).2
            have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
            omega
        · have h0 := (mem_filter.mp hxZ).2
          have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
          omega)
    have hle := hno13 (S ∪ T) hUfree
    rw [card_union_of_disjoint (hdisSA.mono_right hTA), hScard, hT5] at hle
    omega

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
private lemma order63_nonfull_false
    (G C : SimpleGraph (Fin 63)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno13 : ∀ U : Finset (Fin 63),
      (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hCedge : ∃ u v, C.Adj u v)
    (hCdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
    (hCdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hCbad : ¬ ∃ c : Sym2 (Fin 63) → Bool, ∀ t : Finset (Fin 63), C.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false))
    (hCdel : ∀ e ∈ C.edgeSet, ∃ c : Sym2 (Fin 63) → Bool,
      ∀ t : Finset (Fin 63), (C.deleteEdges {e}).IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false))
    (hnofull : ∀ v, 0 < C.degree v → G.degree v < 12) : False := by
  classical
  have hCtri := core_edge_in_triangle C hCbad hCdel
  let Vc := univ.filter (fun v : Fin 63 => 0 < C.degree v)
  have hVcne : Vc.Nonempty := by
    obtain ⟨u, v, huv⟩ := hCedge
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, (C.degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩⟩⟩
  let loneDeg (u : Fin 63) :=
    (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card
  let A (v : Fin 63) := (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
    G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
    ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
  let Uval (c l : ℕ) : ℕ :=
    if c = 8 then (if l = 3 then 27 else 32)
    else if c = 9 then 19
    else if c = 10 then 11
    else 4
  have hcl_le_g : ∀ v : Fin 63, C.degree v + loneDeg v ≤ G.degree v := by
    intro v
    have hdis : Disjoint (C.neighborFinset v)
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) := by
      refine disjoint_left.mpr fun w hwC hwL => ?_
      obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
      exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
    have hsub : C.neighborFinset v ∪
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) ⊆ G.neighborFinset v := by
      intro w hw
      apply (G.mem_neighborFinset v w).mpr
      rcases mem_union.mp hw with h1 | h2
      · exact hCG ((C.mem_neighborFinset v w).mp h1)
      · exact (mem_filter.mp h2).2.1
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdis, C.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree] at hle
    exact hle
  have hUbound : ∀ v ∈ Vc,
      2 * (A v).card ≤ (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
        Uval (C.degree v) (loneDeg v) := by
    intro v hvVc
    have hvpos : 0 < C.degree v := (mem_filter.mp hvVc).2
    have hcv8 : 8 ≤ C.degree v := hCdeg v hvpos
    have hgv11 : G.degree v < 12 := hnofull v hvpos
    have hcv11 : C.degree v ≤ 11 := by
      have := C.degree_le_of_le (v := v) hCG
      omega
    let S := C.neighborFinset v
    let L := univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w
    have hSv : ∀ u ∈ S, G.Adj v u := fun u hu => hCG ((C.mem_neighborFinset v u).mp hu)
    have hdis : Disjoint S (A v) := disjoint_left.mpr fun u hu hAv =>
      (mem_compl.mp (mem_filter.mp hAv).1) (mem_insert_of_mem hu)
    have hsafe : ∀ x ∈ A v, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := fun x hx => (mem_filter.mp hx).2
    have hdisSL : Disjoint S L := disjoint_left.mpr fun w hwC hwL => by
      obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
      exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
    have hLA : L ⊆ A v := by
      intro w hw
      have hlw := (mem_filter.mp hw).2
      have hnw : ∀ u ∈ S, ¬ G.Adj w u := fun u hu hwu =>
        hlw.2 ⟨u, (hSv u hu).symm, hwu.symm⟩
      refine mem_filter.mpr ⟨mem_compl.mpr ?_, fun a ha _ _ _ _ => (hnw a ha.1 ha.2).elim,
        fun a ha hwa => (hnw a ha hwa).elim⟩
      intro hmem
      rcases mem_insert.mp hmem with rfl | hS
      · exact G.irrefl hlw.1
      · exact (disjoint_left.mp hdisSL hS) hw
    have hpartCap : ∀ u ∈ S, ((A v).filter (G.Adj u)).card ≤ 10 := by
      intro u hu
      have huvC : C.Adj v u := (C.mem_neighborFinset v u).mp hu
      obtain ⟨w, hwu, hwv⟩ := hCtri u v huvC.symm
      have hwS : w ∈ S := (C.mem_neighborFinset v w).mpr hwv.symm
      have hvw : v ≠ w := hwv.ne.symm
      have hvA : v ∉ (A v).filter (G.Adj u) := fun h =>
        (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_self v S)
      have hwA : w ∉ (A v).filter (G.Adj u) := fun h =>
        (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_of_mem hwS)
      have hsub : insert v (insert w ((A v).filter (G.Adj u))) ⊆ G.neighborFinset u := by
        intro x hx
        apply (G.mem_neighborFinset u x).mpr
        rcases mem_insert.mp hx with rfl | hx
        · exact hCG huvC.symm
        · rcases mem_insert.mp hx with rfl | hx
          · exact hCG hwu.symm
          · exact (mem_filter.mp hx).2
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hvw, hvA]), card_insert_of_notMem hwA,
        G.card_neighborFinset_eq_degree] at hle
      have := hdeg12 u
      omega
    have hpc := Erdos151.Pack_FullNeighborhood_Threshold13Support_partition_compatible_U34_cap10
      G hG v S (A v) hSv hdis hsafe hpartCap
    have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
    have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 := by omega
    rcases hcases with h8 | h9 | h10 | h11
    · by_cases hl3 : loneDeg v = 3
      · simp only [Uval, h8, hl3, ↓reduceIte]
        exact U_eight_three_le_27 G hG hno13 v S L (A v)
          hSv (fun w hw => (mem_filter.mp hw).2) hdisSL (by omega) hl3 hLA hdis hsafe
      · simp only [Uval, h8, hl3, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUf, hUc⟩ :=
          Erdos151.Pack_FullNeighborhood_Threshold13Support_partition_compatible_U5_32
            G hG v S (A v) hSv hdis hsafe hpartCap hgt
        have := hno13 U hUf
        omega
    · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, ↓reduceIte]
      by_contra! hgt
      obtain ⟨U, hUf, hUc⟩ := hpc.2 hgt
      have := hno13 U hUf
      omega
    · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte]
      by_contra! hgt
      obtain ⟨U, hUf, hUc⟩ := hpc.1 hgt
      have := hno13 U hUf
      omega
    · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
        show (11 : ℕ) ≠ 10 by omega, ↓reduceIte]
      by_contra! hgt
      obtain ⟨U, hUf, hUc⟩ :=
        Erdos151.Pack_FullNeighborhood_Threshold13Support_extend_two_of_gt_four
          G hG v S (A v) hSv hdis hsafe hgt
      have := hno13 U hUf
      omega
  have havg := Erdos151.Pack_FullNeighborhood_Threshold13Support_core_averaged_outsider_with_slack
    G C hCG hCdens Vc rfl loneDeg (fun _ => rfl) A (fun _ => rfl)
  have hsumU : (∑ v ∈ Vc, 2 * (A v).card) ≤
      ∑ v ∈ Vc, ((∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
        Uval (C.degree v) (loneDeg v)) :=
    sum_le_sum hUbound
  have hstrict : ∀ v ∈ Vc,
      Uval (C.degree v) (loneDeg v) + 2 + C.degree v * (G.degree v + loneDeg v) <
        2 * 63 + 2 * C.degree v := by
    intro v hv
    have hc8 := hCdeg v (mem_filter.mp hv).2
    have hg11 := hnofull v (mem_filter.mp hv).2
    have hcl := hcl_le_g v
    have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 := by omega
    rcases hcases with h8 | h9 | h10 | h11
    · simp only [Uval, h8, ↓reduceIte]; split_ifs <;> omega
    · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, ↓reduceIte]; omega
    · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte]; omega
    · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
        show (11 : ℕ) ≠ 10 by omega, ↓reduceIte]; omega
  have hs := Finset.sum_lt_sum_of_nonempty hVcne hstrict
  simp only [sum_add_distrib] at havg hsumU hs
  omega

/-- The unrestricted H(n)=13 assertion at orders 61 and 62. -/
def H1 : Prop :=
  ∀ n, 61 ≤ n → n < 63 → Erdos151.H n = 13 →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ n - Erdos151.H n

/-- A critical core at order 63 cannot contain an active full vertex. -/
def H2 : Prop :=
  let Good (Q : SimpleGraph (Fin 63)) (c : Sym2 (Fin 63) → Bool) : Prop :=
    ∀ t : Finset (Fin 63), Q.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
  ∀ G C : SimpleGraph (Fin 63), G.CliqueFree 4 → C ≤ G →
    (∀ U : Finset (Fin 63),
      (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12) →
    (∀ v, G.degree v ≤ 12) →
    (∀ v, 0 < C.degree v → 8 ≤ C.degree v) →
    (¬ ∃ c, Good C c) →
    (∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c) →
    ∀ v, G.degree v = 12 → 0 < C.degree v → False

theorem main : H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1.H1 := by
  classical
  intro hsmall hfull n hn61 hn64 hH G hG
  by_cases hn63 : n < 63
  · exact hsmall n hn61 hn63 hH G hG
  have hn : n = 63 := by omega
  subst n
  by_cases hdeg : ∀ v, G.degree v ≤ 12
  · let Good (Q : SimpleGraph (Fin 63)) (c : Sym2 (Fin 63) → Bool) : Prop :=
      ∀ t : Finset (Fin 63), Q.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
    by_cases hcol : ∃ c, Good G c
    · obtain ⟨c, hc⟩ := hcol
      exact Erdos151.Pack_FullNeighborhood_Threshold13Support_bound_of_good_coloring G c hc
    by_cases hfree : ∃ U : Finset (Fin 63),
        (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ 13 ≤ U.card
    · obtain ⟨U, hU, hcard⟩ := hfree
      simpa [hH] using
        Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G U hcard hU
    have hno : ∀ U : Finset (Fin 63),
        (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12 := by
      intro U hU
      by_contra! hcard
      exact hfree ⟨U, hU, hcard⟩
    obtain ⟨C, hCG, hCedge, _, _, hCdens, hCdeg, hCbad, hCdel⟩ :=
      Erdos151.Pack_FullNeighborhood_Threshold13Support_core_with_two_triangles
        Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 G hG hcol
    exfalso
    by_cases hall : ∀ v, 0 < C.degree v → G.degree v < 12
    · exact order63_nonfull_false G C hG hCG hno hdeg hCedge hCdens hCdeg hCbad hCdel hall
    · push Not at hall
      obtain ⟨v, hvpos, hvfull⟩ := hall
      have hv12 : G.degree v = 12 := by have := hdeg v; omega
      exact hfull G C hG hCG hno hdeg hCdeg hCbad hCdel v hv12 hvpos
  · push Not at hdeg
    obtain ⟨v, hv⟩ := hdeg
    have hcard : 13 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]
      omega
    simpa [hH] using
      Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G
        (G.neighborFinset v) hcard
        (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset
          (fun u hu => (G.mem_neighborFinset v u).mp hu))

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1
