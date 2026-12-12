import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
# Elimination of Orders `n = 17` and `n = 18` for 4-Regular Girth-5 Graphs via Explicit `C_8`

We strengthen `OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1.H1` (4-regular triangle-free `C_4`-free
graphs containing a 5-cycle on `17 ≤ |W|` vertices) by proving unconditionally that every
4-regular triangle-free `C_4`-free graph on `|W| = 17` or `|W| = 18` vertices contains an explicit
8-cycle `cycleGraph 8 ⊑ H` (pure combinatorial 2-ball proofs, zero brute force), pushing the order
lower bound to the exact Robertson `(4, 5)`-cage threshold `19 ≤ Fintype.card W`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1_H1_R1

open SimpleGraph Finset

section Helpers

variable {W : Type} (H : SimpleGraph W)

private lemma cycle8_of_eight (v0 v1 v2 v3 v4 v5 v6 v7 : W)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h05 : v0 ≠ v5) (h06 : v0 ≠ v6) (h07 : v0 ≠ v7)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h16 : v1 ≠ v6) (h17 : v1 ≠ v7)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6) (h27 : v2 ≠ v7)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6) (h37 : v3 ≠ v7)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h47 : v4 ≠ v7)
    (h56 : v5 ≠ v6) (h57 : v5 ≠ v7) (h67 : v6 ≠ v7)
    (e01 : H.Adj v0 v1) (e12 : H.Adj v1 v2) (e23 : H.Adj v2 v3) (e34 : H.Adj v3 v4)
    (e45 : H.Adj v4 v5) (e56 : H.Adj v5 v6) (e67 : H.Adj v6 v7) (e70 : H.Adj v7 v0) :
    cycleGraph 8 ⊑ H := by
  apply OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2.copy_of_periodic H 8 (by omega)
    (fun n =>
      match n % 8 with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
      | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7)
  · intro n; simp only [Nat.add_mod_right]
  · intro n
    have hen : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    have hm : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
              n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
    rcases hm with h | h | h | h | h | h | h | h <;> simp [hen, h, e01, e12, e23, e34, e45, e56, e67, e70]
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> simp at hij ⊢ <;> simp_all [eq_comm]

private lemma card_four_fin {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 4) :
    ∃ u : Fin 4 → α, Function.Injective u ∧ s = Finset.univ.image u := by
  let e : ↥s ≃ Fin 4 := Finset.equivFinOfCardEq hs
  refine ⟨fun i => (e.symm i).val, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
    · rintro ⟨i, rfl⟩; exact (e.symm i).property

variable [Fintype W] [DecidableRel H.Adj]

-- Shared Fin 4 exact 2-ball decomposition at any vertex v of a 4-regular triangle-free C4-free graph
private lemma ball2_fin4 [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (v : W) :
    ∃ u : Fin 4 → W, Function.Injective u ∧ H.neighborFinset v = Finset.univ.image u ∧
      (∀ i, ((H.neighborFinset (u i)).erase v).card = 3) ∧
      (∀ i, Disjoint (insert v (H.neighborFinset v)) ((H.neighborFinset (u i)).erase v)) ∧
      (∀ i j, i ≠ j → Disjoint ((H.neighborFinset (u i)).erase v) ((H.neighborFinset (u j)).erase v)) ∧
      ((insert v (H.neighborFinset v)) ∪ Finset.univ.biUnion (fun i => (H.neighborFinset (u i)).erase v)).card = 17 := by
  have hNv4 : (H.neighborFinset v).card = 4 := by rw [card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨u, hu_inj, hNv⟩ := card_four_fin hNv4
  have hvu : ∀ i, H.Adj v (u i) := fun i =>
    (H.mem_neighborFinset v (u i)).mp (by rw [hNv]; exact Finset.mem_image_of_mem u (Finset.mem_univ i))
  have hUc : ∀ i, ((H.neighborFinset (u i)).erase v).card = 3 := fun i => by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset (u i) v).mpr (hvu i).symm),
        card_neighborFinset_eq_degree, hdeg (u i)]
  have hB0U : ∀ i, Disjoint (insert v (H.neighborFinset v)) ((H.neighborFinset (u i)).erase v) := by
    intro i
    refine Finset.disjoint_left.mpr fun x hxB hxU => ?_
    have hxv : x ≠ v := Finset.ne_of_mem_erase hxU
    have hux : H.Adj (u i) x := (H.mem_neighborFinset (u i) x).mp (Finset.mem_of_mem_erase hxU)
    rcases Finset.mem_insert.mp hxB with rfl | hxN
    · exact hxv rfl
    · exact htf v (u i) x (hvu i) hux ((H.mem_neighborFinset v x).mp hxN).symm
  have hUij : ∀ i j, i ≠ j → Disjoint ((H.neighborFinset (u i)).erase v) ((H.neighborFinset (u j)).erase v) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
    have hxv : x ≠ v := Finset.ne_of_mem_erase hxi
    have h1 : H.Adj (u i) x := (H.mem_neighborFinset (u i) x).mp (Finset.mem_of_mem_erase hxi)
    have h2 : H.Adj (u j) x := (H.mem_neighborFinset (u j) x).mp (Finset.mem_of_mem_erase hxj)
    rcases hsq v (u i) x (u j) (hvu i) h1 h2.symm (hvu j).symm with h | h
    · exact hxv h.symm
    · exact hij (hu_inj h)
  have hB0c : (insert v (H.neighborFinset v)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]), hNv4]
  have hB0_bi : Disjoint (insert v (H.neighborFinset v))
      (Finset.univ.biUnion (fun i => (H.neighborFinset (u i)).erase v)) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _; exact hB0U i
  have hbi_card : (Finset.univ.biUnion (fun i => (H.neighborFinset (u i)).erase v)).card = 12 := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hUij i j hij)]
    rw [Finset.sum_congr rfl (fun i _ => hUc i), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rfl
  refine ⟨u, hu_inj, hNv, hUc, hB0U, hUij, ?_⟩
  rw [Finset.card_union_of_disjoint hB0_bi, hB0c, hbi_card]

-- Clean version using Disjoint B0 (U i) directly
private lemma u_nbr_le_one_other [DecidableEq W]
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {v : W} {u : Fin 4 → W}
    (hNv : H.neighborFinset v = Finset.univ.image u)
    (hB0U : ∀ k, Disjoint (insert v (H.neighborFinset v)) ((H.neighborFinset (u k)).erase v))
    {i j : Fin 4} {x : W} (hx : x ∈ (H.neighborFinset (u i)).erase v) :
    ((H.neighborFinset x) ∩ (H.neighborFinset (u j)).erase v).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun w1 hw1 w2 hw2 => ?_
  rw [Finset.mem_inter] at hw1 hw2
  have e1 : H.Adj x w1 := (H.mem_neighborFinset x w1).mp hw1.1
  have e2 : H.Adj x w2 := (H.mem_neighborFinset x w2).mp hw2.1
  have f1 : H.Adj (u j) w1 := (H.mem_neighborFinset (u j) w1).mp (Finset.mem_of_mem_erase hw1.2)
  have f2 : H.Adj (u j) w2 := (H.mem_neighborFinset (u j) w2).mp (Finset.mem_of_mem_erase hw2.2)
  rcases hsq x w1 (u j) w2 e1 f1.symm f2 e2.symm with h | h
  · exfalso
    have hujB : u j ∈ insert v (H.neighborFinset v) :=
      Finset.mem_insert_of_mem (by rw [hNv]; exact Finset.mem_image_of_mem u (Finset.mem_univ j))
    exact Finset.disjoint_left.mp (hB0U i) hujB (h ▸ hx)
  · exact h

-- Unconditional Theorem 1: Every 4-regular triangle-free C4-free graph on n = 17 contains C8
private lemma cycle8_of_card_17 [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (h17 : Fintype.card W = 17) : cycleGraph 8 ⊑ H := by
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  obtain ⟨u, hu_inj, hNv, hUc, hB0U, hUij, hB2c⟩ := ball2_fin4 H hdeg hsq htf v
  let B0 := insert v (H.neighborFinset v)
  let U : Fin 4 → Finset W := fun i => (H.neighborFinset (u i)).erase v
  let B2 := B0 ∪ Finset.univ.biUnion U
  have hB2_univ : B2 = Finset.univ :=
    Finset.eq_univ_of_card B2 (by rw [hB2c, h17])
  have hvu : ∀ k, H.Adj v (u k) := fun k =>
    (H.mem_neighborFinset v (u k)).mp (by rw [hNv]; exact Finset.mem_image_of_mem u (Finset.mem_univ k))
  -- Every x ∈ U i has a neighbor in EVERY U j (j ≠ i)!
  have hcross : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ U i, ∃ y ∈ U j, H.Adj x y := by
    intro i j hij x hx
    have hux : H.Adj (u i) x := (H.mem_neighborFinset (u i) x).mp (Finset.mem_of_mem_erase hx)
    have hN3 : ((H.neighborFinset x).erase (u i)).card = 3 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset x (u i)).mpr hux.symm),
          card_neighborFinset_eq_degree, hdeg x]
    have hsub : (H.neighborFinset x).erase (u i) ⊆ (Finset.univ.erase i).biUnion U := by
      intro w hw
      have hwB2 : w ∈ B2 := by rw [hB2_univ]; exact Finset.mem_univ w
      rcases Finset.mem_union.mp hwB2 with hwB0 | hwBi
      · exfalso
        have hwu : w ≠ u i := Finset.ne_of_mem_erase hw
        have hxw : H.Adj x w := (H.mem_neighborFinset x w).mp (Finset.mem_of_mem_erase hw)
        rcases Finset.mem_insert.mp hwB0 with hwv | hwN
        · rw [hwv] at hxw; exact htf v (u i) x (hvu i) hux hxw
        · rw [hNv] at hwN
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hwN
          have hki : k ≠ i := fun e => hwu (by rw [e])
          exact Finset.disjoint_left.mp (hUij i k hki.symm) hx
            (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, (H.mem_neighborFinset (u k) x).mpr hxw.symm⟩)
      · obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp hwBi
        have hki : k ≠ i := by
          intro rfl
          have hxw : H.Adj x w := (H.mem_neighborFinset x w).mp (Finset.mem_of_mem_erase hw)
          have huw : H.Adj (u k) w := (H.mem_neighborFinset (u k) w).mp (Finset.mem_of_mem_erase hwk)
          exact htf (u k) x w hux hxw huw.symm
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, hwk⟩
    have hsum : ∑ k ∈ Finset.univ.erase i, (((H.neighborFinset x).erase (u i)) ∩ U k).card = 3 := by
      have hbi : ((H.neighborFinset x).erase (u i)) =
          (Finset.univ.erase i).biUnion (fun k => ((H.neighborFinset x).erase (u i)) ∩ U k) := by
        ext w; simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · intro hw
          obtain ⟨k, hk, hwk⟩ := Finset.mem_biUnion.mp (hsub hw)
          exact ⟨k, hk, hw, hwk⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      have hpw : ((Finset.univ.erase i : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
          (fun k => ((H.neighborFinset x).erase (u i)) ∩ U k) := fun a _ b _ hab =>
        (hUij a b hab).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_biUnion hpw, ← hbi, hN3]
    have hle1 : ∀ k ∈ Finset.univ.erase i, (((H.neighborFinset x).erase (u i)) ∩ U k).card ≤ 1 := fun k _ =>
      (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset _ _))).trans
        (u_nbr_le_one_other H hsq hNv hB0U hx)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (((H.neighborFinset x).erase (u i)) ∩ U k).card ≤ 2 := by
      calc _ ≤ ∑ _k ∈ (Finset.univ.erase i).erase j, 1 := Finset.sum_le_sum (fun k hk => hle1 k (Finset.mem_of_mem_erase hk))
        _ = ((Finset.univ.erase i).erase j).card := by simp
        _ = 2 := by rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hsplit := Finset.add_sum_erase (Finset.univ.erase i) (fun k => (((H.neighborFinset x).erase (u i)) ∩ U k).card) hj_mem
    have hpos : 0 < (((H.neighborFinset x).erase (u i)) ∩ U j).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter] at hy
    exact ⟨y, hy.2, (H.mem_neighborFinset x y).mp (Finset.mem_of_mem_erase hy.1)⟩
  -- Pick x0 ∈ U 0, y1 ∈ U 1 and y2 ∈ U 2 adjacent to x0, and z2 ∈ U 2 adjacent to y1
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hUc 0]; omega : 0 < (U 0).card)
  obtain ⟨y1, hy1, exy1⟩ := hcross 0 1 (by decide) x0 hx0
  obtain ⟨y2, hy2, exy2⟩ := hcross 0 2 (by decide) x0 hx0
  obtain ⟨z2, hz2, ey1z2⟩ := hcross 1 2 (by decide) y1 hy1
  have hy2z2 : y2 ≠ z2 := fun e => htf x0 y1 y2 exy1 (e ▸ ey1z2) exy2.symm
  -- Explicit 8-cycle: v - u 0 - x0 - y2 - u 2 - z2 - y1 - u 1 - v
  have hvB : v ∈ B0 := Finset.mem_insert_self v _
  have huB : ∀ k, u k ∈ B0 := fun k => Finset.mem_insert_of_mem (by rw [hNv]; exact Finset.mem_image_of_mem u (Finset.mem_univ k))
  have hne_BU : ∀ {a b k}, a ∈ B0 → b ∈ U k → a ≠ b := fun {a b k} ha hb e =>
    Finset.disjoint_left.mp (hB0U k) ha (e ▸ hb)
  have hne_UU : ∀ {a b i j}, i ≠ j → a ∈ U i → b ∈ U j → a ≠ b := fun {a b i j} hij ha hb e =>
    Finset.disjoint_left.mp (hUij i j hij) ha (e ▸ hb)
  exact cycle8_of_eight H v (u 0) x0 y2 (u 2) z2 y1 (u 1)
    (H.ne_of_adj (hvu 0)) (hne_BU hvB hx0) (hne_BU hvB hy2) (H.ne_of_adj (hvu 2))
    (hne_BU hvB hz2) (hne_BU hvB hy1) (H.ne_of_adj (hvu 1))
    (hne_BU (huB 0) hx0) (hne_BU (huB 0) hy2) (fun e => by have := hu_inj e; omega)
    (hne_BU (huB 0) hz2) (hne_BU (huB 0) hy1) (fun e => by have := hu_inj e; omega)
    (hne_UU (by decide) hx0 hy2) (hne_BU (huB 2) hx0).symm
    (hne_UU (by decide) hx0 hz2) (hne_UU (by decide) hx0 hy1) (hne_BU (huB 1) hx0).symm
    (hne_BU (huB 2) hy2).symm hy2z2 (hne_UU (by decide) hy2 hy1) (hne_BU (huB 1) hy2).symm
    (hne_BU (huB 2) hz2) (hne_BU (huB 2) hy1) (fun e => by have := hu_inj e; omega)
    (hne_UU (by decide) hz2 hy1) (hne_BU (huB 1) hz2).symm
    (hne_BU (huB 1) hy1).symm
    (hvu 0) ((H.mem_neighborFinset (u 0) x0).mp (Finset.mem_of_mem_erase hx0))
    exy2 ((H.mem_neighborFinset (u 2) y2).mp (Finset.mem_of_mem_erase hy2)).symm
    ((H.mem_neighborFinset (u 2) z2).mp (Finset.mem_of_mem_erase hz2))
    ey1z2.symm ((H.mem_neighborFinset (u 1) y1).mp (Finset.mem_of_mem_erase hy1)).symm
    (hvu 1).symm

-- Unconditional Theorem 2: Every 4-regular triangle-free C4-free graph on n = 18 contains C8
private lemma cycle8_of_card_18 [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (h18 : Fintype.card W = 18) : cycleGraph 8 ⊑ H := by
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  obtain ⟨u, hu_inj, hNv, hUc, hB0U, hUij, hB2c⟩ := ball2_fin4 H hdeg hsq htf v
  let B0 := insert v (H.neighborFinset v)
  let U : Fin 4 → Finset W := fun i => (H.neighborFinset (u i)).erase v
  let B2 := B0 ∪ Finset.univ.biUnion U
  have hvu : ∀ k, H.Adj v (u k) := fun k =>
    (H.mem_neighborFinset v (u k)).mp (by rw [hNv]; exact Finset.mem_image_of_mem u (Finset.mem_univ k))
  -- Exact single distance-3 vertex r ∈ univ \ B2
  have hR_card : (Finset.univ \ B2).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h18, hB2c]
  obtain ⟨r, hR_eq⟩ := Finset.card_eq_one.mp hR_card
  have hr_notB2 : r ∉ B2 := by
    have : r ∈ Finset.univ \ B2 := by rw [hR_eq]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hW_eq : ∀ w : W, w = r ∨ w ∈ B0 ∨ ∃ k : Fin 4, w ∈ U k := by
    intro w
    by_cases hw : w ∈ B2
    · right
      rcases Finset.mem_union.mp hw with hwB | hwBi
      · exact Or.inl hwB
      · obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp hwBi
        exact Or.inr ⟨k, hwk⟩
    · left
      have : w ∈ Finset.univ \ B2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      rw [hR_eq, Finset.mem_singleton] at this; exact this
  -- Every neighbor of r lies in biUnion U, and at most 1 in each U i -> exactly 1 r_i ∈ U i!
  have hr_sub : H.neighborFinset r ⊆ Finset.univ.biUnion U := by
    intro w hw
    have hrw : H.Adj r w := (H.mem_neighborFinset r w).mp hw
    rcases hW_eq w with rfl | hwB | ⟨k, hwk⟩
    · exact (H.ne_of_adj hrw rfl).elim
    · exfalso
      rcases Finset.mem_insert.mp hwB with hwv | hwN
      · rw [hwv] at hrw
        exact hr_notB2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((H.mem_neighborFinset v r).mpr hrw.symm)))
      · rw [hNv] at hwN
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hwN
        have hrv : r ≠ v := fun e => hr_notB2 (Finset.mem_union_left _ (e ▸ Finset.mem_insert_self v _))
        exact hr_notB2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_univ k, Finset.mem_erase.mpr ⟨hrv, (H.mem_neighborFinset (u k) r).mpr hrw.symm⟩⟩))
    · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hwk⟩
  have hr_le1 : ∀ i : Fin 4, ((H.neighborFinset r) ∩ U i).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.mpr fun w1 hw1 w2 hw2 => ?_
    rw [Finset.mem_inter] at hw1 hw2
    have e1 : H.Adj r w1 := (H.mem_neighborFinset r w1).mp hw1.1
    have e2 : H.Adj r w2 := (H.mem_neighborFinset r w2).mp hw2.1
    have f1 : H.Adj (u i) w1 := (H.mem_neighborFinset (u i) w1).mp (Finset.mem_of_mem_erase hw1.2)
    have f2 : H.Adj (u i) w2 := (H.mem_neighborFinset (u i) w2).mp (Finset.mem_of_mem_erase hw2.2)
    rcases hsq r w1 (u i) w2 e1 f1.symm f2 e2.symm with h | h
    · exfalso
      exact hr_notB2 (Finset.mem_union_left _ (h ▸ Finset.mem_insert_of_mem
        (by rw [hNv]; exact Finset.mem_image_of_mem u (Finset.mem_univ i))))
    · exact h
  have hr_sum : ∑ i : Fin 4, ((H.neighborFinset r) ∩ U i).card = 4 := by
    have hbi : H.neighborFinset r = Finset.univ.biUnion (fun i => (H.neighborFinset r) ∩ U i) := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · intro hw; obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (hr_sub hw); exact ⟨i, hw, hwi⟩
      · rintro ⟨_, hw, _⟩; exact hw
    have hpw : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fun i => (H.neighborFinset r) ∩ U i) :=
      fun a _ b _ hab => (hUij a b hab).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hpw, ← hbi, card_neighborFinset_eq_degree, hdeg r]
  have hr_ex : ∀ i : Fin 4, ∃ w ∈ U i, H.Adj r w := by
    intro i
    have hrest : ∑ k ∈ Finset.univ.erase i, ((H.neighborFinset r) ∩ U k).card ≤ 3 := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum (fun k _ => hr_le1 k)
        _ = (Finset.univ.erase i).card := by simp
        _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => ((H.neighborFinset r) ∩ U k).card) (Finset.mem_univ i)
    have hpos : 0 < ((H.neighborFinset r) ∩ U i).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter] at hw
    exact ⟨w, hw.2, (H.mem_neighborFinset r w).mp hw.1⟩
  let ri : Fin 4 → W := fun i => Classical.choose (hr_ex i)
  have hri_U : ∀ i, ri i ∈ U i := fun i => (Classical.choose_spec (hr_ex i)).1
  have hri_adj : ∀ i, H.Adj r (ri i) := fun i => (Classical.choose_spec (hr_ex i)).2
  -- For each i, N'(ri i) = ((H.neighborFinset (ri i)).erase (u i)).erase r has card 2 and lies in biUnion_{j ≠ i} U j
  let N' : Fin 4 → Finset W := fun i => ((H.neighborFinset (ri i)).erase (u i)).erase r
  have hN'_card : ∀ i, (N' i).card = 2 := by
    intro i
    have hu_ri : H.Adj (u i) (ri i) := (H.mem_neighborFinset (u i) (ri i)).mp (Finset.mem_of_mem_erase (hri_U i))
    have hr_ne_u : r ≠ u i := fun e => hr_notB2 (Finset.mem_union_left _ (e ▸ Finset.mem_insert_of_mem
      (by rw [hNv]; exact Finset.mem_image_of_mem u (Finset.mem_univ i))))
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr_ne_u, (H.mem_neighborFinset (ri i) r).mpr (hri_adj i).symm⟩),
        Finset.card_erase_of_mem ((H.mem_neighborFinset (ri i) (u i)).mpr hu_ri.symm),
        card_neighborFinset_eq_degree, hdeg (ri i)]
  have hN'_sub : ∀ i, N' i ⊆ Finset.univ.biUnion U := by
    intro i w hw
    have hwr : w ≠ r := Finset.ne_of_mem_erase hw
    have hwu : w ≠ u i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
    have hrw : H.Adj (ri i) w := (H.mem_neighborFinset (ri i) w).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
    have hu_ri : H.Adj (u i) (ri i) := (H.mem_neighborFinset (u i) (ri i)).mp (Finset.mem_of_mem_erase (hri_U i))
    rcases hW_eq w with rfl | hwB | ⟨k, hwk⟩
    · exact (hwr rfl).elim
    · exfalso
      rcases Finset.mem_insert.mp hwB with hwv | hwN
      · rw [hwv] at hrw; exact htf v (u i) (ri i) (hvu i) hu_ri hrw
      · rw [hNv] at hwN
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hwN
        have hki : k ≠ i := fun e => hwu (by rw [e])
        exact Finset.disjoint_left.mp (hUij i k hki.symm) (hri_U i)
          (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (hri_U i), (H.mem_neighborFinset (u k) (ri i)).mpr hrw.symm⟩)
    · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hwk⟩
  have hN'_self : ∀ i, (N' i ∩ U i).card = 0 := by
    intro i
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [Finset.mem_inter] at hw
    have hrw : H.Adj (ri i) w := (H.mem_neighborFinset (ri i) w).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw.1))
    have hu_ri : H.Adj (u i) (ri i) := (H.mem_neighborFinset (u i) (ri i)).mp (Finset.mem_of_mem_erase (hri_U i))
    have hu_w : H.Adj (u i) w := (H.mem_neighborFinset (u i) w).mp (Finset.mem_of_mem_erase hw.2)
    exact htf (u i) (ri i) w hu_ri hrw hu_w.symm
  have hN'_le1 : ∀ i j, (N' i ∩ U j).card ≤ 1 := fun i j =>
    (Finset.card_le_card (Finset.inter_subset_inter_right
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))).trans
      (u_nbr_le_one_other H hsq hNv hB0U (hri_U i))
  have hrow_sum : ∀ i : Fin 4, ∑ j : Fin 4, (N' i ∩ U j).card = 2 := by
    intro i
    have hbi : N' i = Finset.univ.biUnion (fun j => N' i ∩ U j) := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · intro hw; obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp (hN'_sub i hw); exact ⟨j, hw, hwj⟩
      · rintro ⟨_, hw, _⟩; exact hw
    have hpw : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fun j => N' i ∩ U j) :=
      fun a _ b _ hab => (hUij a b hab).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hpw, ← hbi, hN'_card i]
  -- Swap sums: ∑ j, ∑ i, (N' i ∩ U j).card = 8, so some j has column sum >= 2!
  have htot : ∑ j : Fin 4, ∑ i : Fin 4, (N' i ∩ U j).card = 8 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hrow_sum i), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
    rfl
  have hex_j : ∃ j : Fin 4, 2 ≤ ∑ i : Fin 4, (N' i ∩ U j).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ j : Fin 4, ∑ i : Fin 4, (N' i ∩ U j).card ≤ ∑ _j : Fin 4, 1 :=
      Finset.sum_le_sum (fun j _ => by have := hall j; omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨j, hj2⟩ := hex_j
  -- Extract two distinct i ≠ k (both ≠ j) with (N' i ∩ U j).Nonempty and (N' k ∩ U j).Nonempty
  let S := Finset.univ.filter (fun i : Fin 4 => 0 < (N' i ∩ U j).card)
  have hS_ge2 : 2 ≤ S.card := by
    have h1 : ∑ i : Fin 4, (N' i ∩ U j).card ≤ S.card := by
      calc ∑ i : Fin 4, (N' i ∩ U j).card
          = ∑ i ∈ S, (N' i ∩ U j).card := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            intro i _ hiS
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hiS
            exact hiS
        _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum (fun i _ => hN'_le1 i j)
        _ = S.card := by simp
    omega
  obtain ⟨i, hiS, k, hkS, hik⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hi_pos : 0 < (N' i ∩ U j).card := (Finset.mem_filter.mp hiS).2
  have hk_pos : 0 < (N' k ∩ U j).card := (Finset.mem_filter.mp hkS).2
  have hij : i ≠ j := fun e => by rw [e, hN'_self j] at hi_pos; omega
  have hkj : k ≠ j := fun e => by rw [e, hN'_self j] at hk_pos; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hi_pos
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hk_pos
  rw [Finset.mem_inter] at ha hb
  have e_ria : H.Adj (ri i) a := (H.mem_neighborFinset (ri i) a).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha.1))
  have e_rkb : H.Adj (ri k) b := (H.mem_neighborFinset (ri k) b).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb.1))
  -- a ≠ b by C4-freeness on r - ri i - a - ri k - r!
  have hab : a ≠ b := by
    intro rfl
    rcases hsq r (ri i) a (ri k) (hri_adj i) e_ria e_rkb.symm (hri_adj k).symm with h | h
    · exact hr_notB2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h ▸ ha.2⟩))
    · exact Finset.disjoint_left.mp (hUij i k hik) (hri_U i) (h ▸ hri_U k)
  -- Explicit 8-cycle: v - u i - ri i - a - u j - b - ri k - u k - v!
  have hvB : v ∈ B0 := Finset.mem_insert_self v _
  have huB : ∀ t, u t ∈ B0 := fun t => Finset.mem_insert_of_mem (by rw [hNv]; exact Finset.mem_image_of_mem u (Finset.mem_univ t))
  have hne_BU : ∀ {x y t}, x ∈ B0 → y ∈ U t → x ≠ y := fun {x y t} hx hy e =>
    Finset.disjoint_left.mp (hB0U t) hx (e ▸ hy)
  have hne_UU : ∀ {x y s t}, s ≠ t → x ∈ U s → y ∈ U t → x ≠ y := fun {x y s t} hst hx hy e =>
    Finset.disjoint_left.mp (hUij s t hst) hx (e ▸ hy)
  exact cycle8_of_eight H v (u i) (ri i) a (u j) b (ri k) (u k)
    (H.ne_of_adj (hvu i)) (hne_BU hvB (hri_U i)) (hne_BU hvB ha.2) (H.ne_of_adj (hvu j))
    (hne_BU hvB hb.2) (hne_BU hvB (hri_U k)) (H.ne_of_adj (hvu k))
    (hne_BU (huB i) (hri_U i)) (hne_BU (huB i) ha.2) (fun e => hij (hu_inj e))
    (hne_BU (huB i) hb.2) (hne_BU (huB i) (hri_U k)) (fun e => hik (hu_inj e))
    (hne_UU hij (hri_U i) ha.2) (hne_BU (huB j) (hri_U i)).symm
    (hne_UU hij (hri_U i) hb.2) (hne_UU hik (hri_U i) (hri_U k)) (hne_BU (huB k) (hri_U i)).symm
    (hne_BU (huB j) ha.2).symm hab (hne_UU hkj.symm ha.2 (hri_U k)) (hne_BU (huB k) ha.2).symm
    (hne_BU (huB j) hb.2) (hne_BU (huB j) (hri_U k)) (fun e => hkj.symm (hu_inj e))
    (hne_UU hkj.symm hb.2 (hri_U k)) (hne_BU (huB k) hb.2).symm
    (hne_BU (huB k) (hri_U k)).symm
    (hvu i) ((H.mem_neighborFinset (u i) (ri i)).mp (Finset.mem_of_mem_erase (hri_U i)))
    e_ria ((H.mem_neighborFinset (u j) a).mp (Finset.mem_of_mem_erase ha.2)).symm
    ((H.mem_neighborFinset (u j) b).mp (Finset.mem_of_mem_erase hb.2))
    e_rkb.symm ((H.mem_neighborFinset (u k) (ri k)).mp (Finset.mem_of_mem_erase (hri_U k))).symm
    (hvu k).symm

end Helpers

/-- Exact Robertson `(4, 5)`-cage order `|W| = 19`: every 4-regular triangle-free `C_4`-free graph
with a 5-cycle on 19 vertices has a cycle of length `2 ^ k` (`k ≥ 3`). -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    cycleGraph 5 ⊑ H →
    Fintype.card W = 19 →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Orders strictly above the Robertson `(4, 5)`-cage (`20 ≤ |W|`): every 4-regular triangle-free
`C_4`-free graph with a 5-cycle on at least 20 vertices has a cycle of length `2 ^ k` (`k ≥ 3`). -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    cycleGraph 5 ⊑ H →
    20 ≤ Fintype.card W →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 W H _ _ hne hdeg hsq htf h5 h17
  classical
  by_cases h17_eq : Fintype.card W = 17
  · exact ⟨3, le_rfl, cycle8_of_card_17 H hdeg hsq htf h17_eq⟩
  · by_cases h18_eq : Fintype.card W = 18
    · exact ⟨3, le_rfl, cycle8_of_card_18 H hdeg hsq htf h18_eq⟩
    · by_cases h19_eq : Fintype.card W = 19
      · exact h1 W H hne hdeg hsq htf h5 h19_eq
      · exact h2 W H hne hdeg hsq htf h5 (by omega)

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1_H1_R1
