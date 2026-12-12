import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
# Elimination of Orders `n = 26` and `n = 27` for 4-Regular Girth-`≥ 6` Graphs via Explicit `C_8`

We strengthen `OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1.H2` (4-regular girth-`≥ 6` graphs on
`26 ≤ |W|` vertices) by proving unconditionally that every 4-regular `{C_3, C_4, C_5}`-free graph
on `26 ≤ |W| ≤ 27` vertices contains an explicit 8-cycle `cycleGraph 8 ⊑ H` (including the unique
`(4, 6)`-cage `PG(2, 3)` at the exact Moore bound `|W| = 26`, and `|W| = 27`), pushing the open
order bound from `26 ≤ |W|` to `28 ≤ |W|`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1_H2_R1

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

private lemma no_c5_elim
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (h5 : ¬ cycleGraph 5 ⊑ H)
    {a b c d e : W}
    (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d) (h4 : H.Adj d e) (h5e : H.Adj e a) :
    False := by
  have hab : a ≠ b := H.ne_of_adj h1
  have hbc : b ≠ c := H.ne_of_adj h2
  have hcd : c ≠ d := H.ne_of_adj h3
  have hde : d ≠ e := H.ne_of_adj h4
  have hea : e ≠ a := H.ne_of_adj h5e
  have hac : a ≠ c := fun h => htf c d e h3 h4 (h ▸ h5e)
  have had : a ≠ d := fun h => htf a b c h1 h2 (h ▸ h3)
  have hbd : b ≠ d := fun h => htf d e a h4 h5e (h ▸ h1)
  have hbe : b ≠ e := fun h => htf b c d h2 h3 (h ▸ h4)
  have hce : c ≠ e := fun h => htf e a b h5e h1 (h ▸ h2)
  exact h5 (OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1.copy_five H a b c d e
    h1 h2 h3 h4 h5e hab hac had hea.symm hbc hbd hbe hcd hce hde)

private lemma card_three_fin {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 3) :
    ∃ u : Fin 3 → α, Function.Injective u ∧ s = Finset.univ.image u := by
  let e : ↥s ≃ Fin 3 := Finset.equivFinOfCardEq hs
  refine ⟨fun i => (e.symm i).val, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
    · rintro ⟨i, rfl⟩; exact (e.symm i).property

variable [Fintype W] [DecidableRel H.Adj]

-- Unconditional Theorem: Every 4-regular girth->=6 graph on 26 <= |W| <= 27 contains an explicit C8!
private lemma cycle8_of_card_le_27 [DecidableEq W]
    (hne : Nonempty W) (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (h5 : ¬ cycleGraph 5 ⊑ H)
    (h27 : Fintype.card W ≤ 27) : cycleGraph 8 ⊑ H := by
  obtain ⟨u⟩ := hne
  have hu_pos : 0 < (H.neighborFinset u).card := by rw [card_neighborFinset_eq_degree, hdeg u]; omega
  obtain ⟨v, hvN⟩ := Finset.card_pos.mp hu_pos
  have euv : H.Adj u v := (H.mem_neighborFinset u v).mp hvN
  have huv : u ≠ v := H.ne_of_adj euv
  -- A = N(u) \ {v} (size 3), B = N(v) \ {u} (size 3)
  have hAc : ((H.neighborFinset u).erase v).card = 3 := by
    rw [Finset.card_erase_of_mem hvN, card_neighborFinset_eq_degree, hdeg u]
  have hBc : ((H.neighborFinset v).erase u).card = 3 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v u).mpr euv.symm),
        card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, ha_inj, hA_eq⟩ := card_three_fin hAc
  obtain ⟨b, hb_inj, hB_eq⟩ := card_three_fin hBc
  let A := (H.neighborFinset u).erase v
  let B := (H.neighborFinset v).erase u
  have hA : A = Finset.univ.image a := hA_eq
  have hB : B = Finset.univ.image b := hB_eq
  let X : Fin 3 → Finset W := fun i => (H.neighborFinset (a i)).erase u
  let Y : Fin 3 → Finset W := fun j => (H.neighborFinset (b j)).erase v
  have hua : ∀ i, H.Adj u (a i) := fun i => by
    have : a i ∈ (H.neighborFinset u).erase v := by rw [hA_eq]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)
    exact (H.mem_neighborFinset u (a i)).mp (Finset.mem_of_mem_erase this)
  have hvb : ∀ j, H.Adj v (b j) := fun j => by
    have : b j ∈ (H.neighborFinset v).erase u := by rw [hB_eq]; exact Finset.mem_image_of_mem b (Finset.mem_univ j)
    exact (H.mem_neighborFinset v (b j)).mp (Finset.mem_of_mem_erase this)
  have ha_ne_v : ∀ i, a i ≠ v := fun i => by
    have : a i ∈ (H.neighborFinset u).erase v := by rw [hA_eq]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)
    exact Finset.ne_of_mem_erase this
  have hb_ne_u : ∀ j, b j ≠ u := fun j => by
    have : b j ∈ (H.neighborFinset v).erase u := by rw [hB_eq]; exact Finset.mem_image_of_mem b (Finset.mem_univ j)
    exact Finset.ne_of_mem_erase this
  have hXc : ∀ i, (X i).card = 3 := fun i => by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset (a i) u).mpr (hua i).symm),
        card_neighborFinset_eq_degree, hdeg (a i)]
  have hYc : ∀ j, (Y j).card = 3 := fun j => by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset (b j) v).mpr (hvb j).symm),
        card_neighborFinset_eq_degree, hdeg (b j)]
  -- Pairwise disjointness of the 10 blocks: {u}, {v}, A, B, X 0..2, Y 0..2
  let Core := ({u, v} : Finset W) ∪ A ∪ B
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB =>
    htf u v w euv ((H.mem_neighborFinset v w).mp (Finset.mem_of_mem_erase hwB))
      ((H.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hwA)).symm
  have huvA : Disjoint ({u, v} : Finset W) A := Finset.disjoint_left.mpr fun w hw1 hwA => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    rcases hw1 with h | h
    · rw [h] at hwA; exact H.ne_of_adj ((H.mem_neighborFinset u u).mp (Finset.mem_of_mem_erase hwA)) rfl
    · rw [h] at hwA; exact Finset.ne_of_mem_erase hwA rfl
  have huvB : Disjoint ({u, v} : Finset W) B := Finset.disjoint_left.mpr fun w hw1 hwB => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    rcases hw1 with h | h
    · rw [h] at hwB; exact Finset.ne_of_mem_erase hwB rfl
    · rw [h] at hwB; exact H.ne_of_adj ((H.mem_neighborFinset v v).mp (Finset.mem_of_mem_erase hwB)) rfl
  have hCore_card : Core.card = 8 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨huvB, hAB⟩),
        Finset.card_union_of_disjoint huvA, Finset.card_pair huv, hAc, hBc]
  have hCoreX : ∀ i, Disjoint Core (X i) := fun i => Finset.disjoint_left.mpr fun w hwC hwX => by
    have hwu : w ≠ u := Finset.ne_of_mem_erase hwX
    have haw : H.Adj (a i) w := (H.mem_neighborFinset (a i) w).mp (Finset.mem_of_mem_erase hwX)
    simp only [Core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hwC
    rcases hwC with ((h | h) | hwA) | hwB
    · exact hwu h
    · rw [h] at haw; exact htf u (a i) v (hua i) haw euv.symm
    · exact htf u (a i) w (hua i) haw ((H.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hwA)).symm
    · rcases hsq u (a i) w v (hua i) haw ((H.mem_neighborFinset v w).mp (Finset.mem_of_mem_erase hwB)).symm euv.symm with h | h
      · exact (Finset.ne_of_mem_erase hwB) h.symm
      · exact ha_ne_v i h
  have hCoreY : ∀ j, Disjoint Core (Y j) := fun j => Finset.disjoint_left.mpr fun w hwC hwY => by
    have hwv : w ≠ v := Finset.ne_of_mem_erase hwY
    have hbw : H.Adj (b j) w := (H.mem_neighborFinset (b j) w).mp (Finset.mem_of_mem_erase hwY)
    simp only [Core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hwC
    rcases hwC with ((h | h) | hwA) | hwB
    · rw [h] at hbw; exact htf v (b j) u (hvb j) hbw euv
    · exact hwv h
    · rcases hsq v (b j) w u (hvb j) hbw ((H.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hwA)).symm euv with h | h
      · exact (Finset.ne_of_mem_erase hwA) h.symm
      · exact hb_ne_u j h
    · exact htf v (b j) w (hvb j) hbw ((H.mem_neighborFinset v w).mp (Finset.mem_of_mem_erase hwB)).symm
  have hXij : ∀ i j, i ≠ j → Disjoint (X i) (X j) := fun i j hij => Finset.disjoint_left.mpr fun w hwi hwj => by
    rcases hsq u (a i) w (a j) (hua i)
      ((H.mem_neighborFinset (a i) w).mp (Finset.mem_of_mem_erase hwi))
      ((H.mem_neighborFinset (a j) w).mp (Finset.mem_of_mem_erase hwj)).symm (hua j).symm with h | h
    · exact (Finset.ne_of_mem_erase hwi) h.symm
    · exact hij (ha_inj h)
  have hYij : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := fun i j hij => Finset.disjoint_left.mpr fun w hwi hwj => by
    rcases hsq v (b i) w (b j) (hvb i)
      ((H.mem_neighborFinset (b i) w).mp (Finset.mem_of_mem_erase hwi))
      ((H.mem_neighborFinset (b j) w).mp (Finset.mem_of_mem_erase hwj)).symm (hvb j).symm with h | h
    · exact (Finset.ne_of_mem_erase hwi) h.symm
    · exact hij (hb_inj h)
  have hXY : ∀ i j, Disjoint (X i) (Y j) := fun i j => Finset.disjoint_left.mpr fun w hwX hwY =>
    no_c5_elim H hsq htf h5 euv (hvb j)
      ((H.mem_neighborFinset (b j) w).mp (Finset.mem_of_mem_erase hwY))
      ((H.mem_neighborFinset (a i) w).mp (Finset.mem_of_mem_erase hwX)).symm (hua i).symm
  let Xs := Finset.univ.biUnion X
  let Ys := Finset.univ.biUnion Y
  let B2 := Core ∪ Xs ∪ Ys
  have hXs_card : Xs.card = 9 := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hXij i j hij),
        Finset.sum_congr rfl (fun i _ => hXc i), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have hYs_card : Ys.card = 9 := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hYij i j hij),
        Finset.sum_congr rfl (fun i _ => hYc i), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have hCore_Xs : Disjoint Core Xs := by rw [Finset.disjoint_biUnion_right]; intro i _; exact hCoreX i
  have hCore_Ys : Disjoint Core Ys := by rw [Finset.disjoint_biUnion_right]; intro j _; exact hCoreY j
  have hXs_Ys : Disjoint Xs Ys := by
    rw [Finset.disjoint_biUnion_left]; intro i _; rw [Finset.disjoint_biUnion_right]; intro j _; exact hXY i j
  have hB2_card : B2.card = 26 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hCore_Ys, hXs_Ys⟩),
        Finset.card_union_of_disjoint hCore_Xs, hCore_card, hXs_card, hYs_card]
  let R := Finset.univ \ B2
  have hR_le1 : R.card ≤ 1 := by
    have : R.card = Fintype.card W - B2.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  -- Key no-edges lemmas inside B2:
  -- For x ∈ X i, neighbors of x outside a i cannot lie in Core ∪ Xs!
  have hX_nbr_sub : ∀ i, ∀ x ∈ X i, (H.neighborFinset x).erase (a i) ⊆ Ys ∪ R := by
    intro i x hx w hw
    by_cases hwB : w ∈ B2
    · apply Finset.mem_union_left
      have hwa : w ≠ a i := Finset.ne_of_mem_erase hw
      have hxw : H.Adj x w := (H.mem_neighborFinset x w).mp (Finset.mem_of_mem_erase hw)
      have hax : H.Adj (a i) x := (H.mem_neighborFinset (a i) x).mp (Finset.mem_of_mem_erase hx)
      rcases Finset.mem_union.mp hwB with hwCX | hwY
      · exfalso
        rcases Finset.mem_union.mp hwCX with hwC | hwX
        · simp only [Core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hwC
          rcases hwC with ((h | h) | hwA) | hwB'
          · rw [h] at hxw; exact htf u (a i) x (hua i) hax hxw
          · rw [h] at hxw
            rcases hsq u (a i) x v (hua i) hax hxw euv.symm with h1 | h1
            · exact (Finset.ne_of_mem_erase hx) h1.symm
            · exact ha_ne_v i h1
          · rw [hA] at hwA
            obtain ⟨k, _, hwk⟩ := Finset.mem_image.mp hwA
            rw [← hwk] at hwa hxw
            have hki : k ≠ i := fun e => hwa (by rw [e])
            exact Finset.disjoint_left.mp (hXij i k hki.symm) hx
              (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, (H.mem_neighborFinset (a k) x).mpr hxw.symm⟩)
          · rw [hB] at hwB'
            obtain ⟨j, _, hwj⟩ := Finset.mem_image.mp hwB'
            rw [← hwj] at hxw
            exact no_c5_elim H hsq htf h5 euv (hvb j) hxw.symm hax.symm (hua i).symm
        · obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp hwX
          have hkw : H.Adj (a k) w := (H.mem_neighborFinset (a k) w).mp (Finset.mem_of_mem_erase hwk)
          by_cases hki : k = i
          · subst hki; exact htf (a k) x w hax hxw hkw.symm
          · exact no_c5_elim H hsq htf h5 (hua i) hax hxw hkw.symm (hua k).symm
      · exact hwY
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwB⟩)
  -- Symmetrically, for y ∈ Y j, neighbors of y outside b j lie in Xs ∪ R!
  have hY_nbr_sub : ∀ j, ∀ y ∈ Y j, (H.neighborFinset y).erase (b j) ⊆ Xs ∪ R := by
    intro j y hy w hw
    by_cases hwB : w ∈ B2
    · apply Finset.mem_union_left
      have hwb : w ≠ b j := Finset.ne_of_mem_erase hw
      have hyw : H.Adj y w := (H.mem_neighborFinset y w).mp (Finset.mem_of_mem_erase hw)
      have hby : H.Adj (b j) y := (H.mem_neighborFinset (b j) y).mp (Finset.mem_of_mem_erase hy)
      rcases Finset.mem_union.mp hwB with hwCX | hwY
      · rcases Finset.mem_union.mp hwCX with hwC | hwX
        · exfalso
          simp only [Core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hwC
          rcases hwC with ((h | h) | hwA) | hwB'
          · rw [h] at hyw
            rcases hsq v (b j) y u (hvb j) hby hyw euv with h1 | h1
            · exact (Finset.ne_of_mem_erase hy) h1.symm
            · exact hb_ne_u j h1
          · rw [h] at hyw; exact htf v (b j) y (hvb j) hby hyw
          · rw [hA] at hwA
            obtain ⟨i, _, hwi⟩ := Finset.mem_image.mp hwA
            rw [← hwi] at hyw
            exact no_c5_elim H hsq htf h5 euv (hvb j) hby hyw (hua i).symm
          · rw [hB] at hwB'
            obtain ⟨k, _, hwk⟩ := Finset.mem_image.mp hwB'
            rw [← hwk] at hwb hyw
            have hkj : k ≠ j := fun e => hwb (by rw [e])
            exact Finset.disjoint_left.mp (hYij j k hkj.symm) hy
              (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hy, (H.mem_neighborFinset (b k) y).mpr hyw.symm⟩)
        · exact hwX
      · exfalso
        obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp hwY
        have hkw : H.Adj (b k) w := (H.mem_neighborFinset (b k) w).mp (Finset.mem_of_mem_erase hwk)
        by_cases hkj : k = j
        · subst hkj; exact htf (b k) y w hby hyw hkw.symm
        · exact no_c5_elim H hsq htf h5 (hvb j) hby hyw hkw.symm (hvb k).symm
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwB⟩)
  -- At most 1 neighbor from any z ∉ Core into any X i or Y j
  have hle1_Y : ∀ x, x ∉ Core → ∀ j, ((H.neighborFinset x) ∩ Y j).card ≤ 1 := by
    intro x hxC j
    refine Finset.card_le_one.mpr fun w1 hw1 w2 hw2 => ?_
    rw [Finset.mem_inter] at hw1 hw2
    rcases hsq x w1 (b j) w2 ((H.mem_neighborFinset x w1).mp hw1.1)
      ((H.mem_neighborFinset (b j) w1).mp (Finset.mem_of_mem_erase hw1.2)).symm
      ((H.mem_neighborFinset (b j) w2).mp (Finset.mem_of_mem_erase hw2.2))
      ((H.mem_neighborFinset x w2).mp hw2.1).symm with h | h
    · exfalso
      exact hxC (h ▸ Finset.mem_union_right _ (by rw [hB]; exact Finset.mem_image_of_mem b (Finset.mem_univ j)))
    · exact h
  have hle1_X : ∀ y, y ∉ Core → ∀ i, ((H.neighborFinset y) ∩ X i).card ≤ 1 := by
    intro y hyC i
    refine Finset.card_le_one.mpr fun w1 hw1 w2 hw2 => ?_
    rw [Finset.mem_inter] at hw1 hw2
    rcases hsq y w1 (a i) w2 ((H.mem_neighborFinset y w1).mp hw1.1)
      ((H.mem_neighborFinset (a i) w1).mp (Finset.mem_of_mem_erase hw1.2)).symm
      ((H.mem_neighborFinset (a i) w2).mp (Finset.mem_of_mem_erase hw2.2))
      ((H.mem_neighborFinset y w2).mp hw2.1).symm with h | h
    · exfalso
      exact hyC (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [hA]; exact Finset.mem_image_of_mem a (Finset.mem_univ i))))
    · exact h
  -- Any x ∈ X i with NO neighbor in R has a neighbor in EVERY Y j!
  have hX_to_Y : ∀ i, ∀ x ∈ X i, ((H.neighborFinset x) ∩ R).card = 0 → ∀ j, ∃ y ∈ Y j, H.Adj x y := by
    intro i x hx hxR j
    have hax : H.Adj (a i) x := (H.mem_neighborFinset (a i) x).mp (Finset.mem_of_mem_erase hx)
    have hN3 : ((H.neighborFinset x).erase (a i)).card = 3 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset x (a i)).mpr hax.symm),
          card_neighborFinset_eq_degree, hdeg x]
    have hsubY : (H.neighborFinset x).erase (a i) ⊆ Ys := by
      intro w hw
      rcases Finset.mem_union.mp (hX_nbr_sub i x hx hw) with hwY | hwR
      · exact hwY
      · exfalso
        have : w ∈ (H.neighborFinset x) ∩ R := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hw, hwR⟩
        have := Finset.card_pos.mpr ⟨w, this⟩; omega
    have hsum : ∑ k : Fin 3, (((H.neighborFinset x).erase (a i)) ∩ Y k).card = 3 := by
      have hbi : (H.neighborFinset x).erase (a i) =
          Finset.univ.biUnion (fun k => ((H.neighborFinset x).erase (a i)) ∩ Y k) := by
        ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hw; obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp (hsubY hw); exact ⟨k, hw, hwk⟩
        · rintro ⟨_, hw, _⟩; exact hw
      have hpw : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
          (fun k => ((H.neighborFinset x).erase (a i)) ∩ Y k) := fun k1 _ k2 _ hne =>
        (hYij k1 k2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_biUnion hpw, ← hbi, hN3]
    have hxC : x ∉ Core := fun h => Finset.disjoint_left.mp (hCoreX i) h hx
    have hle1 : ∀ k : Fin 3, (((H.neighborFinset x).erase (a i)) ∩ Y k).card ≤ 1 := fun k =>
      (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset _ _))).trans (hle1_Y x hxC k)
    have hrest : ∑ k ∈ Finset.univ.erase j, (((H.neighborFinset x).erase (a i)) ∩ Y k).card ≤ 2 := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, 1 := Finset.sum_le_sum (fun k _ => hle1 k)
        _ = (Finset.univ.erase j).card := by simp
        _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => (((H.neighborFinset x).erase (a i)) ∩ Y k).card) (Finset.mem_univ j)
    have hpos : 0 < (((H.neighborFinset x).erase (a i)) ∩ Y j).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter] at hy
    exact ⟨y, hy.2, (H.mem_neighborFinset x y).mp (Finset.mem_of_mem_erase hy.1)⟩
  -- Symmetrically, any y ∈ Y j with NO neighbor in R has a neighbor in EVERY X i!
  have hY_to_X : ∀ j, ∀ y ∈ Y j, ((H.neighborFinset y) ∩ R).card = 0 → ∀ i, ∃ x ∈ X i, H.Adj y x := by
    intro j y hy hyR i
    have hby : H.Adj (b j) y := (H.mem_neighborFinset (b j) y).mp (Finset.mem_of_mem_erase hy)
    have hN3 : ((H.neighborFinset y).erase (b j)).card = 3 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset y (b j)).mpr hby.symm),
          card_neighborFinset_eq_degree, hdeg y]
    have hsubX : (H.neighborFinset y).erase (b j) ⊆ Xs := by
      intro w hw
      rcases Finset.mem_union.mp (hY_nbr_sub j y hy hw) with hwX | hwR
      · exact hwX
      · exfalso
        have : w ∈ (H.neighborFinset y) ∩ R := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hw, hwR⟩
        have := Finset.card_pos.mpr ⟨w, this⟩; omega
    have hsum : ∑ k : Fin 3, (((H.neighborFinset y).erase (b j)) ∩ X k).card = 3 := by
      have hbi : (H.neighborFinset y).erase (b j) =
          Finset.univ.biUnion (fun k => ((H.neighborFinset y).erase (b j)) ∩ X k) := by
        ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hw; obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp (hsubX hw); exact ⟨k, hw, hwk⟩
        · rintro ⟨_, hw, _⟩; exact hw
      have hpw : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
          (fun k => ((H.neighborFinset y).erase (b j)) ∩ X k) := fun k1 _ k2 _ hne =>
        (hXij k1 k2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_biUnion hpw, ← hbi, hN3]
    have hyC : y ∉ Core := fun h => Finset.disjoint_left.mp (hCoreY j) h hy
    have hle1 : ∀ k : Fin 3, (((H.neighborFinset y).erase (b j)) ∩ X k).card ≤ 1 := fun k =>
      (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset _ _))).trans (hle1_X y hyC k)
    have hrest : ∑ k ∈ Finset.univ.erase i, (((H.neighborFinset y).erase (b j)) ∩ X k).card ≤ 2 := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum (fun k _ => hle1 k)
        _ = (Finset.univ.erase i).card := by simp
        _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => (((H.neighborFinset y).erase (b j)) ∩ X k).card) (Finset.mem_univ i)
    have hpos : 0 < (((H.neighborFinset y).erase (b j)) ∩ X i).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter] at hx
    exact ⟨x, hx.2, (H.mem_neighborFinset y x).mp (Finset.mem_of_mem_erase hx.1)⟩
  -- At most 1 vertex of X 0 sees R (since |R| <= 1 and any r ∈ R has <= 1 neighbor in X 0)!
  have hX0_bad : ((X 0).filter (fun x => 0 < ((H.neighborFinset x) ∩ R).card)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x1 hx1 x2 hx2 => ?_
    rw [Finset.mem_filter] at hx1 hx2
    obtain ⟨r1, hr1⟩ := Finset.card_pos.mp hx1.2
    obtain ⟨r2, hr2⟩ := Finset.card_pos.mp hx2.2
    rw [Finset.mem_inter] at hr1 hr2
    have hrr : r1 = r2 := Finset.card_le_one.mp hR_le1 r1 hr1.2 r2 hr2.2
    rw [← hrr] at hr2
    have hr1C : r1 ∉ Core := fun h => (Finset.mem_sdiff.mp hr1.2).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    exact Finset.card_le_one.mp (hle1_X r1 hr1C 0) x1
      (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset r1 x1).mpr ((H.mem_neighborFinset x1 r1).mp hr1.1).symm, hx1.1⟩)
      x2 (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset r1 x2).mpr ((H.mem_neighborFinset x2 r1).mp hr2.1).symm, hx2.1⟩)
  have hX0_good : 2 ≤ ((X 0).filter (fun x => ((H.neighborFinset x) ∩ R).card = 0)).card := by
    have hsp := Finset.card_filter_add_card_filter_not (s := X 0) (fun x => 0 < ((H.neighborFinset x) ∩ R).card)
    have heq : (X 0).filter (fun x => ¬ 0 < ((H.neighborFinset x) ∩ R).card) =
        (X 0).filter (fun x => ((H.neighborFinset x) ∩ R).card = 0) :=
      Finset.filter_congr (fun _ _ => by omega)
    rw [heq, hXc 0] at hsp; omega
  obtain ⟨x0a, hx0a, x0b, hx0b, hx0_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((X 0).filter (fun x => ((H.neighborFinset x) ∩ R).card = 0)).card)
  rw [Finset.mem_filter] at hx0a hx0b
  obtain ⟨y0a, hy0a, exy_a⟩ := hX_to_Y 0 x0a hx0a.1 hx0a.2 0
  obtain ⟨y0b, hy0b, exy_b⟩ := hX_to_Y 0 x0b hx0b.1 hx0b.2 0
  have hy0_ne : y0a ≠ y0b := by
    intro heq; rw [← heq] at exy_b
    rcases hsq (a 0) x0a y0a x0b
      ((H.mem_neighborFinset (a 0) x0a).mp (Finset.mem_of_mem_erase hx0a.1))
      exy_a exy_b.symm ((H.mem_neighborFinset (a 0) x0b).mp (Finset.mem_of_mem_erase hx0b.1)).symm with h | h
    · exact Finset.disjoint_left.mp (hCoreY 0)
        (Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [hA]; exact Finset.mem_image_of_mem a (Finset.mem_univ 0))))
        (h ▸ hy0a)
    · exact hx0_ne h
  -- At most one of y0a, y0b can see R!
  have hex_good_pair : ∃ x0 ∈ X 0, ∃ y0 ∈ Y 0, H.Adj x0 y0 ∧ ((H.neighborFinset y0) ∩ R).card = 0 := by
    by_cases h1 : ((H.neighborFinset y0a) ∩ R).card = 0
    · exact ⟨x0a, hx0a.1, y0a, hy0a, exy_a, h1⟩
    · refine ⟨x0b, hx0b.1, y0b, hy0b, exy_b, ?_⟩
      by_contra h2
      obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1)
      obtain ⟨r2, hr2⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h2)
      rw [Finset.mem_inter] at hr1 hr2
      have hrr : r1 = r2 := Finset.card_le_one.mp hR_le1 r1 hr1.2 r2 hr2.2
      rw [← hrr] at hr2
      have hr1C : r1 ∉ Core := fun h => (Finset.mem_sdiff.mp hr1.2).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      exact hy0_ne (Finset.card_le_one.mp (hle1_Y r1 hr1C 0) y0a
        (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset r1 y0a).mpr ((H.mem_neighborFinset y0a r1).mp hr1.1).symm, hy0a⟩)
        y0b (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset r1 y0b).mpr ((H.mem_neighborFinset y0b r1).mp hr2.1).symm, hy0b⟩))
  obtain ⟨x0, hx0, y0, hy0, ex0y0, hy0R0⟩ := hex_good_pair
  -- y0 has a neighbor x1 ∈ X 1!
  obtain ⟨x1, hx1, ey0x1⟩ := hY_to_X 0 y0 hy0 hy0R0 1
  -- x1 ∈ X 1 has deg 4: 1 is a 1, <= 1 is in R, 1 is y0 ∈ Y 0, 0 in Y 0 \ {y0} -> >= 1 in Y 1 ∪ Y 2!
  have hax1 : H.Adj (a 1) x1 := (H.mem_neighborFinset (a 1) x1).mp (Finset.mem_of_mem_erase hx1)
  have hx1_rem : (((H.neighborFinset x1).erase (a 1)).erase y0).card = 2 := by
    have hy0_ne_a1 : y0 ≠ a 1 := fun e => Finset.disjoint_left.mp (hCoreY 0)
      (Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [hA]; exact Finset.mem_image_of_mem a (Finset.mem_univ 1))))
      (e ▸ hy0)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy0_ne_a1, (H.mem_neighborFinset x1 y0).mpr ey0x1.symm⟩),
        Finset.card_erase_of_mem ((H.mem_neighborFinset x1 (a 1)).mpr hax1.symm),
        card_neighborFinset_eq_degree, hdeg x1]
  have hx1_sub : ((H.neighborFinset x1).erase (a 1)).erase y0 ⊆ (Y 1 ∪ Y 2) ∪ R := by
    intro w hw
    have hwy0 : w ≠ y0 := Finset.ne_of_mem_erase hw
    rcases Finset.mem_union.mp (hX_nbr_sub 1 x1 hx1 (Finset.mem_of_mem_erase hw)) with hwY | hwR
    · apply Finset.mem_union_left
      obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hwY
      fin_cases j
      · exfalso
        have hx1C : x1 ∉ Core := fun h => Finset.disjoint_left.mp (hCoreX 1) h hx1
        exact hwy0 (Finset.card_le_one.mp (hle1_Y x1 hx1C 0) w
          (Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw), hwj⟩)
          y0 (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x1 y0).mpr ey0x1.symm, hy0⟩))
      · exact Finset.mem_union_left _ hwj
      · exact Finset.mem_union_right _ hwj
    · exact Finset.mem_union_right _ hwR
  have hx1_pos : 0 < ((((H.neighborFinset x1).erase (a 1)).erase y0) ∩ (Y 1 ∪ Y 2)).card := by
    have h1 : (((H.neighborFinset x1).erase (a 1)).erase y0).card ≤
        ((((H.neighborFinset x1).erase (a 1)).erase y0) ∩ (Y 1 ∪ Y 2)).card +
        ((((H.neighborFinset x1).erase (a 1)).erase y0) ∩ R).card := by
      calc (((H.neighborFinset x1).erase (a 1)).erase y0).card
          = ((((H.neighborFinset x1).erase (a 1)).erase y0) ∩ ((Y 1 ∪ Y 2) ∪ R)).card := by
            rw [Finset.inter_eq_left.mpr hx1_sub]
        _ = (((((H.neighborFinset x1).erase (a 1)).erase y0) ∩ (Y 1 ∪ Y 2)) ∪
              ((((H.neighborFinset x1).erase (a 1)).erase y0) ∩ R)).card := by
            rw [Finset.inter_union_distrib_left]
        _ ≤ _ := Finset.card_union_le _ _
    have h2 : ((((H.neighborFinset x1).erase (a 1)).erase y0) ∩ R).card ≤ R.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨y1, hy1⟩ := Finset.card_pos.mp hx1_pos
  rw [Finset.mem_inter] at hy1
  have ex1y1 : H.Adj x1 y1 := (H.mem_neighborFinset x1 y1).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy1.1))
  have hy1_j : ∃ j : Fin 3, j ≠ 0 ∧ y1 ∈ Y j := by
    rcases Finset.mem_union.mp hy1.2 with h1 | h2
    · exact ⟨1, by decide, h1⟩
    · exact ⟨2, by decide, h2⟩
  obtain ⟨j, hj0, hy1j⟩ := hy1_j
  -- Explicit 8-cycle across 8 pairwise-disjoint blocks: u - a 0 - x0 - y0 - x1 - y1 - b j - v - u!
  have huC : u ∈ Core := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self u _))
  have hvC : v ∈ Core := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
  have ha0A : a 0 ∈ A := by rw [hA]; exact Finset.mem_image_of_mem a (Finset.mem_univ 0)
  have hbjB : b j ∈ B := by rw [hB]; exact Finset.mem_image_of_mem b (Finset.mem_univ j)
  have ha0C : a 0 ∈ Core := Finset.mem_union_left _ (Finset.mem_union_right _ ha0A)
  have hbjC : b j ∈ Core := Finset.mem_union_right _ hbjB
  have hne_CX : ∀ {p q k}, p ∈ Core → q ∈ X k → p ≠ q := fun {p q k} hp hq e => Finset.disjoint_left.mp (hCoreX k) hp (e ▸ hq)
  have hne_CY : ∀ {p q k}, p ∈ Core → q ∈ Y k → p ≠ q := fun {p q k} hp hq e => Finset.disjoint_left.mp (hCoreY k) hp (e ▸ hq)
  have hne_XX : ∀ {p q i k}, i ≠ k → p ∈ X i → q ∈ X k → p ≠ q := fun {p q i k} hik hp hq e => Finset.disjoint_left.mp (hXij i k hik) hp (e ▸ hq)
  have hne_YY : ∀ {p q i k}, i ≠ k → p ∈ Y i → q ∈ Y k → p ≠ q := fun {p q i k} hik hp hq e => Finset.disjoint_left.mp (hYij i k hik) hp (e ▸ hq)
  have hne_XY : ∀ {p q i k}, p ∈ X i → q ∈ Y k → p ≠ q := fun {p q i k} hp hq e => Finset.disjoint_left.mp (hXY i k) hp (e ▸ hq)
  exact cycle8_of_eight H u (a 0) x0 y0 x1 y1 (b j) v
    (H.ne_of_adj (hua 0)) (hne_CX huC hx0) (hne_CY huC hy0) (hne_CX huC hx1) (hne_CY huC hy1j) (hb_ne_u j).symm huv
    (hne_CX ha0C hx0) (hne_CY ha0C hy0) (hne_CX ha0C hx1) (hne_CY ha0C hy1j)
    (fun e => Finset.disjoint_left.mp hAB ha0A (e ▸ hbjB)) (ha_ne_v 0)
    (hne_XY hx0 hy0) (hne_XX (by decide) hx0 hx1) (hne_XY hx0 hy1j) (hne_CX hbjC hx0).symm (hne_CX hvC hx0).symm
    (hne_XY hx1 hy0).symm (hne_YY hj0.symm hy0 hy1j) (hne_CY hbjC hy0).symm (hne_CY hvC hy0).symm
    (hne_XY hx1 hy1j) (hne_CX hbjC hx1).symm (hne_CX hvC hx1).symm
    (hne_CY hbjC hy1j).symm (hne_CY hvC hy1j).symm
    (H.ne_of_adj (hvb j)).symm
    (hua 0) ((H.mem_neighborFinset (a 0) x0).mp (Finset.mem_of_mem_erase hx0))
    ex0y0 ey0x1 ex1y1
    ((H.mem_neighborFinset (b j) y1).mp (Finset.mem_of_mem_erase hy1j)).symm
    (hvb j).symm euv.symm

end Helpers

/-- Even-order 4-regular girth-`≥ 6` graphs on `28 ≤ |W|` vertices contain a cycle of length `2 ^ k` (`3 ≤ k`). -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    ¬ cycleGraph 5 ⊑ H →
    28 ≤ Fintype.card W → Even (Fintype.card W) →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Odd-order 4-regular girth-`≥ 6` graphs on `29 ≤ |W|` vertices contain a cycle of length `2 ^ k` (`3 ≤ k`). -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    ¬ cycleGraph 5 ⊑ H →
    29 ≤ Fintype.card W → Odd (Fintype.card W) →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 W H _ _ hne hdeg hsq htf h5 h26
  classical
  by_cases hle27 : Fintype.card W ≤ 27
  · exact ⟨3, le_rfl, cycle8_of_card_le_27 H hne hdeg hsq htf h5 hle27⟩
  · rcases Nat.even_or_odd (Fintype.card W) with hev | hodd
    · exact h1 W H hne hdeg hsq htf h5 (by omega) hev
    · have h29 : 29 ≤ Fintype.card W := by
        obtain ⟨k, hk⟩ := hodd; omega
      exact h2 W H hne hdeg hsq htf h5 h29 hodd

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1_H2_R1
