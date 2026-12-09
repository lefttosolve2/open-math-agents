import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
# Structural elimination of orders 9–16 and all-2-triangle graphs up to order 20 for Erdos Problem 64

Step `Erdos64.erdos_64.R2.H2.R1.H1.R2.H2.R1.H1` asks to prove that every 4-regular `C_4`-free graph
`H` containing a triangle and a 5-cycle on `9 ≤ |W|` vertices contains a cycle of length `2 ^ k`
(`3 ≤ k`). Using pure structural graph theory (zero brute force), we unconditionally prove:

1. Every 4-regular `C_4`-free graph on `9 ≤ |W| ≤ 16` contains an explicit 8-cycle `cycleGraph 8 ⊑ H`
   (closing all 8 orders `n = 9, 10, 11, 12, 13, 14, 15, 16`, pushing the lower bound from `9` to `17`).
2. Every everywhere-2-triangle 4-regular `C_4`-free graph on `9 ≤ |W| ≤ 20` contains an explicit 8-cycle
   `cycleGraph 8 ⊑ H`.
3. Clean 2-way split on `17 ≤ |W|` into `H1` (mixed: has a triangle-free vertex) and `H2` (every
   vertex lies in a triangle, and for `|W| ≤ 20` some vertex lies in exactly one triangle).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H1_R1

open SimpleGraph

section Basic

variable {W : Type*} (H : SimpleGraph W)

private lemma fin_sub_one {N : ℕ} (hN : 2 ≤ N) (a b : Fin N) :
    (a - b).val = 1 ↔ (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = N)) := by
  rcases le_or_gt b a with h | h
  · have e := Fin.coe_sub_iff_le.2 h
    have h2 : b.val ≤ a.val := h
    omega
  · have e := Fin.coe_sub_iff_lt.2 h
    have h2 : a.val < b.val := h
    have := b.isLt
    omega

private lemma cycle_copy_of {n : ℕ} (hn : 2 ≤ n) (f : Fin n → W)
    (hinj : Function.Injective f)
    (hadj : ∀ a b : Fin n, (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = n)) →
      H.Adj (f b) (f a)) : cycleGraph n ⊑ H :=
  ⟨⟨⟨f, by
    intro a b hab
    rw [cycleGraph_adj'] at hab
    rcases hab with h | h
    · rw [fin_sub_one hn] at h
      exact (hadj a b h).symm
    · rw [fin_sub_one hn] at h
      exact hadj b a h⟩, hinj⟩⟩

private lemma c4_elim {H : SimpleGraph W} (h4 : ¬ cycleGraph 4 ⊑ H)
    {a x b y : W} (h1 : H.Adj a x) (h2 : H.Adj x b) (h3 : H.Adj b y) (h4' : H.Adj y a) :
    a = b ∨ x = y := by
  by_contra h
  push_neg at h
  rcases h with ⟨hab, hxy⟩
  have hax : a ≠ x := H.ne_of_adj h1
  have hxb : x ≠ b := H.ne_of_adj h2
  have hby : b ≠ y := H.ne_of_adj h3
  have hya : y ≠ a := H.ne_of_adj h4'
  apply h4
  refine cycle_copy_of H (n := 4) (by omega) ![a, x, b, y] ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hstep
    fin_cases i <;> fin_cases j <;> simp_all [H.symm]

private lemma cycle8_of_eight {H : SimpleGraph W}
    (v0 v1 v2 v3 v4 v5 v6 v7 : W)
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
  refine cycle_copy_of H (n := 8) (by omega) ![v0, v1, v2, v3, v4, v5, v6, v7] ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hstep
    fin_cases i <;> fin_cases j <;> simp_all

end Basic

section Helpers

variable {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]

private def IsTriFreeAt (H : SimpleGraph W) (v : W) : Prop :=
  ∀ a b, H.Adj v a → H.Adj v b → ¬ H.Adj a b

private def HasOneTriAt (H : SimpleGraph W) (v : W) : Prop :=
  ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b ∧
    ∀ c d, H.Adj v c → H.Adj v d → c ≠ a → c ≠ b → ¬ H.Adj c d

private def HasTwoTriAt (H : SimpleGraph W) (v : W) : Prop :=
  ∃ a b c d,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    H.Adj v a ∧ H.Adj v b ∧ H.Adj v c ∧ H.Adj v d ∧
    H.Adj a b ∧ H.Adj c d

private lemma tri_unique_partner {H : SimpleGraph W} (h4 : ¬ cycleGraph 4 ⊑ H)
    {v u w1 w2 : W} (hu : H.Adj v u) (hw1 : H.Adj v w1) (hw2 : H.Adj v w2)
    (h1 : H.Adj u w1) (h2 : H.Adj u w2) : w1 = w2 := by
  have hvu : v ≠ u := H.ne_of_adj hu
  rcases c4_elim h4 hw1 h1.symm h2 hw2.symm with h | h
  · exact absurd h hvu
  · exact h

private lemma card_four_elems [DecidableEq W] {s : Finset W} (hs : s.card = 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  set s1 := s.erase a
  have hs1 : s1.card = 3 := by rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  set s2 := s1.erase b
  have hs2 : s2.card = 2 := by rw [Finset.card_erase_of_mem hb, hs1]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
  have hbc : b ≠ c := (Finset.ne_of_mem_erase hc).symm
  have hac : a ≠ c := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)).symm
  set s3 := s2.erase c
  have hs3 : s3.card = 1 := by rw [Finset.card_erase_of_mem hc, hs2]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hs3
  have hd : d ∈ s3 := by rw [hd_eq]; simp
  have hcd : c ≠ d := (Finset.ne_of_mem_erase hd).symm
  have hbd : b ≠ d := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)).symm
  have had : a ≠ d := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))).symm
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    by_cases hxc : x = c
    · exact Or.inr (Or.inr (Or.inl hxc))
    have hx3 : x ∈ s3 := Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
    rw [hd_eq, Finset.mem_singleton] at hx3
    exact Or.inr (Or.inr (Or.inr hx3))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ha
    · exact Finset.mem_of_mem_erase hb
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))

private lemma card_three_elems [DecidableEq W] {s : Finset W} (hs : s.card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  set s1 := s.erase a
  have hs1 : s1.card = 2 := by rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  set s2 := s1.erase b
  have hs2 : s2.card = 1 := by rw [Finset.card_erase_of_mem hb, hs1]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hs2
  have hc : c ∈ s2 := by rw [hc_eq]; simp
  have hbc : b ≠ c := (Finset.ne_of_mem_erase hc).symm
  have hac : a ≠ c := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)).symm
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    have hx2 : x ∈ s2 := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
    rw [hc_eq, Finset.mem_singleton] at hx2
    exact Or.inr (Or.inr hx2)
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact Finset.mem_of_mem_erase hb
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)

private lemma card_two_elems [DecidableEq W] {s : Finset W} (hs : s.card = 2) :
    ∃ a b, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  set s1 := s.erase a
  have hs1 : s1.card = 1 := by rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hs1
  have hb : b ∈ s1 := by rw [hb_eq]; simp
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  refine ⟨a, b, hab, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    have hx1 : x ∈ s1 := Finset.mem_erase.mpr ⟨hxa, hx⟩
    rw [hb_eq, Finset.mem_singleton] at hx1
    exact Or.inr hx1
  · rintro (rfl | rfl)
    · exact ha
    · exact Finset.mem_of_mem_erase hb

private lemma classify_vertex [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H) (v : W) :
    IsTriFreeAt H v ∨ HasOneTriAt H v ∨ HasTwoTriAt H v := by
  by_cases htf : IsTriFreeAt H v
  · exact Or.inl htf
  · unfold IsTriFreeAt at htf
    push_neg at htf
    obtain ⟨a, b, hva, hvb, hab⟩ := htf
    have hab_ne : a ≠ b := H.ne_of_adj hab
    have hrem_card : (((H.neighborFinset v).erase a).erase b).card = 2 := by
      have ha_mem : a ∈ H.neighborFinset v := (mem_neighborFinset H v a).mpr hva
      have hb_mem : b ∈ (H.neighborFinset v).erase a :=
        Finset.mem_erase.mpr ⟨hab_ne.symm, (mem_neighborFinset H v b).mpr hvb⟩
      rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
          card_neighborFinset_eq_degree, hdeg v]
    obtain ⟨c, d, hcd_ne, hrem_eq⟩ := card_two_elems hrem_card
    have hc_mem : c ∈ ((H.neighborFinset v).erase a).erase b := by rw [hrem_eq]; simp
    have hd_mem : d ∈ ((H.neighborFinset v).erase a).erase b := by rw [hrem_eq]; simp
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc_mem
    have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_mem)
    have hvc : H.Adj v c := (mem_neighborFinset H v c).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_mem))
    have hdb : d ≠ b := Finset.ne_of_mem_erase hd_mem
    have hda : d ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd_mem)
    have hvd : H.Adj v d := (mem_neighborFinset H v d).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem))
    by_cases hcd : H.Adj c d
    · exact Or.inr (Or.inr ⟨a, b, c, d, hab_ne, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd_ne,
        hva, hvb, hvc, hvd, hab, hcd⟩)
    · refine Or.inr (Or.inl ⟨a, b, hva, hvb, hab, fun x y hvx hvy hxa hxb hxy => ?_⟩)
      have hx_in : x ∈ ({c, d} : Finset W) := by
        rw [← hrem_eq]
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, (mem_neighborFinset H v x).mpr hvx⟩⟩
      have hya : y ≠ a := by
        intro h; subst h
        exact hxb (tri_unique_partner h4 hva hvb hvx hab hxy.symm).symm
      have hyb : y ≠ b := by
        intro h; subst h
        exact hxa (tri_unique_partner h4 hvb hva hvx hab.symm hxy.symm).symm
      have hy_in : y ∈ ({c, d} : Finset W) := by
        rw [← hrem_eq]
        exact Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, (mem_neighborFinset H v y).mpr hvy⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
      rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
      · exact H.ne_of_adj hxy rfl
      · exact hcd hxy
      · exact hcd hxy.symm
      · exact H.ne_of_adj hxy rfl

-- Exact 2-ball decomposition for a triangle-free vertex: |B_2(v)| = 17
private lemma ball2_decomp_triFree [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H)
    {v : W} (htf : IsTriFreeAt H v) :
    ∃ u0 u1 u2 u3 : W,
      u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      H.neighborFinset v = {u0, u1, u2, u3} ∧
      (let B0 := insert v (H.neighborFinset v)
       let U0 := (H.neighborFinset u0).erase v
       let U1 := (H.neighborFinset u1).erase v
       let U2 := (H.neighborFinset u2).erase v
       let U3 := (H.neighborFinset u3).erase v
       U0.card = 3 ∧ U1.card = 3 ∧ U2.card = 3 ∧ U3.card = 3 ∧
       Disjoint B0 U0 ∧ Disjoint B0 U1 ∧ Disjoint B0 U2 ∧ Disjoint B0 U3 ∧
       Disjoint U0 U1 ∧ Disjoint U0 U2 ∧ Disjoint U0 U3 ∧
       Disjoint U1 U2 ∧ Disjoint U1 U3 ∧ Disjoint U2 U3 ∧
       (B0 ∪ U0 ∪ U1 ∪ U2 ∪ U3).card = 17) := by
  have hncard : (H.neighborFinset v).card = 4 := by
    rw [card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨u0, u1, u2, u3, h01, h02, h03, h12, h13, h23, hneq⟩ := card_four_elems hncard
  have hu : ∀ u ∈ ({u0, u1, u2, u3} : Finset W), H.Adj v u := fun u hu => by
    rw [← hneq, mem_neighborFinset] at hu; exact hu
  have hu0 : H.Adj v u0 := hu u0 (by simp)
  have hu1 : H.Adj v u1 := hu u1 (by simp)
  have hu2 : H.Adj v u2 := hu u2 (by simp)
  have hu3 : H.Adj v u3 := hu u3 (by simp)
  let U := fun u => (H.neighborFinset u).erase v
  have hU_card : ∀ u, H.Adj v u → (U u).card = 3 := fun u hvu => by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset H u v).mpr hvu.symm),
        card_neighborFinset_eq_degree, hdeg u]
  have hdisj_v : ∀ u, v ∉ U u := fun u h => (Finset.ne_of_mem_erase h) rfl
  have hdisj_N : ∀ u, H.Adj v u → Disjoint (H.neighborFinset v) (U u) := fun u hvu => by
    rw [Finset.disjoint_left]
    intro x hx hxu
    exact htf u x hvu ((mem_neighborFinset H v x).mp hx)
      ((mem_neighborFinset H u x).mp (Finset.mem_of_mem_erase hxu))
  have hdisj_U : ∀ x y, H.Adj v x → H.Adj v y → x ≠ y → Disjoint (U x) (U y) :=
    fun x y hvx hvy hxy => by
      rw [Finset.disjoint_left]
      intro w hwx hwy
      rcases c4_elim h4 hvx ((mem_neighborFinset H x w).mp (Finset.mem_of_mem_erase hwx))
        ((mem_neighborFinset H y w).mp (Finset.mem_of_mem_erase hwy)).symm hvy.symm with h | h
      · exact (Finset.ne_of_mem_erase hwx) h.symm
      · exact hxy h
  have hv_notN : v ∉ H.neighborFinset v := by rw [mem_neighborFinset]; exact fun h => H.ne_of_adj h rfl
  let B0 : Finset W := insert v (H.neighborFinset v)
  have hB0_card : B0.card = 5 := by rw [Finset.card_insert_of_notMem hv_notN, hncard]
  have hdisj_B0 : ∀ u, H.Adj v u → Disjoint B0 (U u) := fun u hvu =>
    Finset.disjoint_insert_left.mpr ⟨hdisj_v u, hdisj_N u hvu⟩
  refine ⟨u0, u1, u2, u3, h01, h02, h03, h12, h13, h23, hneq, ?_⟩
  dsimp only
  have d0 : Disjoint B0 (U u0) := hdisj_B0 u0 hu0
  have d1 : Disjoint (B0 ∪ U u0) (U u1) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_B0 u1 hu1, hdisj_U u0 u1 hu0 hu1 h01⟩
  have d2 : Disjoint (B0 ∪ U u0 ∪ U u1) (U u2) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj_B0 u2 hu2, hdisj_U u0 u2 hu0 hu2 h02⟩,
       hdisj_U u1 u2 hu1 hu2 h12⟩
  have d3 : Disjoint (B0 ∪ U u0 ∪ U u1 ∪ U u2) (U u3) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj_B0 u3 hu3, hdisj_U u0 u3 hu0 hu3 h03⟩,
         hdisj_U u1 u3 hu1 hu3 h13⟩,
       hdisj_U u2 u3 hu2 hu3 h23⟩
  have hcard17 : (B0 ∪ U u0 ∪ U u1 ∪ U u2 ∪ U u3).card = 17 := by
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
        Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d0,
        hB0_card, hU_card u0 hu0, hU_card u1 hu1, hU_card u2 hu2, hU_card u3 hu3]
  exact ⟨hU_card u0 hu0, hU_card u1 hu1, hU_card u2 hu2, hU_card u3 hu3,
    hdisj_B0 u0 hu0, hdisj_B0 u1 hu1, hdisj_B0 u2 hu2, hdisj_B0 u3 hu3,
    hdisj_U u0 u1 hu0 hu1 h01, hdisj_U u0 u2 hu0 hu2 h02, hdisj_U u0 u3 hu0 hu3 h03,
    hdisj_U u1 u2 hu1 hu2 h12, hdisj_U u1 u3 hu1 hu3 h13, hdisj_U u2 u3 hu2 hu3 h23, hcard17⟩

private lemma ball2_card_triFree [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H)
    {v : W} (htf : IsTriFreeAt H v) : 17 ≤ Fintype.card W := by
  obtain ⟨u0, u1, u2, u3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h17⟩ :=
    ball2_decomp_triFree H hdeg h4 htf
  have hle := Finset.card_le_univ
    (insert v (H.neighborFinset v) ∪ (H.neighborFinset u0).erase v ∪
      (H.neighborFinset u1).erase v ∪ (H.neighborFinset u2).erase v ∪
      (H.neighborFinset u3).erase v)
  omega

-- Exact 2-ball decomposition for a 1-triangle vertex: |B_2(v)| = 15
private lemma ball2_decomp_oneTri [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H)
    {v : W} (hone : HasOneTriAt H v) :
    ∃ (a b c d : W),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      H.neighborFinset v = {a, b, c, d} ∧
      H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj a d ∧ ¬ H.Adj b c ∧ ¬ H.Adj b d ∧ ¬ H.Adj c d ∧
      (let A := ((H.neighborFinset a).erase v).erase b
       let B := ((H.neighborFinset b).erase v).erase a
       let C := (H.neighborFinset c).erase v
       let D := (H.neighborFinset d).erase v
       let B0 := insert v (H.neighborFinset v)
       A.card = 2 ∧ B.card = 2 ∧ C.card = 3 ∧ D.card = 3 ∧
       Disjoint B0 A ∧ Disjoint B0 B ∧ Disjoint B0 C ∧ Disjoint B0 D ∧
       Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
       Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
       (B0 ∪ A ∪ B ∪ C ∪ D).card = 15) := by
  obtain ⟨a, b, hva, hvb, hab, hno⟩ := hone
  have hab_ne : a ≠ b := H.ne_of_adj hab
  have ha_mem : a ∈ H.neighborFinset v := (mem_neighborFinset H v a).mpr hva
  have hb_mem : b ∈ (H.neighborFinset v).erase a :=
    Finset.mem_erase.mpr ⟨hab_ne.symm, (mem_neighborFinset H v b).mpr hvb⟩
  have hrem_card : (((H.neighborFinset v).erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
        card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨c, d, hcd_ne, hrem_eq⟩ := card_two_elems hrem_card
  have hc_in : c ∈ ((H.neighborFinset v).erase a).erase b := by rw [hrem_eq]; simp
  have hd_in : d ∈ ((H.neighborFinset v).erase a).erase b := by rw [hrem_eq]; simp
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc_in
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_in)
  have hvc : H.Adj v c := (mem_neighborFinset H v c).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_in))
  have hdb : d ≠ b := Finset.ne_of_mem_erase hd_in
  have hda : d ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd_in)
  have hvd : H.Adj v d := (mem_neighborFinset H v d).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_in))
  have hNv : H.neighborFinset v = {a, b, c, d} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      have hx_rem : x ∈ ({c, d} : Finset W) := by
        rw [← hrem_eq]
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_rem
      exact hx_rem.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))
    · rintro (rfl | rfl | rfl | rfl) <;> rw [mem_neighborFinset] <;> assumption
  have hnac : ¬ H.Adj a c := fun h => hcb (tri_unique_partner h4 hva hvb hvc hab h).symm
  have hnad : ¬ H.Adj a d := fun h => hdb (tri_unique_partner h4 hva hvb hvd hab h).symm
  have hnbc : ¬ H.Adj b c := fun h => hca (tri_unique_partner h4 hvb hva hvc hab.symm h).symm
  have hnbd : ¬ H.Adj b d := fun h => hda (tri_unique_partner h4 hvb hva hvd hab.symm h).symm
  have hncd : ¬ H.Adj c d := hno c d hvc hvd hca hcb
  refine ⟨a, b, c, d, hab_ne, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd_ne,
    hNv, hab, hnac, hnad, hnbc, hnbd, hncd, ?_⟩
  dsimp only
  have hA_card : (((H.neighborFinset a).erase v).erase b).card = 2 := by
    have hv_a : v ∈ H.neighborFinset a := (mem_neighborFinset H a v).mpr hva.symm
    have hb_a : b ∈ (H.neighborFinset a).erase v :=
      Finset.mem_erase.mpr ⟨(H.ne_of_adj hvb).symm, (mem_neighborFinset H a b).mpr hab⟩
    rw [Finset.card_erase_of_mem hb_a, Finset.card_erase_of_mem hv_a,
        card_neighborFinset_eq_degree, hdeg a]
  have hB_card : (((H.neighborFinset b).erase v).erase a).card = 2 := by
    have hv_b : v ∈ H.neighborFinset b := (mem_neighborFinset H b v).mpr hvb.symm
    have ha_b : a ∈ (H.neighborFinset b).erase v :=
      Finset.mem_erase.mpr ⟨(H.ne_of_adj hva).symm, (mem_neighborFinset H b a).mpr hab.symm⟩
    rw [Finset.card_erase_of_mem ha_b, Finset.card_erase_of_mem hv_b,
        card_neighborFinset_eq_degree, hdeg b]
  have hC_card : ((H.neighborFinset c).erase v).card = 3 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset H c v).mpr hvc.symm),
        card_neighborFinset_eq_degree, hdeg c]
  have hD_card : ((H.neighborFinset d).erase v).card = 3 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset H d v).mpr hvd.symm),
        card_neighborFinset_eq_degree, hdeg d]
  have hdisj_B0A : Disjoint (insert v (H.neighborFinset v)) (((H.neighborFinset a).erase v).erase b) := by
    rw [Finset.disjoint_left]
    intro x hx hxA
    have hxb : x ≠ b := Finset.ne_of_mem_erase hxA
    have hxv : x ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxA)
    have hax : H.Adj a x := (mem_neighborFinset H a x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxA))
    rw [Finset.mem_insert, hNv] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hxv rfl
    · exact H.ne_of_adj hax rfl
    · exact hxb rfl
    · exact hnac hax
    · exact hnad hax
  have hdisj_B0B : Disjoint (insert v (H.neighborFinset v)) (((H.neighborFinset b).erase v).erase a) := by
    rw [Finset.disjoint_left]
    intro x hx hxB
    have hxa : x ≠ a := Finset.ne_of_mem_erase hxB
    have hxv : x ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxB)
    have hbx : H.Adj b x := (mem_neighborFinset H b x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxB))
    rw [Finset.mem_insert, hNv] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hxv rfl
    · exact hxa rfl
    · exact H.ne_of_adj hbx rfl
    · exact hnbc hbx
    · exact hnbd hbx
  have hdisj_B0C : Disjoint (insert v (H.neighborFinset v)) ((H.neighborFinset c).erase v) := by
    rw [Finset.disjoint_left]
    intro x hx hxC
    have hxv : x ≠ v := Finset.ne_of_mem_erase hxC
    have hcx : H.Adj c x := (mem_neighborFinset H c x).mp (Finset.mem_of_mem_erase hxC)
    rw [Finset.mem_insert, hNv] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hxv rfl
    · exact hnac hcx.symm
    · exact hnbc hcx.symm
    · exact H.ne_of_adj hcx rfl
    · exact hncd hcx
  have hdisj_B0D : Disjoint (insert v (H.neighborFinset v)) ((H.neighborFinset d).erase v) := by
    rw [Finset.disjoint_left]
    intro x hx hxD
    have hxv : x ≠ v := Finset.ne_of_mem_erase hxD
    have hdx : H.Adj d x := (mem_neighborFinset H d x).mp (Finset.mem_of_mem_erase hxD)
    rw [Finset.mem_insert, hNv] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hxv rfl
    · exact hnad hdx.symm
    · exact hnbd hdx.symm
    · exact hncd hdx.symm
    · exact H.ne_of_adj hdx rfl
  have hdisj_pair : ∀ x y, H.Adj v x → H.Adj v y → x ≠ y →
      Disjoint ((H.neighborFinset x).erase v) ((H.neighborFinset y).erase v) :=
    fun x y hvx hvy hxy => by
      rw [Finset.disjoint_left]
      intro w hwx hwy
      rcases c4_elim h4 hvx ((mem_neighborFinset H x w).mp (Finset.mem_of_mem_erase hwx))
        ((mem_neighborFinset H y w).mp (Finset.mem_of_mem_erase hwy)).symm hvy.symm with h | h
      · exact (Finset.ne_of_mem_erase hwx) h.symm
      · exact hxy h
  have hAB : Disjoint (((H.neighborFinset a).erase v).erase b) (((H.neighborFinset b).erase v).erase a) :=
    (hdisj_pair a b hva hvb hab_ne).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hAC : Disjoint (((H.neighborFinset a).erase v).erase b) ((H.neighborFinset c).erase v) :=
    (hdisj_pair a c hva hvc hca.symm).mono (Finset.erase_subset _ _) (Finset.Subset.refl _)
  have hAD : Disjoint (((H.neighborFinset a).erase v).erase b) ((H.neighborFinset d).erase v) :=
    (hdisj_pair a d hva hvd hda.symm).mono (Finset.erase_subset _ _) (Finset.Subset.refl _)
  have hBC : Disjoint (((H.neighborFinset b).erase v).erase a) ((H.neighborFinset c).erase v) :=
    (hdisj_pair b c hvb hvc hcb.symm).mono (Finset.erase_subset _ _) (Finset.Subset.refl _)
  have hBD : Disjoint (((H.neighborFinset b).erase v).erase a) ((H.neighborFinset d).erase v) :=
    (hdisj_pair b d hvb hvd hdb.symm).mono (Finset.erase_subset _ _) (Finset.Subset.refl _)
  have hCD : Disjoint ((H.neighborFinset c).erase v) ((H.neighborFinset d).erase v) :=
    hdisj_pair c d hvc hvd hcd_ne
  have hB0_card : (insert v (H.neighborFinset v)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by rw [mem_neighborFinset]; exact fun h => H.ne_of_adj h rfl),
        card_neighborFinset_eq_degree, hdeg v]
  have hcard15 :
      (insert v (H.neighborFinset v) ∪ ((H.neighborFinset a).erase v).erase b ∪
        ((H.neighborFinset b).erase v).erase a ∪ (H.neighborFinset c).erase v ∪
        (H.neighborFinset d).erase v).card = 15 := by
    have d1 : Disjoint (insert v (H.neighborFinset v) ∪ ((H.neighborFinset a).erase v).erase b)
        (((H.neighborFinset b).erase v).erase a) :=
      Finset.disjoint_union_left.mpr ⟨hdisj_B0B, hAB⟩
    have d2 : Disjoint (insert v (H.neighborFinset v) ∪ ((H.neighborFinset a).erase v).erase b ∪
        ((H.neighborFinset b).erase v).erase a) ((H.neighborFinset c).erase v) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_B0C, hAC⟩, hBC⟩
    have d3 : Disjoint (insert v (H.neighborFinset v) ∪ ((H.neighborFinset a).erase v).erase b ∪
        ((H.neighborFinset b).erase v).erase a ∪ (H.neighborFinset c).erase v)
        ((H.neighborFinset d).erase v) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_B0D, hAD⟩, hBD⟩, hCD⟩
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
        Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint hdisj_B0A,
        hB0_card, hA_card, hB_card, hC_card, hD_card]
  exact ⟨hA_card, hB_card, hC_card, hD_card, hdisj_B0A, hdisj_B0B, hdisj_B0C, hdisj_B0D,
    hAB, hAC, hAD, hBC, hBD, hCD, hcard15⟩

private lemma ball2_card_oneTri [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H)
    {v : W} (hone : HasOneTriAt H v) : 15 ≤ Fintype.card W := by
  obtain ⟨a, b, c, d, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h15⟩ :=
    ball2_decomp_oneTri H hdeg h4 hone
  have hle := Finset.card_le_univ
    (insert v (H.neighborFinset v) ∪ ((H.neighborFinset a).erase v).erase b ∪
      ((H.neighborFinset b).erase v).erase a ∪ (H.neighborFinset c).erase v ∪
      (H.neighborFinset d).erase v)
  omega

private def triSet [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] : Finset (Finset W) :=
  (Finset.univ.powersetCard 3).filter (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → H.Adj x y)

private lemma mem_triSet [DecidableEq W] {t : Finset W} :
    t ∈ triSet H ↔ t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → H.Adj x y := by
  simp [triSet, Finset.mem_powersetCard]

private lemma two_tri_incident_card [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H)
    {v : W} (htwo : HasTwoTriAt H v) :
    ∃ t1 t2 : Finset W, t1 ≠ t2 ∧ t1 ∈ triSet H ∧ t2 ∈ triSet H ∧
      ((triSet H).filter (fun t => v ∈ t)) = {t1, t2} := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hva, hvb, hvc, hvd, eab, ecd⟩ := htwo
  have hva_ne : v ≠ a := H.ne_of_adj hva
  have hvb_ne : v ≠ b := H.ne_of_adj hvb
  have hvc_ne : v ≠ c := H.ne_of_adj hvc
  have hvd_ne : v ≠ d := H.ne_of_adj hvd
  have hNv : H.neighborFinset v = {a, b, c, d} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [card_neighborFinset_eq_degree, hdeg v,
          Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  have ht1 : ({v, a, b} : Finset W) ∈ triSet H := by
    rw [mem_triSet]
    refine ⟨by simp [Finset.card_insert_of_notMem, hva_ne, hvb_ne, hab], ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact hva | exact hva.symm | exact hvb | exact hvb.symm
            | exact eab | exact eab.symm
  have ht2 : ({v, c, d} : Finset W) ∈ triSet H := by
    rw [mem_triSet]
    refine ⟨by simp [Finset.card_insert_of_notMem, hvc_ne, hvd_ne, hcd], ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact hvc | exact hvc.symm | exact hvd | exact hvd.symm
            | exact ecd | exact ecd.symm
  have hne12 : ({v, a, b} : Finset W) ≠ {v, c, d} := by
    intro h
    have : a ∈ ({v, c, d} : Finset W) := h ▸ (by simp)
    simp [hva_ne.symm, hac, had] at this
  refine ⟨{v, a, b}, {v, c, d}, hne12, ht1, ht2, ?_⟩
  ext t
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ht_mem, hvt⟩
    rw [mem_triSet] at ht_mem
    have hrem : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, ht_mem.1]
    obtain ⟨x, y, hxy, hrem_eq⟩ := card_two_elems hrem
    have hx_in : x ∈ t.erase v := by rw [hrem_eq]; simp
    have hy_in : y ∈ t.erase v := by rw [hrem_eq]; simp
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx_in
    have hyv : y ≠ v := Finset.ne_of_mem_erase hy_in
    have hxt : x ∈ t := Finset.mem_of_mem_erase hx_in
    have hyt : y ∈ t := Finset.mem_of_mem_erase hy_in
    have hvx : H.Adj v x := ht_mem.2 v hvt x hxt hxv.symm
    have hvy : H.Adj v y := ht_mem.2 v hvt y hyt hyv.symm
    have exy : H.Adj x y := ht_mem.2 x hxt y hyt hxy
    have hxN : x ∈ ({a, b, c, d} : Finset W) := by rw [← hNv, mem_neighborFinset]; exact hvx
    have ht_eq : t = {v, x, y} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_cases hzv : z = v
        · exact Or.inl hzv
        have hz' : z ∈ ({x, y} : Finset W) := by rw [← hrem_eq]; exact Finset.mem_erase.mpr ⟨hzv, hz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        exact hz'.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
      · rintro (rfl | rfl | rfl) <;> assumption
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
    rcases hxN with rfl | rfl | rfl | rfl
    · have hy_eq : y = b := (tri_unique_partner h4 hva hvb hvy eab exy).symm
      subst hy_eq; exact Or.inl ht_eq
    · have hy_eq : y = a := (tri_unique_partner h4 hvb hva hvy eab.symm exy).symm
      subst hy_eq; left; rw [ht_eq]; ext z; simp; tauto
    · have hy_eq : y = d := (tri_unique_partner h4 hvc hvd hvy ecd exy).symm
      subst hy_eq; exact Or.inr ht_eq
    · have hy_eq : y = c := (tri_unique_partner h4 hvd hvc hvy ecd.symm exy).symm
      subst hy_eq; right; rw [ht_eq]; ext z; simp; tauto
  · rintro (rfl | rfl)
    · exact ⟨ht1, by simp⟩
    · exact ⟨ht2, by simp⟩

private lemma two_tri_double_count [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H)
    (hall : ∀ v, HasTwoTriAt H v) :
    3 * (triSet H).card = 2 * Fintype.card W := by
  have h1 : ∑ t ∈ triSet H, t.card = 3 * (triSet H).card := by
    have : ∀ t ∈ triSet H, t.card = 3 := fun t ht => ((mem_triSet H).mp ht).1
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ v : W, ((triSet H).filter (fun t => v ∈ t)).card = 2 * Fintype.card W := by
    have : ∀ v ∈ (Finset.univ : Finset W), ((triSet H).filter (fun t => v ∈ t)).card = 2 := by
      intro v _
      obtain ⟨t1, t2, hne, _, _, heq⟩ := two_tri_incident_card H hdeg h4 (hall v)
      rw [heq, Finset.card_pair hne]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hcomm : ∑ t ∈ triSet H, t.card = ∑ v : W, ((triSet H).filter (fun t => v ∈ t)).card := by
    have lhs : ∑ t ∈ triSet H, t.card = ∑ t ∈ triSet H, ∑ v : W, if v ∈ t then 1 else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [Finset.sum_boole]
    have rhs : ∑ v : W, ((triSet H).filter (fun t => v ∈ t)).card =
        ∑ v : W, ∑ t ∈ triSet H, if v ∈ t then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [Finset.sum_boole]
    rw [lhs, rhs, Finset.sum_comm]
  omega

-- Result 1: n = 13 and n = 14 are impossible
private lemma card_ge_15 [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H)
    (hn : 13 ≤ Fintype.card W) : 15 ≤ Fintype.card W := by
  by_contra hlt
  have hle14 : Fintype.card W ≤ 14 := by omega
  have hall : ∀ v, HasTwoTriAt H v := fun v => by
    rcases classify_vertex H hdeg h4 v with h0 | h1 | h2
    · have := ball2_card_triFree H hdeg h4 h0; omega
    · have := ball2_card_oneTri H hdeg h4 h1; omega
    · exact h2
  have hdc := two_tri_double_count H hdeg h4 hall
  omega

private lemma tri_inter_le_one [DecidableEq W] (h4 : ¬ cycleGraph 4 ⊑ H)
    {t1 t2 : Finset W} (h1 : t1 ∈ triSet H) (h2 : t2 ∈ triSet H) (hne : t1 ≠ t2)
    {x y : W} (hx1 : x ∈ t1) (hx2 : x ∈ t2) (hy1 : y ∈ t1) (hy2 : y ∈ t2) : x = y := by
  by_contra hxy
  rw [mem_triSet] at h1 h2
  have hr1 : ((t1.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy1⟩),
        Finset.card_erase_of_mem hx1, h1.1]
  have hr2 : ((t2.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy2⟩),
        Finset.card_erase_of_mem hx2, h2.1]
  obtain ⟨z1, hz1_eq⟩ := Finset.card_eq_one.mp hr1
  obtain ⟨z2, hz2_eq⟩ := Finset.card_eq_one.mp hr2
  have hz1_in : z1 ∈ (t1.erase x).erase y := by rw [hz1_eq]; simp
  have hz2_in : z2 ∈ (t2.erase x).erase y := by rw [hz2_eq]; simp
  have hz1y : z1 ≠ y := Finset.ne_of_mem_erase hz1_in
  have hz1x : z1 ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz1_in)
  have hz1t1 : z1 ∈ t1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz1_in)
  have hz2y : z2 ≠ y := Finset.ne_of_mem_erase hz2_in
  have hz2x : z2 ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz2_in)
  have hz2t2 : z2 ∈ t2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz2_in)
  rcases c4_elim h4 (h1.2 x hx1 z1 hz1t1 hz1x.symm) (h1.2 z1 hz1t1 y hy1 hz1y)
    (h2.2 y hy2 z2 hz2t2 hz2y.symm) (h2.2 z2 hz2t2 x hx2 hz2x) with h | h
  · exact hxy h
  · subst h
    apply hne
    ext w
    constructor
    · intro hw
      by_cases hwx : w = x; · exact hwx ▸ hx2
      by_cases hwy : w = y; · exact hwy ▸ hy2
      have : w ∈ (t1.erase x).erase y := Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hw⟩⟩
      rw [hz1_eq, Finset.mem_singleton] at this
      exact this ▸ hz2t2
    · intro hw
      by_cases hwx : w = x; · exact hwx ▸ hx1
      by_cases hwy : w = y; · exact hwy ▸ hy1
      have : w ∈ (t2.erase x).erase y := Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hw⟩⟩
      rw [hz2_eq, Finset.mem_singleton] at this
      exact this ▸ hz1t1

-- Result 2: Every everywhere-2-triangle 4-regular C4-free graph on 9 <= n <= 20 has an explicit C8
private lemma cycle8_of_all_two_tri [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H)
    (hn : 9 ≤ Fintype.card W) (hmax : Fintype.card W ≤ 20)
    (hall : ∀ v, HasTwoTriAt H v) : cycleGraph 8 ⊑ H := by
  classical
  have hdc := two_tri_double_count H hdeg h4 hall
  set T := triSet H
  have hT_le : T.card ≤ 13 := by omega
  have hT_pos : 0 < T.card := by omega
  have hother : ∀ t ∈ T, ∀ v ∈ t, ∃! s ∈ T, s ≠ t ∧ v ∈ s := by
    intro t ht v hvt
    obtain ⟨t1, t2, hne, ht1, ht2, hfilt⟩ := two_tri_incident_card H hdeg h4 (hall v)
    have ht_in : t ∈ ({t1, t2} : Finset (Finset W)) := by
      rw [← hfilt, Finset.mem_filter]; exact ⟨ht, hvt⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
    rcases ht_in with ht1_eq | ht2_eq
    · refine ⟨t2, ⟨ht2, by rw [ht1_eq]; exact hne.symm, ?_⟩, ?_⟩
      · have h2m : t2 ∈ (triSet H).filter (fun s => v ∈ s) := by rw [hfilt]; simp
        exact (Finset.mem_filter.mp h2m).2
      · rintro s ⟨hsT, hsne, hvs⟩
        have hs_in : s ∈ ({t1, t2} : Finset (Finset W)) := by
          rw [← hfilt, Finset.mem_filter]; exact ⟨hsT, hvs⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
        rw [ht1_eq] at hsne
        exact hs_in.resolve_left hsne
    · refine ⟨t1, ⟨ht1, by rw [ht2_eq]; exact hne, ?_⟩, ?_⟩
      · have h1m : t1 ∈ (triSet H).filter (fun s => v ∈ s) := by rw [hfilt]; simp
        exact (Finset.mem_filter.mp h1m).2
      · rintro s ⟨hsT, hsne, hvs⟩
        have hs_in : s ∈ ({t1, t2} : Finset (Finset W)) := by
          rw [← hfilt, Finset.mem_filter]; exact ⟨hsT, hvs⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
        rw [ht2_eq] at hsne
        exact hs_in.resolve_right hsne
  let QAdj : Finset W → Finset W → Prop :=
    fun s t => s ∈ T ∧ t ∈ T ∧ s ≠ t ∧ (s ∩ t).Nonempty
  have hQ_symm : ∀ s t, QAdj s t → QAdj t s := by
    rintro s t ⟨hs, ht, hne, ⟨v, hv⟩⟩
    exact ⟨ht, hs, hne.symm, ⟨v, by rwa [Finset.inter_comm]⟩⟩
  have h_no_three : ∀ v t1 t2 t3, t1 ∈ T → t2 ∈ T → t3 ∈ T →
      v ∈ t1 → v ∈ t2 → v ∈ t3 → t1 = t2 ∨ t1 = t3 ∨ t2 = t3 := by
    intro v t1 t2 t3 h1 h2 h3 hv1 hv2 hv3
    obtain ⟨s1, s2, _, _, _, hfilt⟩ := two_tri_incident_card H hdeg h4 (hall v)
    have m1 : t1 ∈ ({s1, s2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨h1, hv1⟩
    have m2 : t2 ∈ ({s1, s2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨h2, hv2⟩
    have m3 : t3 ∈ ({s1, s2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨h3, hv3⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> rcases m3 with rfl | rfl <;> tauto
  have hQ_c3 : ∀ t1 t2 t3, QAdj t1 t2 → QAdj t2 t3 → QAdj t3 t1 → False := by
    rintro t1 t2 t3 ⟨h1, h2, hne12, ⟨v0, hv0⟩⟩ ⟨_, h3, hne23, ⟨v1, hv1⟩⟩ ⟨_, _, hne31, ⟨v2, hv2⟩⟩
    rw [Finset.mem_inter] at hv0 hv1 hv2
    have hv01 : v0 ≠ v1 := by
      intro h; subst h
      rcases h_no_three v0 t1 t2 t3 h1 h2 h3 hv0.1 hv0.2 hv1.2 with e | e | e
      · exact hne12 e
      · exact hne31 e.symm
      · exact hne23 e
    have hv12 : v1 ≠ v2 := by
      intro h; subst h
      rcases h_no_three v1 t1 t2 t3 h1 h2 h3 hv2.2 hv1.1 hv1.2 with e | e | e
      · exact hne12 e
      · exact hne31 e.symm
      · exact hne23 e
    have hv20 : v2 ≠ v0 := by
      intro h; subst h
      rcases h_no_three v2 t1 t2 t3 h1 h2 h3 hv0.1 hv0.2 hv2.1 with e | e | e
      · exact hne12 e
      · exact hne31 e.symm
      · exact hne23 e
    have e01 : H.Adj v0 v1 := ((mem_triSet H).mp h2).2 v0 hv0.2 v1 hv1.1 hv01
    have e12 : H.Adj v1 v2 := ((mem_triSet H).mp h3).2 v1 hv1.2 v2 hv2.1 hv12
    have e20 : H.Adj v2 v0 := ((mem_triSet H).mp h1).2 v2 hv2.2 v0 hv0.1 hv20
    have htri' : ({v0, v1, v2} : Finset W) ∈ T := by
      rw [mem_triSet]
      refine ⟨by simp [Finset.card_insert_of_notMem, hv01, hv20.symm, hv12], ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | exact e01 | exact e01.symm | exact e12 | exact e12.symm
              | exact e20 | exact e20.symm
    have heq : ({v0, v1, v2} : Finset W) = t2 := by
      by_contra hne
      exact hv01 (tri_inter_le_one H h4 htri' h2 hne (by simp) hv0.2 (by simp) hv1.1)
    have hv2_in_t2 : v2 ∈ t2 := heq ▸ (by simp)
    rcases h_no_three v2 t1 t2 t3 h1 h2 h3 hv2.2 hv2_in_t2 hv2.1 with e | e | e
    · exact hne12 e
    · exact hne31 e.symm
    · exact hne23 e
  have hQ_c4 : ∀ t0 t1 t2 t3, QAdj t0 t1 → QAdj t1 t2 → QAdj t2 t3 → QAdj t3 t0 →
      t0 = t2 ∨ t1 = t3 := by
    rintro t0 t1 t2 t3 ⟨h0, h1, h01, ⟨v0, hv0⟩⟩ ⟨_, h2, h12, ⟨v1, hv1⟩⟩
      ⟨_, h3, h23, ⟨v2, hv2⟩⟩ ⟨_, _, h30, ⟨v3, hv3⟩⟩
    by_contra h
    push_neg at h
    rcases h with ⟨h02, h13⟩
    rw [Finset.mem_inter] at hv0 hv1 hv2 hv3
    have hv01 : v0 ≠ v1 := by
      intro e; subst e
      rcases h_no_three v0 t0 t1 t2 h0 h1 h2 hv0.1 hv0.2 hv1.2 with a | a | a
      · exact h01 a
      · exact h02 a
      · exact h12 a
    have hv12 : v1 ≠ v2 := by
      intro e; subst e
      rcases h_no_three v1 t1 t2 t3 h1 h2 h3 hv1.1 hv1.2 hv2.2 with a | a | a
      · exact h12 a
      · exact h13 a
      · exact h23 a
    have hv23 : v2 ≠ v3 := by
      intro e; subst e
      rcases h_no_three v2 t2 t3 t0 h2 h3 h0 hv2.1 hv2.2 hv3.2 with a | a | a
      · exact h23 a
      · exact h02 a.symm
      · exact h30 a
    have hv30 : v3 ≠ v0 := by
      intro e; subst e
      rcases h_no_three v3 t3 t0 t1 h3 h0 h1 hv3.1 hv3.2 hv0.2 with a | a | a
      · exact h30 a
      · exact h13 a.symm
      · exact h01 a
    have e01 : H.Adj v0 v1 := ((mem_triSet H).mp h1).2 v0 hv0.2 v1 hv1.1 hv01
    have e12 : H.Adj v1 v2 := ((mem_triSet H).mp h2).2 v1 hv1.2 v2 hv2.1 hv12
    have e23 : H.Adj v2 v3 := ((mem_triSet H).mp h3).2 v2 hv2.2 v3 hv3.1 hv23
    have e30 : H.Adj v3 v0 := ((mem_triSet H).mp h0).2 v3 hv3.2 v0 hv0.1 hv30
    rcases c4_elim h4 e01 e12 e23 e30 with e | e
    · subst e
      rcases h_no_three v0 t0 t1 t2 h0 h1 h2 hv0.1 hv0.2 hv2.1 with a | a | a
      · exact h01 a
      · exact h02 a
      · exact h12 a
    · subst e
      rcases h_no_three v1 t1 t2 t3 h1 h2 h3 hv1.1 hv1.2 hv3.1 with a | a | a
      · exact h12 a
      · exact h13 a
      · exact h23 a
  let QN : Finset W → Finset (Finset W) := fun t => T.filter (fun s => QAdj t s)
  have hQN_card : ∀ t ∈ T, (QN t).card = 3 := by
    intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, ht_eq⟩ := card_three_elems ((mem_triSet H).mp ht).1
    obtain ⟨sx, ⟨hsxT, hsxne, hxsx⟩, hsxu⟩ := hother t ht x (by rw [ht_eq]; simp)
    obtain ⟨sy, ⟨hsyT, hsyne, hysy⟩, hsyu⟩ := hother t ht y (by rw [ht_eq]; simp)
    obtain ⟨sz, ⟨hszT, hszne, hzsz⟩, hszu⟩ := hother t ht z (by rw [ht_eq]; simp)
    have hxy_s : sx ≠ sy := fun e => by
      subst e
      exact hxy (tri_inter_le_one H h4 ht hsxT hsxne.symm (by rw [ht_eq]; simp) hxsx (by rw [ht_eq]; simp) hysy)
    have hxz_s : sx ≠ sz := fun e => by
      subst e
      exact hxz (tri_inter_le_one H h4 ht hsxT hsxne.symm (by rw [ht_eq]; simp) hxsx (by rw [ht_eq]; simp) hzsz)
    have hyz_s : sy ≠ sz := fun e => by
      subst e
      exact hyz (tri_inter_le_one H h4 ht hsyT hsyne.symm (by rw [ht_eq]; simp) hysy (by rw [ht_eq]; simp) hzsz)
    have hQN_eq : QN t = {sx, sy, sz} := by
      ext s
      simp only [QN, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsT, _, _, hne, ⟨w, hw⟩⟩
        rw [Finset.mem_inter, ht_eq] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw.1 with rfl | rfl | rfl
        · exact Or.inl (hsxu s ⟨hsT, hne.symm, hw.2⟩)
        · exact Or.inr (Or.inl (hsyu s ⟨hsT, hne.symm, hw.2⟩))
        · exact Or.inr (Or.inr (hszu s ⟨hsT, hne.symm, hw.2⟩))
      · rintro (rfl | rfl | rfl)
        · exact ⟨hsxT, ht, hsxT, hsxne.symm, ⟨x, Finset.mem_inter.mpr ⟨by rw [ht_eq]; simp, hxsx⟩⟩⟩
        · exact ⟨hsyT, ht, hsyT, hsyne.symm, ⟨y, Finset.mem_inter.mpr ⟨by rw [ht_eq]; simp, hysy⟩⟩⟩
        · exact ⟨hszT, ht, hszT, hszne.symm, ⟨z, Finset.mem_inter.mpr ⟨by rw [ht_eq]; simp, hzsz⟩⟩⟩
    rw [hQN_eq, Finset.card_insert_of_notMem (by simp [hxy_s, hxz_s]), Finset.card_pair hyz_s]
  obtain ⟨t0, ht0⟩ := Finset.card_pos.mp hT_pos
  set N1 := QN t0
  have hN1_card : N1.card = 3 := hQN_card t0 ht0
  obtain ⟨s1, s2, s3, hs12, hs13, hs23, hN1_eq⟩ := card_three_elems hN1_card
  have hs_adj : ∀ s ∈ ({s1, s2, s3} : Finset (Finset W)), QAdj t0 s := fun s hs =>
    (Finset.mem_filter.mp (hN1_eq ▸ hs)).2
  have ha1 : QAdj t0 s1 := hs_adj s1 (by simp)
  have ha2 : QAdj t0 s2 := hs_adj s2 (by simp)
  have ha3 : QAdj t0 s3 := hs_adj s3 (by simp)
  let B : Finset W → Finset (Finset W) := fun s => (QN s).erase t0
  have hB_card : ∀ s, QAdj t0 s → (B s).card = 2 := fun s has => by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ht0, hQ_symm t0 s has⟩), hQN_card s has.2.1]
  have hB_disj_t0 : ∀ s, t0 ∉ B s := fun s h => (Finset.ne_of_mem_erase h) rfl
  have hB_disj_N1 : ∀ s, QAdj t0 s → Disjoint N1 (B s) := fun s has => by
    rw [Finset.disjoint_left]
    intro u hu huB
    exact hQ_c3 t0 s u has (Finset.mem_filter.mp (Finset.mem_of_mem_erase huB)).2
      (hQ_symm t0 u (Finset.mem_filter.mp hu).2)
  have hB_disj_B : ∀ x y, QAdj t0 x → QAdj t0 y → x ≠ y → Disjoint (B x) (B y) :=
    fun x y hax hay hxy => by
      rw [Finset.disjoint_left]
      intro u hux huy
      rcases hQ_c4 t0 x u y hax (Finset.mem_filter.mp (Finset.mem_of_mem_erase hux)).2
        (hQ_symm y u (Finset.mem_filter.mp (Finset.mem_of_mem_erase huy)).2)
        (hQ_symm t0 y hay) with e | e
      · exact (Finset.ne_of_mem_erase hux) e.symm
      · exact hxy e
  set N2 := B s1 ∪ B s2 ∪ B s3
  have hN2_card : N2.card = 6 := by
    have d12 : Disjoint (B s1) (B s2) := hB_disj_B s1 s2 ha1 ha2 hs12
    have d123 : Disjoint (B s1 ∪ B s2) (B s3) :=
      Finset.disjoint_union_left.mpr ⟨hB_disj_B s1 s3 ha1 ha3 hs13, hB_disj_B s2 s3 ha2 ha3 hs23⟩
    rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12,
        hB_card s1 ha1, hB_card s2 ha2, hB_card s3 ha3]
  have ht0_notN1 : t0 ∉ N1 := fun h => (Finset.mem_filter.mp h).2.2.2.1 rfl
  have hdisj_root_N2 : Disjoint (insert t0 N1) N2 := by
    rw [Finset.disjoint_insert_left]
    refine ⟨?_, ?_⟩
    · simp only [N2, Finset.mem_union, not_or]
      exact ⟨⟨hB_disj_t0 s1, hB_disj_t0 s2⟩, hB_disj_t0 s3⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hB_disj_N1 s1 ha1, hB_disj_N1 s2 ha2⟩, hB_disj_N1 s3 ha3⟩
  set B2Q := insert t0 N1 ∪ N2
  have hB2Q_sub : B2Q ⊆ T := by
    intro u hu
    simp only [B2Q, N2, Finset.mem_union, Finset.mem_insert] at hu
    rcases hu with (rfl | hu) | ((hu | hu) | hu)
    · exact ht0
    · exact (Finset.mem_filter.mp hu).1
    · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).1
    · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).1
    · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).1
  have hB2Q_card : B2Q.card = 10 := by
    rw [Finset.card_union_of_disjoint hdisj_root_N2,
        Finset.card_insert_of_notMem ht0_notN1, hN1_card, hN2_card]
  set RQ := T \ B2Q
  have hRQ_card : RQ.card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset hB2Q_sub, hB2Q_card]; omega
  have hN2_out : ∀ u ∈ N2, ((QN u) ∩ (N2 ∪ RQ)).card = 2 := by
    intro u hu
    have hu_in_B : ∃ s ∈ N1, u ∈ B s := by
      simp only [N2, Finset.mem_union] at hu
      rcases hu with (h | h) | h
      · exact ⟨s1, by rw [hN1_eq]; simp, h⟩
      · exact ⟨s2, by rw [hN1_eq]; simp, h⟩
      · exact ⟨s3, by rw [hN1_eq]; simp, h⟩
    obtain ⟨s, hsN1, huBs⟩ := hu_in_B
    have has : QAdj t0 s := (Finset.mem_filter.mp hsN1).2
    have hsu : QAdj s u := (Finset.mem_filter.mp (Finset.mem_of_mem_erase huBs)).2
    have h_eq : (QN u) ∩ (N2 ∪ RQ) = (QN u).erase s := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase, RQ, Finset.mem_sdiff]
      constructor
      · rintro ⟨hwQ, hwN2 | ⟨_, hwNotB2⟩⟩
        · refine ⟨?_, hwQ⟩
          rintro rfl
          exact Finset.disjoint_left.mp hdisj_root_N2 (Finset.mem_insert_of_mem hsN1) hwN2
        · refine ⟨?_, hwQ⟩
          rintro rfl
          exact hwNotB2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem hsN1))
      · rintro ⟨hws, hwQ⟩
        refine ⟨hwQ, ?_⟩
        have hwT : w ∈ T := (Finset.mem_filter.mp hwQ).1
        have huw : QAdj u w := (Finset.mem_filter.mp hwQ).2
        by_cases hwB2 : w ∈ B2Q
        · left
          simp only [B2Q, Finset.mem_union, Finset.mem_insert] at hwB2
          rcases hwB2 with (hw0 | hwN1) | hwN2
          · rw [hw0] at huw; exact (hQ_c3 t0 s u has hsu huw).elim
          · rcases hQ_c4 t0 s u w has hsu huw (hQ_symm t0 w (Finset.mem_filter.mp hwN1).2) with e | e
            · exact ((Finset.ne_of_mem_erase huBs) e.symm).elim
            · exact (hws e.symm).elim
          · exact hwN2
        · exact Or.inr ⟨hwT, hwB2⟩
    rw [h_eq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨has.2.1, hQ_symm s u hsu⟩), hQN_card u hsu.2.1]
  have hsum_tot : ∑ u ∈ N2, ((QN u) ∩ N2).card + ∑ u ∈ N2, ((QN u) ∩ RQ).card = 12 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ u ∈ N2, ((QN u) ∩ N2).card + ((QN u) ∩ RQ).card = 2 := by
      intro u hu
      have hdisj_NR : Disjoint N2 RQ := by
        rw [Finset.disjoint_left]
        intro x hx hR
        exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_right _ hx)
      rw [← Finset.card_union_of_disjoint (hdisj_NR.mono Finset.inter_subset_right Finset.inter_subset_right),
          ← Finset.inter_union_distrib_left]
      exact hN2_out u hu
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hN2_card, smul_eq_mul]
  have hsum_R : ∑ u ∈ N2, ((QN u) ∩ RQ).card ≤ 9 := by
    have hcomm : ∑ u ∈ N2, ((QN u) ∩ RQ).card = ∑ r ∈ RQ, ((QN r) ∩ N2).card := by
      have lhs : ∑ u ∈ N2, ((QN u) ∩ RQ).card = ∑ u ∈ N2, ∑ r ∈ RQ, if QAdj u r then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_boole]; congr 1; ext r
        simp only [QN, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨⟨_, ha⟩, hr⟩ => ⟨hr, ha⟩, fun ⟨hr, ha⟩ => ⟨⟨(Finset.mem_sdiff.mp hr).1, ha⟩, hr⟩⟩
      have rhs : ∑ r ∈ RQ, ((QN r) ∩ N2).card = ∑ r ∈ RQ, ∑ u ∈ N2, if QAdj u r then 1 else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_boole]; congr 1; ext u
        simp only [QN, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨⟨_, ha⟩, hu⟩ => ⟨hu, hQ_symm r u ha⟩,
          fun ⟨hu, ha⟩ => ⟨⟨hB2Q_sub (Finset.mem_union_right _ hu), hQ_symm u r ha⟩, hu⟩⟩
      rw [lhs, rhs, Finset.sum_comm]
    rw [hcomm]
    calc ∑ r ∈ RQ, ((QN r) ∩ N2).card
        ≤ ∑ r ∈ RQ, 3 := Finset.sum_le_sum fun r hr => by
          calc ((QN r) ∩ N2).card ≤ (QN r).card := Finset.card_le_card Finset.inter_subset_left
            _ = 3 := hQN_card r (Finset.mem_sdiff.mp hr).1
      _ = RQ.card * 3 := by simp
      _ ≤ 9 := by omega
  have hpos_N2 : 0 < ∑ u ∈ N2, ((QN u) ∩ N2).card := by omega
  obtain ⟨u1, hu1N2, hu1_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos_N2)
  obtain ⟨u2, hu2_in⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu1_pos)
  rw [Finset.mem_inter] at hu2_in
  have hu12 : QAdj u1 u2 := (Finset.mem_filter.mp hu2_in.1).2
  have hu2N2 : u2 ∈ N2 := hu2_in.2
  have hparent : ∀ u ∈ N2, ∃ p ∈ N1, QAdj t0 p ∧ QAdj p u ∧ u ≠ t0 := by
    intro u hu
    simp only [N2, Finset.mem_union] at hu
    rcases hu with (h | h) | h
    · exact ⟨s1, by rw [hN1_eq]; simp, ha1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2, Finset.ne_of_mem_erase h⟩
    · exact ⟨s2, by rw [hN1_eq]; simp, ha2, (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2, Finset.ne_of_mem_erase h⟩
    · exact ⟨s3, by rw [hN1_eq]; simp, ha3, (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2, Finset.ne_of_mem_erase h⟩
  obtain ⟨p1, hp1N1, hap1, hp1u1, hu1t0⟩ := hparent u1 hu1N2
  obtain ⟨p2, hp2N1, hap2, hp2u2, hu2t0⟩ := hparent u2 hu2N2
  have hp12 : p1 ≠ p2 := fun e => by subst e; exact hQ_c3 p1 u1 u2 hp1u1 hu12 (hQ_symm p1 u2 hp2u2)
  have ht0p1 : t0 ≠ p1 := hap1.2.2.1
  have ht0p2 : t0 ≠ p2 := hap2.2.2.1
  have hp1u2 : p1 ≠ u2 := fun e => Finset.disjoint_left.mp hdisj_root_N2 (Finset.mem_insert_of_mem hp1N1) (e ▸ hu2N2)
  have hp2u1 : p2 ≠ u1 := fun e => Finset.disjoint_left.mp hdisj_root_N2 (Finset.mem_insert_of_mem hp2N1) (e ▸ hu1N2)
  have hp1u1_ne : p1 ≠ u1 := hp1u1.2.2.1
  have hp2u2_ne : p2 ≠ u2 := hp2u2.2.2.1
  have hu1u2_ne : u1 ≠ u2 := hu12.2.2.1
  obtain ⟨v0, hv0⟩ := hap1.2.2.2
  obtain ⟨v1, hv1⟩ := hp1u1.2.2.2
  obtain ⟨v2, hv2⟩ := hu12.2.2.2
  obtain ⟨v3, hv3⟩ := (hQ_symm p2 u2 hp2u2).2.2.2
  obtain ⟨v4, hv4⟩ := (hQ_symm t0 p2 hap2).2.2.2
  rw [Finset.mem_inter] at hv0 hv1 hv2 hv3 hv4
  have ht0T : t0 ∈ T := ht0
  have hp1T : p1 ∈ T := hap1.2.1
  have hu1T : u1 ∈ T := hp1u1.2.1
  have hu2T : u2 ∈ T := hu12.2.1
  have hp2T : p2 ∈ T := hap2.2.1
  have h5_disj : ∀ v ta tb tc, ta ∈ T → tb ∈ T → tc ∈ T →
      ta ≠ tb → ta ≠ tc → tb ≠ tc → v ∈ ta → v ∈ tb → v ∉ tc := by
    intro v ta tb tc ha hb hc hab hac hbc hva hvb hvc
    rcases h_no_three v ta tb tc ha hb hc hva hvb hvc with e | e | e
    · exact hab e
    · exact hac e
    · exact hbc e
  have hv01 : v0 ≠ v1 := fun e => h5_disj v0 t0 p1 u1 ht0T hp1T hu1T ht0p1 hu1t0.symm hp1u1_ne hv0.1 hv0.2 (e ▸ hv1.2)
  have hv12 : v1 ≠ v2 := fun e => h5_disj v1 p1 u1 u2 hp1T hu1T hu2T hp1u1_ne hp1u2 hu1u2_ne hv1.1 hv1.2 (e ▸ hv2.2)
  have hv23 : v2 ≠ v3 := fun e => h5_disj v2 u1 u2 p2 hu1T hu2T hp2T hu1u2_ne hp2u1.symm hp2u2_ne.symm hv2.1 hv2.2 (e ▸ hv3.2)
  have hv34 : v3 ≠ v4 := fun e => h5_disj v3 u2 p2 t0 hu2T hp2T ht0T hp2u2_ne.symm hu2t0 ht0p2.symm hv3.1 hv3.2 (e ▸ hv4.2)
  have hv40 : v4 ≠ v0 := fun e => h5_disj v4 p2 t0 p1 hp2T ht0T hp1T ht0p2.symm hp12.symm ht0p1 hv4.1 hv4.2 (e ▸ hv0.2)
  have hv02 : v0 ≠ v2 := fun e => h5_disj v0 t0 p1 u1 ht0T hp1T hu1T ht0p1 hu1t0.symm hp1u1_ne hv0.1 hv0.2 (e ▸ hv2.1)
  have hv03 : v0 ≠ v3 := fun e => h5_disj v0 t0 p1 p2 ht0T hp1T hp2T ht0p1 ht0p2 hp12 hv0.1 hv0.2 (e ▸ hv3.2)
  have hv13 : v1 ≠ v3 := fun e => h5_disj v1 p1 u1 u2 hp1T hu1T hu2T hp1u1_ne hp1u2 hu1u2_ne hv1.1 hv1.2 (e ▸ hv3.1)
  have hv14 : v1 ≠ v4 := fun e => h5_disj v1 p1 u1 t0 hp1T hu1T ht0T hp1u1_ne ht0p1.symm hu1t0 hv1.1 hv1.2 (e ▸ hv4.2)
  have hv24 : v2 ≠ v4 := fun e => h5_disj v2 u1 u2 p2 hu1T hu2T hp2T hu1u2_ne hp2u1.symm hp2u2_ne.symm hv2.1 hv2.2 (e ▸ hv4.1)
  have hw_ex : ∀ t ∈ T, ∀ x y, x ∈ t → y ∈ t → x ≠ y → ∃ w ∈ t, w ≠ x ∧ w ≠ y := by
    intro t ht x y hxt hyt hxy
    have hc : ((t.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyt⟩),
          Finset.card_erase_of_mem hxt, ((mem_triSet H).mp ht).1]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((t.erase x).erase y).card)
    exact ⟨w, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw),
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩
  obtain ⟨w1, hw1p1, hw1v0, hw1v1⟩ := hw_ex p1 hp1T v0 v1 hv0.2 hv1.1 hv01
  obtain ⟨w2, hw2u1, hw2v1, hw2v2⟩ := hw_ex u1 hu1T v1 v2 hv1.2 hv2.1 hv12
  obtain ⟨w3, hw3u2, hw3v2, hw3v3⟩ := hw_ex u2 hu2T v2 v3 hv2.2 hv3.1 hv23
  have hw1_not : ∀ x, x ∈ ({v0, v1, v2, v3, v4} : Finset W) → w1 ≠ x := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hw1v0
    · exact hw1v1
    · intro e; exact h5_disj w1 u1 u2 p1 hu1T hu2T hp1T hu1u2_ne hp1u1_ne.symm hp1u2.symm (e ▸ hv2.1) (e ▸ hv2.2) hw1p1
    · intro e; exact h5_disj w1 u2 p2 p1 hu2T hp2T hp1T hp2u2_ne.symm hp1u2.symm hp12.symm (e ▸ hv3.1) (e ▸ hv3.2) hw1p1
    · intro e; exact h5_disj w1 p2 t0 p1 hp2T ht0T hp1T ht0p2.symm hp12.symm ht0p1 (e ▸ hv4.1) (e ▸ hv4.2) hw1p1
  have hw2_not : ∀ x, x ∈ ({v0, v1, v2, v3, v4} : Finset W) → w2 ≠ x := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · intro e; exact h5_disj w2 t0 p1 u1 ht0T hp1T hu1T ht0p1 hu1t0.symm hp1u1_ne (e ▸ hv0.1) (e ▸ hv0.2) hw2u1
    · exact hw2v1
    · exact hw2v2
    · intro e; exact h5_disj w2 u2 p2 u1 hu2T hp2T hu1T hp2u2_ne.symm hu1u2_ne.symm hp2u1 (e ▸ hv3.1) (e ▸ hv3.2) hw2u1
    · intro e; exact h5_disj w2 p2 t0 u1 hp2T ht0T hu1T ht0p2.symm hp2u1 hu1t0.symm (e ▸ hv4.1) (e ▸ hv4.2) hw2u1
  have hw3_not : ∀ x, x ∈ ({v0, v1, v2, v3, v4} : Finset W) → w3 ≠ x := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · intro e; exact h5_disj w3 t0 p1 u2 ht0T hp1T hu2T ht0p1 hu2t0.symm hp1u2 (e ▸ hv0.1) (e ▸ hv0.2) hw3u2
    · intro e; exact h5_disj w3 p1 u1 u2 hp1T hu1T hu2T hp1u1_ne hp1u2 hu1u2_ne (e ▸ hv1.1) (e ▸ hv1.2) hw3u2
    · exact hw3v2
    · exact hw3v3
    · intro e; exact h5_disj w3 p2 t0 u2 hp2T ht0T hu2T ht0p2.symm hp2u2_ne hu2t0.symm (e ▸ hv4.1) (e ▸ hv4.2) hw3u2
  have hw12 : w1 ≠ w2 := fun e =>
    hw1v1 (tri_inter_le_one H h4 hp1T hu1T hp1u1_ne hw1p1 (e ▸ hw2u1) hv1.1 hv1.2)
  have hw23 : w2 ≠ w3 := fun e =>
    hw2v2 (tri_inter_le_one H h4 hu1T hu2T hu1u2_ne hw2u1 (e ▸ hw3u2) hv2.1 hv2.2)
  have hw13 : w1 ≠ w3 := fun e =>
    hQ_c3 p1 u1 u2 hp1u1 hu12 ⟨hu2T, hp1T, hp1u2.symm, ⟨w1, Finset.mem_inter.mpr ⟨e ▸ hw3u2, hw1p1⟩⟩⟩
  exact cycle8_of_eight v0 w1 v1 w2 v2 w3 v3 v4
    (hw1_not v0 (by simp)).symm hv01 (hw2_not v0 (by simp)).symm hv02
    (hw3_not v0 (by simp)).symm hv03 hv40.symm
    hw1v1 hw12 (hw1_not v2 (by simp)) hw13 (hw1_not v3 (by simp)) (hw1_not v4 (by simp))
    hw2v1.symm hv12 (hw3_not v1 (by simp)).symm hv13 hv14
    hw2v2 hw23 (hw2_not v3 (by simp)) (hw2_not v4 (by simp))
    hw3v2.symm hv23 hv24
    hw3v3 (hw3_not v4 (by simp))
    hv34
    (((mem_triSet H).mp hp1T).2 v0 hv0.2 w1 hw1p1 hw1v0.symm)
    (((mem_triSet H).mp hp1T).2 w1 hw1p1 v1 hv1.1 hw1v1)
    (((mem_triSet H).mp hu1T).2 v1 hv1.2 w2 hw2u1 hw2v1.symm)
    (((mem_triSet H).mp hu1T).2 w2 hw2u1 v2 hv2.1 hw2v2)
    (((mem_triSet H).mp hu2T).2 v2 hv2.2 w3 hw3u2 hw3v2.symm)
    (((mem_triSet H).mp hu2T).2 w3 hw3u2 v3 hv3.1 hw3v3)
    (((mem_triSet H).mp hp2T).2 v3 hv3.2 v4 hv4.1 hv34)
    (((mem_triSet H).mp ht0T).2 v4 hv4.2 v0 hv0.1 hv40)

-- Result 3: Every 4-regular C4-free graph on 9 <= n <= 16 contains an explicit C8
private lemma cycle8_of_card_le_16 [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H)
    (hn : 9 ≤ Fintype.card W) (hmax : Fintype.card W ≤ 16) : cycleGraph 8 ⊑ H := by
  have hallTri : ∀ v, ¬ IsTriFreeAt H v := fun v htf => by
    have := ball2_card_triFree H hdeg h4 htf; omega
  by_cases hall2 : ∀ v, HasTwoTriAt H v
  · exact cycle8_of_all_two_tri H hdeg h4 hn (by omega) hall2
  · push_neg at hall2
    obtain ⟨v, hv_not2⟩ := hall2
    have hone : HasOneTriAt H v := by
      rcases classify_vertex H hdeg h4 v with h0 | h1 | h2
      · exact (hallTri v h0).elim
      · exact h1
      · exact (hv_not2 h2).elim
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hNv, eab, hnac, hnad, hnbc, hnbd, hncd,
      hA_card, hB_card, hC_card, hD_card, hB0A, hB0B, hB0C, hB0D,
      hAB, hAC, hAD, hBC, hBD, hCD, h15⟩ := ball2_decomp_oneTri H hdeg h4 hone
    set B0 := insert v (H.neighborFinset v)
    set A := ((H.neighborFinset a).erase v).erase b
    set B := ((H.neighborFinset b).erase v).erase a
    set C := (H.neighborFinset c).erase v
    set D := (H.neighborFinset d).erase v
    set B2 := B0 ∪ A ∪ B ∪ C ∪ D
    set R := Finset.univ \ B2
    have hR_le : R.card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B2), Finset.card_univ, h15]; omega
    have hva : H.Adj v a := (mem_neighborFinset H v a).mp (by rw [hNv]; simp)
    have hvb : H.Adj v b := (mem_neighborFinset H v b).mp (by rw [hNv]; simp)
    have hvc : H.Adj v c := (mem_neighborFinset H v c).mp (by rw [hNv]; simp)
    have hvd : H.Adj v d := (mem_neighborFinset H v d).mp (by rw [hNv]; simp)
    have hva_ne : v ≠ a := H.ne_of_adj hva
    have hvb_ne : v ≠ b := H.ne_of_adj hvb
    have hvc_ne : v ≠ c := H.ne_of_adj hvc
    have hvd_ne : v ≠ d := H.ne_of_adj hvd
    have hne_disj : ∀ {S1 S2 : Finset W} {x y : W}, Disjoint S1 S2 → x ∈ S1 → y ∈ S2 → x ≠ y :=
      fun hd hx hy e => Finset.disjoint_left.mp hd hx (e ▸ hy)
    -- Triangles inside C and D
    have htri_in : ∀ u : W, (u = c ∨ u = d) →
        ∃ x1 x2 x3, x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
          (H.neighborFinset u).erase v = {x1, x2, x3} ∧ H.Adj x1 x2 := by
      intro u hu
      have hnot := hallTri u
      unfold IsTriFreeAt at hnot
      push_neg at hnot
      obtain ⟨x1, x2, hux1, hux2, ex12⟩ := hnot
      have hvu : H.Adj v u := hu.elim (fun e => e ▸ hvc) (fun e => e ▸ hvd)
      have hnotv : ∀ x, H.Adj u x → H.Adj v x → False := fun x hux hvx => by
        have hxv : x ∈ ({a, b, c, d} : Finset W) := by rw [← hNv, mem_neighborFinset]; exact hvx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxv
        rcases hu with rfl | rfl <;> rcases hxv with rfl | rfl | rfl | rfl
        · exact hnac hux.symm
        · exact hnbc hux.symm
        · exact H.ne_of_adj hux rfl
        · exact hncd hux
        · exact hnad hux.symm
        · exact hnbd hux.symm
        · exact hncd hux.symm
        · exact H.ne_of_adj hux rfl
      have hx1v : x1 ≠ v := fun e => hnotv x2 hux2 (e ▸ ex12)
      have hx2v : x2 ≠ v := fun e => hnotv x1 hux1 (e ▸ ex12.symm)
      have hx1_mem : x1 ∈ (H.neighborFinset u).erase v :=
        Finset.mem_erase.mpr ⟨hx1v, (mem_neighborFinset H u x1).mpr hux1⟩
      have hx2_mem : x2 ∈ ((H.neighborFinset u).erase v).erase x1 :=
        Finset.mem_erase.mpr ⟨(H.ne_of_adj ex12).symm,
          Finset.mem_erase.mpr ⟨hx2v, (mem_neighborFinset H u x2).mpr hux2⟩⟩
      have hcard1 : ((((H.neighborFinset u).erase v).erase x1).erase x2).card = 1 := by
        rw [Finset.card_erase_of_mem hx2_mem, Finset.card_erase_of_mem hx1_mem,
            Finset.card_erase_of_mem ((mem_neighborFinset H u v).mpr hvu.symm),
            card_neighborFinset_eq_degree, hdeg u]
      obtain ⟨x3, hx3_eq⟩ := Finset.card_eq_one.mp hcard1
      have hx3_in : x3 ∈ (((H.neighborFinset u).erase v).erase x1).erase x2 := by rw [hx3_eq]; simp
      have hx32 : x3 ≠ x2 := Finset.ne_of_mem_erase hx3_in
      have hx31 : x3 ≠ x1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx3_in)
      have hx3U : x3 ∈ (H.neighborFinset u).erase v :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3_in)
      refine ⟨x1, x2, x3, H.ne_of_adj ex12, hx31.symm, hx32.symm, ?_, ex12⟩
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        by_cases h1 : w = x1; · exact Or.inl h1
        by_cases h2 : w = x2; · exact Or.inr (Or.inl h2)
        have : w ∈ (((H.neighborFinset u).erase v).erase x1).erase x2 :=
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hw⟩⟩
        rw [hx3_eq, Finset.mem_singleton] at this
        exact Or.inr (Or.inr this)
      · rintro (rfl | rfl | rfl)
        · exact hx1_mem
        · exact Finset.mem_of_mem_erase hx2_mem
        · exact hx3U
    obtain ⟨c1, c2, c3, hc12, hc13, hc23, hC_eq, ec12⟩ := htri_in c (Or.inl rfl)
    obtain ⟨d1, d2, d3, hd12, hd13, hd23, hD_eq, ed12⟩ := htri_in d (Or.inr rfl)
    obtain ⟨a1, a2, ha12, hA_eq⟩ := card_two_elems hA_card
    have ha1A : a1 ∈ A := by rw [hA_eq]; simp
    have ha2A : a2 ∈ A := by rw [hA_eq]; simp
    have ha_adj : ∀ x ∈ A, H.Adj a x := fun x hx =>
      (mem_neighborFinset H a x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    -- Any vertex x ∈ A has NO neighbors in B0 \ {a} or in B
    have hA_no_B0 : ∀ x ∈ A, ∀ w ∈ B0, w ≠ a → ¬ H.Adj x w := by
      intro x hxA w hwB0 hwa hxw
      have hax := ha_adj x hxA
      have hxv : x ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxA)
      have hxb : x ≠ b := Finset.ne_of_mem_erase hxA
      have hxa : x ≠ a := (H.ne_of_adj hax).symm
      rw [Finset.mem_insert, hNv] at hwB0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwB0
      rcases hwB0 with hwv | hwa' | hwb | hwc | hwd
      · rw [hwv] at hxw
        exact Finset.disjoint_left.mp hB0A
          (Finset.mem_insert_of_mem ((mem_neighborFinset H v x).mpr hxw.symm)) hxA
      · exact hwa hwa'
      · rw [hwb] at hxw
        exact Finset.disjoint_left.mp hAB hxA
          (Finset.mem_erase.mpr ⟨hxa, Finset.mem_erase.mpr ⟨hxv, (mem_neighborFinset H b x).mpr hxw.symm⟩⟩)
      · rw [hwc] at hxw
        rcases c4_elim h4 hva hax hxw hvc.symm with e | e
        · exact hxv e.symm
        · exact hac e
      · rw [hwd] at hxw
        rcases c4_elim h4 hva hax hxw hvd.symm with e | e
        · exact hxv e.symm
        · exact had e
    have hA_no_B : ∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y := by
      intro x hxA y hyB hxy
      have hax := ha_adj x hxA
      have hby : H.Adj b y := (mem_neighborFinset H b y).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyB))
      rcases c4_elim h4 hax hxy hby.symm eab.symm with e | e
      · exact hne_disj hB0B (Finset.mem_insert_of_mem (by rw [hNv]; simp)) hyB e
      · exact hne_disj hB0A (Finset.mem_insert_of_mem (by rw [hNv]; simp)) hxA e.symm
    -- At most 1 neighbor of x ∈ A in C, and at most 1 in D
    have hA_le_one_C : ∀ x ∈ A, ((H.neighborFinset x) ∩ C).card ≤ 1 := by
      intro x hxA
      apply Finset.card_le_one.mpr
      intro u1 hu1 u2 hu2
      rw [Finset.mem_inter] at hu1 hu2
      have hxu1 := (mem_neighborFinset H x u1).mp hu1.1
      have hxu2 := (mem_neighborFinset H x u2).mp hu2.1
      have hcu1 := (mem_neighborFinset H c u1).mp (Finset.mem_of_mem_erase hu1.2)
      have hcu2 := (mem_neighborFinset H c u2).mp (Finset.mem_of_mem_erase hu2.2)
      rcases c4_elim h4 hxu1 hcu1.symm hcu2 hxu2.symm with e | e
      · exact (hne_disj hB0A (Finset.mem_insert_of_mem (by rw [hNv]; simp)) hxA e.symm).elim
      · exact e
    have hA_le_one_D : ∀ x ∈ A, ((H.neighborFinset x) ∩ D).card ≤ 1 := by
      intro x hxA
      apply Finset.card_le_one.mpr
      intro u1 hu1 u2 hu2
      rw [Finset.mem_inter] at hu1 hu2
      have hxu1 := (mem_neighborFinset H x u1).mp hu1.1
      have hxu2 := (mem_neighborFinset H x u2).mp hu2.1
      have hdu1 := (mem_neighborFinset H d u1).mp (Finset.mem_of_mem_erase hu1.2)
      have hdu2 := (mem_neighborFinset H d u2).mp (Finset.mem_of_mem_erase hu2.2)
      rcases c4_elim h4 hxu1 hdu1.symm hdu2 hxu2.symm with e | e
      · exact (hne_disj hB0A (Finset.mem_insert_of_mem (by rw [hNv]; simp)) hxA e.symm).elim
      · exact e
    -- a1 and a2 cannot share any neighbor other than a
    have hA_no_common : ∀ w, w ≠ a → H.Adj a1 w → H.Adj a2 w → False := by
      intro w hwa h1 h2
      rcases c4_elim h4 (ha_adj a1 ha1A) h1 h2.symm (ha_adj a2 ha2A).symm with e | e
      · exact hwa e.symm
      · exact ha12 e
    -- Therefore one of {a1, a2} has NO neighbor in R (since |R| <= 1)
    have hex_noR : ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ A = {x, y} ∧ ((H.neighborFinset x) ∩ R).card = 0 := by
      by_cases h1 : ((H.neighborFinset a1) ∩ R).card = 0
      · exact ⟨a1, a2, ha1A, ha2A, ha12, hA_eq, h1⟩
      · obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1)
        rw [Finset.mem_inter] at hr
        refine ⟨a2, a1, ha2A, ha1A, ha12.symm, by rw [hA_eq]; ext z; simp; tauto, ?_⟩
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro r' hr'
        rw [Finset.mem_inter] at hr'
        have hrr' : r' = r := Finset.card_le_one.mp hR_le r' hr'.2 r hr.2
        rw [hrr'] at hr'
        have hra : r ≠ a := fun e => (Finset.mem_sdiff.mp hr.2).2
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (e ▸ Finset.mem_insert_of_mem (by rw [hNv]; simp))))))
        exact hA_no_common r hra ((mem_neighborFinset H a1 r).mp hr.1) ((mem_neighborFinset H a2 r).mp hr'.1)
    obtain ⟨x, y, hxA, hyA, hxy, hA_xy, hxR0⟩ := hex_noR
    -- Every neighbor of x other than a must lie in {y} ∪ C ∪ D
    have hx_sub : (H.neighborFinset x).erase a ⊆ insert y (C ∪ D) := by
      intro w hw
      have hwa : w ≠ a := Finset.ne_of_mem_erase hw
      have hxw : H.Adj x w := (mem_neighborFinset H x w).mp (Finset.mem_of_mem_erase hw)
      have hwNotR : w ∉ R := fun hwR => by
        have : w ∈ (H.neighborFinset x) ∩ R := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hw, hwR⟩
        have := Finset.card_pos.mpr ⟨w, this⟩; omega
      have hwB2 : w ∈ B2 := by
        by_contra hnot
        exact hwNotR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
      simp only [B2, Finset.mem_union] at hwB2
      rcases hwB2 with (((hwB0 | hwA) | hwB) | hwC) | hwD
      · exact (hA_no_B0 x hxA w hwB0 hwa hxw).elim
      · rw [hA_xy] at hwA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
        rcases hwA with hwx | hwy
        · rw [hwx] at hxw; exact (H.ne_of_adj hxw rfl).elim
        · rw [hwy]; exact Finset.mem_insert_self y _
      · exact (hA_no_B x hxA w hwB hxw).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hwC)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hwD)
    have hx_card3 : ((H.neighborFinset x).erase a).card = 3 := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset H x a).mpr (ha_adj x hxA).symm),
          card_neighborFinset_eq_degree, hdeg x]
    -- Count: |(N(x) \ {a}) ∩ ({y} ∪ C ∪ D)| = 3, with <=1 in {y}, <=1 in C, <=1 in D -> ALL THREE EQUAL 1!
    have hx_split :
        ((H.neighborFinset x).erase a).card ≤
          (((H.neighborFinset x).erase a) ∩ {y}).card +
          ((H.neighborFinset x) ∩ C).card +
          ((H.neighborFinset x) ∩ D).card := by
      calc ((H.neighborFinset x).erase a).card
          = (((H.neighborFinset x).erase a) ∩ insert y (C ∪ D)).card := by
            rw [Finset.inter_eq_left.mpr hx_sub]
        _ ≤ (((H.neighborFinset x).erase a) ∩ {y}).card +
            (((H.neighborFinset x).erase a) ∩ C).card +
            (((H.neighborFinset x).erase a) ∩ D).card := by
            have hsub : ((H.neighborFinset x).erase a) ∩ insert y (C ∪ D) ⊆
                (((H.neighborFinset x).erase a) ∩ {y}) ∪ (((H.neighborFinset x).erase a) ∩ C) ∪
                (((H.neighborFinset x).erase a) ∩ D) := by
              intro w hw
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hw ⊢
              rcases hw.2 with rfl | hwC | hwD
              · exact Or.inl (Or.inl ⟨hw.1, rfl⟩)
              · exact Or.inl (Or.inr ⟨hw.1, hwC⟩)
              · exact Or.inr ⟨hw.1, hwD⟩
            calc (((H.neighborFinset x).erase a) ∩ insert y (C ∪ D)).card
                ≤ ((((H.neighborFinset x).erase a) ∩ {y}) ∪ (((H.neighborFinset x).erase a) ∩ C) ∪
                    (((H.neighborFinset x).erase a) ∩ D)).card := Finset.card_le_card hsub
              _ ≤ ((((H.neighborFinset x).erase a) ∩ {y}) ∪ (((H.neighborFinset x).erase a) ∩ C)).card +
                    (((H.neighborFinset x).erase a) ∩ D).card := Finset.card_union_le _ _
              _ ≤ (((H.neighborFinset x).erase a) ∩ {y}).card + (((H.neighborFinset x).erase a) ∩ C).card +
                    (((H.neighborFinset x).erase a) ∩ D).card := by
                  have := Finset.card_union_le (((H.neighborFinset x).erase a) ∩ {y})
                    (((H.neighborFinset x).erase a) ∩ C); omega
        _ ≤ (((H.neighborFinset x).erase a) ∩ {y}).card +
            ((H.neighborFinset x) ∩ C).card + ((H.neighborFinset x) ∩ D).card := by
            have h1 : (((H.neighborFinset x).erase a) ∩ C).card ≤ ((H.neighborFinset x) ∩ C).card :=
              Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset _ _))
            have h2 : (((H.neighborFinset x).erase a) ∩ D).card ≤ ((H.neighborFinset x) ∩ D).card :=
              Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset _ _))
            omega
    have hy_le1 : (((H.neighborFinset x).erase a) ∩ {y}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hxC_le1 := hA_le_one_C x hxA
    have hxD_le1 := hA_le_one_D x hxA
    have hxy_card1 : (((H.neighborFinset x).erase a) ∩ {y}).card = 1 := by omega
    have hxC_card1 : ((H.neighborFinset x) ∩ C).card = 1 := by omega
    have hxD_card1 : ((H.neighborFinset x) ∩ D).card = 1 := by omega
    -- Extract x ~ y, x ~ uC ∈ C, x ~ uD ∈ D
    obtain ⟨y', hy'⟩ := Finset.card_pos.mp (by omega : 0 < (((H.neighborFinset x).erase a) ∩ {y}).card)
    rw [Finset.mem_inter, Finset.mem_singleton] at hy'
    have exy : H.Adj x y := hy'.2 ▸ (mem_neighborFinset H x y').mp (Finset.mem_of_mem_erase hy'.1)
    obtain ⟨uC, huC⟩ := Finset.card_pos.mp (by omega : 0 < ((H.neighborFinset x) ∩ C).card)
    rw [Finset.mem_inter] at huC
    have exuC : H.Adj x uC := (mem_neighborFinset H x uC).mp huC.1
    obtain ⟨uD, huD⟩ := Finset.card_pos.mp (by omega : 0 < ((H.neighborFinset x) ∩ D).card)
    rw [Finset.mem_inter] at huD
    have exuD : H.Adj x uD := (mem_neighborFinset H x uD).mp huD.1
    -- Helper: given an ordered pair (p, q) in A with p ~ q and q ~ w1 where {u, w1, w2} is a triangle in C or D -> C8!
    have hC8_of_tri : ∀ (p q : W), p ∈ A → q ∈ A → p ≠ q → H.Adj p q →
        ∀ (u w1 w2 : W), (u = c ∧ w1 ∈ C ∧ w2 ∈ C) ∨ (u = d ∧ w1 ∈ D ∧ w2 ∈ D) →
        w1 ≠ w2 → H.Adj w1 w2 → H.Adj q w1 → cycleGraph 8 ⊑ H := by
      intro p q hpA hqA hpq epq u w1 w2 hU hw12 ew12 eqw1
      have hap := ha_adj p hpA
      have hvB0 : v ∈ B0 := Finset.mem_insert_self _ _
      have haB0 : a ∈ B0 := Finset.mem_insert_of_mem (by rw [hNv]; simp)
      have hbB0 : b ∈ B0 := Finset.mem_insert_of_mem (by rw [hNv]; simp)
      rcases hU with ⟨_, hw1C, hw2C⟩ | ⟨_, hw1D, hw2D⟩
      · have hcB0 : c ∈ B0 := Finset.mem_insert_of_mem (by rw [hNv]; simp)
        have hcw2 : H.Adj c w2 := (mem_neighborFinset H c w2).mp (Finset.mem_of_mem_erase hw2C)
        exact cycle8_of_eight v b a p q w1 w2 c
          hvb_ne hva_ne (hne_disj hB0A hvB0 hpA) (hne_disj hB0A hvB0 hqA)
          (hne_disj hB0C hvB0 hw1C) (hne_disj hB0C hvB0 hw2C) hvc_ne
          hab.symm (hne_disj hB0A hbB0 hpA) (hne_disj hB0A hbB0 hqA)
          (hne_disj hB0C hbB0 hw1C) (hne_disj hB0C hbB0 hw2C) hbc
          (hne_disj hB0A haB0 hpA) (hne_disj hB0A haB0 hqA)
          (hne_disj hB0C haB0 hw1C) (hne_disj hB0C haB0 hw2C) hac
          hpq (hne_disj hAC hpA hw1C) (hne_disj hAC hpA hw2C) (hne_disj hB0A hcB0 hpA).symm
          (hne_disj hAC hqA hw1C) (hne_disj hAC hqA hw2C) (hne_disj hB0A hcB0 hqA).symm
          hw12 (hne_disj hB0C hcB0 hw1C).symm (hne_disj hB0C hcB0 hw2C).symm
          hvb eab.symm hap epq eqw1 ew12 hcw2.symm hvc.symm
      · have hdB0 : d ∈ B0 := Finset.mem_insert_of_mem (by rw [hNv]; simp)
        have hdw2 : H.Adj d w2 := (mem_neighborFinset H d w2).mp (Finset.mem_of_mem_erase hw2D)
        exact cycle8_of_eight v b a p q w1 w2 d
          hvb_ne hva_ne (hne_disj hB0A hvB0 hpA) (hne_disj hB0A hvB0 hqA)
          (hne_disj hB0D hvB0 hw1D) (hne_disj hB0D hvB0 hw2D) hvd_ne
          hab.symm (hne_disj hB0A hbB0 hpA) (hne_disj hB0A hbB0 hqA)
          (hne_disj hB0D hbB0 hw1D) (hne_disj hB0D hbB0 hw2D) hbd
          (hne_disj hB0A haB0 hpA) (hne_disj hB0A haB0 hqA)
          (hne_disj hB0D haB0 hw1D) (hne_disj hB0D haB0 hw2D) had
          hpq (hne_disj hAD hpA hw1D) (hne_disj hAD hpA hw2D) (hne_disj hB0A hdB0 hpA).symm
          (hne_disj hAD hqA hw1D) (hne_disj hAD hqA hw2D) (hne_disj hB0A hdB0 hqA).symm
          hw12 (hne_disj hB0D hdB0 hw1D).symm (hne_disj hB0D hdB0 hw2D).symm
          hvb eab.symm hap epq eqw1 ew12 hdw2.symm hvd.symm
    -- Check uC ∈ C = {c1, c2, c3} and uD ∈ D = {d1, d2, d3}
    have hc1C : c1 ∈ C := by change c1 ∈ (H.neighborFinset c).erase v; rw [hC_eq]; simp
    have hc2C : c2 ∈ C := by change c2 ∈ (H.neighborFinset c).erase v; rw [hC_eq]; simp
    have hd1D : d1 ∈ D := by change d1 ∈ (H.neighborFinset d).erase v; rw [hD_eq]; simp
    have hd2D : d2 ∈ D := by change d2 ∈ (H.neighborFinset d).erase v; rw [hD_eq]; simp
    have huC_in : uC ∈ ({c1, c2, c3} : Finset W) := hC_eq ▸ huC.2
    have huD_in : uD ∈ ({d1, d2, d3} : Finset W) := hD_eq ▸ huD.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at huC_in huD_in
    rcases huC_in with huC1 | huC2 | huC3
    · rw [huC1] at exuC
      exact hC8_of_tri y x hyA hxA hxy.symm exy.symm c c1 c2
        (Or.inl ⟨rfl, hc1C, hc2C⟩) hc12 ec12 exuC
    · rw [huC2] at exuC
      exact hC8_of_tri y x hyA hxA hxy.symm exy.symm c c2 c1
        (Or.inl ⟨rfl, hc2C, hc1C⟩) hc12.symm ec12.symm exuC
    · rw [huC3] at exuC
      rcases huD_in with huD1 | huD2 | huD3
      · rw [huD1] at exuD
        exact hC8_of_tri y x hyA hxA hxy.symm exy.symm d d1 d2
          (Or.inr ⟨rfl, hd1D, hd2D⟩) hd12 ed12 exuD
      · rw [huD2] at exuD
        exact hC8_of_tri y x hyA hxA hxy.symm exy.symm d d2 d1
          (Or.inr ⟨rfl, hd2D, hd1D⟩) hd12.symm ed12.symm exuD
      · rw [huD3] at exuD -- uC = c3 and uD = d3; y has 2 neighbors outside {a, x}, at most 1 in R, none in {c3, d3}, so at least 1 in {c1, c2, d1, d2}!
        have hy_rem_card : (((H.neighborFinset y).erase a).erase x).card = 2 := by
          have ha_y : a ∈ H.neighborFinset y := (mem_neighborFinset H y a).mpr (ha_adj y hyA).symm
          have hx_y : x ∈ (H.neighborFinset y).erase a :=
            Finset.mem_erase.mpr ⟨(hne_disj hB0A (Finset.mem_insert_of_mem (by rw [hNv]; simp)) hxA).symm,
              (mem_neighborFinset H y x).mpr exy.symm⟩
          rw [Finset.card_erase_of_mem hx_y, Finset.card_erase_of_mem ha_y,
              card_neighborFinset_eq_degree, hdeg y]
        have hy_sub : ((H.neighborFinset y).erase a).erase x ⊆ R ∪ {c1, c2, d1, d2} := by
          intro w hw
          have hwx : w ≠ x := Finset.ne_of_mem_erase hw
          have hwa : w ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
          have hyw : H.Adj y w := (mem_neighborFinset H y w).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
          by_cases hwR : w ∈ R
          · exact Finset.mem_union_left _ hwR
          · apply Finset.mem_union_right
            have hwB2 : w ∈ B2 := by
              by_contra hnot; exact hwR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
            simp only [B2, Finset.mem_union] at hwB2
            rcases hwB2 with (((hwB0 | hwA) | hwB) | hwC) | hwD
            · exact (hA_no_B0 y hyA w hwB0 hwa hyw).elim
            · rw [hA_xy] at hwA
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
              rcases hwA with rfl | rfl
              · exact (hwx rfl).elim
              · exact (H.ne_of_adj hyw rfl).elim
            · exact (hA_no_B y hyA w hwB hyw).elim
            · change w ∈ (H.neighborFinset c).erase v at hwC
              rw [hC_eq] at hwC
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwC ⊢
              rcases hwC with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exfalso
                rcases c4_elim h4 (ha_adj x hxA) exuC hyw.symm (ha_adj y hyA).symm with e | e
                · exact hwa e.symm
                · exact hxy e
            · change w ∈ (H.neighborFinset d).erase v at hwD
              rw [hD_eq] at hwD
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwD ⊢
              rcases hwD with rfl | rfl | rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exfalso
                rcases c4_elim h4 (ha_adj x hxA) exuD hyw.symm (ha_adj y hyA).symm with e | e
                · exact hwa e.symm
                · exact hxy e
        have hpos_CD : 0 < ((((H.neighborFinset y).erase a).erase x) ∩ {c1, c2, d1, d2}).card := by
          have h1 : (((H.neighborFinset y).erase a).erase x).card ≤
              ((((H.neighborFinset y).erase a).erase x) ∩ R).card +
              ((((H.neighborFinset y).erase a).erase x) ∩ {c1, c2, d1, d2}).card := by
            calc (((H.neighborFinset y).erase a).erase x).card
                = ((((H.neighborFinset y).erase a).erase x) ∩ (R ∪ {c1, c2, d1, d2})).card := by
                  rw [Finset.inter_eq_left.mpr hy_sub]
              _ = (((((H.neighborFinset y).erase a).erase x) ∩ R) ∪
                    ((((H.neighborFinset y).erase a).erase x) ∩ {c1, c2, d1, d2})).card := by
                  rw [Finset.inter_union_distrib_left]
              _ ≤ _ := Finset.card_union_le _ _
          have h2 : ((((H.neighborFinset y).erase a).erase x) ∩ R).card ≤ R.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos_CD
        rw [Finset.mem_inter] at hw
        have hyw : H.Adj y w := (mem_neighborFinset H y w).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw.1))
        have hw_mem := hw.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
        rcases hw_mem with hw1 | hw2 | hw3 | hw4
        · rw [hw1] at hyw
          exact hC8_of_tri x y hxA hyA hxy exy c c1 c2
            (Or.inl ⟨rfl, hc1C, hc2C⟩) hc12 ec12 hyw
        · rw [hw2] at hyw
          exact hC8_of_tri x y hxA hyA hxy exy c c2 c1
            (Or.inl ⟨rfl, hc2C, hc1C⟩) hc12.symm ec12.symm hyw
        · rw [hw3] at hyw
          exact hC8_of_tri x y hxA hyA hxy exy d d1 d2
            (Or.inr ⟨rfl, hd1D, hd2D⟩) hd12 ed12 hyw
        · rw [hw4] at hyw
          exact hC8_of_tri x y hxA hyA hxy exy d d2 d1
            (Or.inr ⟨rfl, hd2D, hd1D⟩) hd12.symm ed12.symm hyw

-- Result 4: Every triangle-free 4-regular C4-free graph on n = 17 contains an explicit C8
private lemma cycle8_of_card_17_triFree [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4) (h4 : ¬ cycleGraph 4 ⊑ H)
    (h17 : Fintype.card W = 17) (hallTF : ∀ v, IsTriFreeAt H v) : cycleGraph 8 ⊑ H := by
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  obtain ⟨u0, u1, u2, u3, h01, h02, h03, h12, h13, h23, hNv,
    hU0c, hU1c, hU2c, hU3c, hB0U0, hB0U1, hB0U2, hB0U3,
    hU01, hU02, hU03, hU12, hU13, hU23, hB2_card⟩ :=
    ball2_decomp_triFree H hdeg h4 (hallTF v)
  set B0 := insert v (H.neighborFinset v)
  set U0 := (H.neighborFinset u0).erase v
  set U1 := (H.neighborFinset u1).erase v
  set U2 := (H.neighborFinset u2).erase v
  set U3 := (H.neighborFinset u3).erase v
  set B2 := B0 ∪ U0 ∪ U1 ∪ U2 ∪ U3
  have hB2_univ : B2 = Finset.univ :=
    Finset.eq_univ_of_card B2 (by rw [hB2_card, h17])
  have hu0 : H.Adj v u0 := (mem_neighborFinset H v u0).mp (by rw [hNv]; simp)
  have hu1 : H.Adj v u1 := (mem_neighborFinset H v u1).mp (by rw [hNv]; simp)
  have hu2 : H.Adj v u2 := (mem_neighborFinset H v u2).mp (by rw [hNv]; simp)
  have hu3 : H.Adj v u3 := (mem_neighborFinset H v u3).mp (by rw [hNv]; simp)
  have hne_disj : ∀ {S1 S2 : Finset W} {x y : W}, Disjoint S1 S2 → x ∈ S1 → y ∈ S2 → x ≠ y :=
    fun hd hx hy e => Finset.disjoint_left.mp hd hx (e ▸ hy)
  -- Helper: any x ∈ U_i has a neighbor in every U_j (j ≠ i)
  have hmatch : ∀ (ui uj uk ul : W),
      ({ui, uj, uk, ul} : Finset W) = {u0, u1, u2, u3} →
      ui ≠ uj → ui ≠ uk → ui ≠ ul → uj ≠ uk → uj ≠ ul → uk ≠ ul →
      ∀ x ∈ (H.neighborFinset ui).erase v, ∃ y ∈ (H.neighborFinset uj).erase v, H.Adj x y := by
    intro ui uj uk ul hperm hij hik hil hjk hjl hkl x hxUi
    have hvi : H.Adj v ui := (mem_neighborFinset H v ui).mp (by rw [hNv, ← hperm]; simp)
    have hvj : H.Adj v uj := (mem_neighborFinset H v uj).mp (by rw [hNv, ← hperm]; simp)
    have hvk : H.Adj v uk := (mem_neighborFinset H v uk).mp (by rw [hNv, ← hperm]; simp)
    have hvl : H.Adj v ul := (mem_neighborFinset H v ul).mp (by rw [hNv, ← hperm]; simp)
    have hix : H.Adj ui x := (mem_neighborFinset H ui x).mp (Finset.mem_of_mem_erase hxUi)
    have hxv : x ≠ v := Finset.ne_of_mem_erase hxUi
    -- At most 1 neighbor of x in (N(u) \ {v}) for any u ∈ {uj, uk, ul}
    have hle1 : ∀ u, u ≠ ui → H.Adj v u → (((H.neighborFinset x).erase ui) ∩ ((H.neighborFinset u).erase v)).card ≤ 1 := by
      intro u hui hvu
      apply Finset.card_le_one.mpr
      intro y1 hy1 y2 hy2
      rw [Finset.mem_inter] at hy1 hy2
      have hxy1 := (mem_neighborFinset H x y1).mp (Finset.mem_of_mem_erase hy1.1)
      have hxy2 := (mem_neighborFinset H x y2).mp (Finset.mem_of_mem_erase hy2.1)
      have huy1 := (mem_neighborFinset H u y1).mp (Finset.mem_of_mem_erase hy1.2)
      have huy2 := (mem_neighborFinset H u y2).mp (Finset.mem_of_mem_erase hy2.2)
      rcases c4_elim h4 hxy1 huy1.symm huy2 hxy2.symm with e | e
      · rw [← e] at hvu
        exact (hallTF v ui x hvi hvu hix).elim
      · exact e
    -- Every neighbor of x other than ui lies in Uj ∪ Uk ∪ Ul
    have hsub : (H.neighborFinset x).erase ui ⊆
        ((H.neighborFinset uj).erase v) ∪ ((H.neighborFinset uk).erase v) ∪ ((H.neighborFinset ul).erase v) := by
      intro w hw
      have hwui : w ≠ ui := Finset.ne_of_mem_erase hw
      have hxw : H.Adj x w := (mem_neighborFinset H x w).mp (Finset.mem_of_mem_erase hw)
      have hwB2 : w ∈ B2 := hB2_univ ▸ Finset.mem_univ w
      -- First rule out B0 and Ui
      have hwNotB0 : w ∉ B0 := by
        intro hwB0
        rw [Finset.mem_insert, hNv, ← hperm] at hwB0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwB0
        rcases hwB0 with hwv | hwi | hwj | hwk | hwl
        · rw [hwv] at hxw; exact hallTF v ui x hvi hxw.symm hix
        · exact hwui hwi
        · rw [hwj] at hxw; rcases c4_elim h4 hvi hix hxw hvj.symm with e | e; exact hxv e.symm; exact hij e
        · rw [hwk] at hxw; rcases c4_elim h4 hvi hix hxw hvk.symm with e | e; exact hxv e.symm; exact hik e
        · rw [hwl] at hxw; rcases c4_elim h4 hvi hix hxw hvl.symm with e | e; exact hxv e.symm; exact hil e
      have hwNotUi : w ∉ (H.neighborFinset ui).erase v := by
        intro hwUi
        exact hallTF ui x w hix ((mem_neighborFinset H ui w).mp (Finset.mem_of_mem_erase hwUi)) hxw
      -- w ∈ U0 ∪ U1 ∪ U2 ∪ U3, and each of u0,u1,u2,u3 is in {ui,uj,uk,ul}
      have hwU : ∃ u ∈ ({u0, u1, u2, u3} : Finset W), w ∈ (H.neighborFinset u).erase v := by
        simp only [B2, Finset.mem_union] at hwB2
        rcases hwB2 with (((h | h) | h) | h) | h
        · exact (hwNotB0 h).elim
        · exact ⟨u0, by simp, h⟩
        · exact ⟨u1, by simp, h⟩
        · exact ⟨u2, by simp, h⟩
        · exact ⟨u3, by simp, h⟩
      obtain ⟨u, hu_mem, hwu⟩ := hwU
      rw [← hperm] at hu_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl | rfl | rfl
      · exact (hwNotUi hwu).elim
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwu)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwu)
      · exact Finset.mem_union_right _ hwu
    have hcard3 : ((H.neighborFinset x).erase ui).card = 3 := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset H x ui).mpr hix.symm),
          card_neighborFinset_eq_degree, hdeg x]
    have hbound : ((H.neighborFinset x).erase ui).card ≤
        (((H.neighborFinset x).erase ui) ∩ ((H.neighborFinset uj).erase v)).card +
        (((H.neighborFinset x).erase ui) ∩ ((H.neighborFinset uk).erase v)).card +
        (((H.neighborFinset x).erase ui) ∩ ((H.neighborFinset ul).erase v)).card := by
      calc ((H.neighborFinset x).erase ui).card
          = (((H.neighborFinset x).erase ui) ∩
              (((H.neighborFinset uj).erase v) ∪ ((H.neighborFinset uk).erase v) ∪ ((H.neighborFinset ul).erase v))).card := by
            rw [Finset.inter_eq_left.mpr hsub]
        _ ≤ ((((H.neighborFinset x).erase ui) ∩ ((H.neighborFinset uj).erase v)) ∪
              (((H.neighborFinset x).erase ui) ∩ ((H.neighborFinset uk).erase v))).card +
            (((H.neighborFinset x).erase ui) ∩ ((H.neighborFinset ul).erase v)).card := by
            rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
            exact Finset.card_union_le _ _
        _ ≤ _ := by
            have := Finset.card_union_le (((H.neighborFinset x).erase ui) ∩ ((H.neighborFinset uj).erase v))
              (((H.neighborFinset x).erase ui) ∩ ((H.neighborFinset uk).erase v))
            omega
    have hk1 := hle1 uk hik.symm hvk
    have hl1 := hle1 ul hil.symm hvl
    have hj_pos : 0 < (((H.neighborFinset x).erase ui) ∩ ((H.neighborFinset uj).erase v)).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hj_pos
    rw [Finset.mem_inter] at hy
    exact ⟨y, hy.2, (mem_neighborFinset H x y).mp (Finset.mem_of_mem_erase hy.1)⟩
  -- Construct explicit 8-cycle: v - u0 - x1 - y1 - z1 - x2 - y2 - u1 - v
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < U0.card)
  obtain ⟨y1, hy1, ex1y1⟩ := hmatch u0 u1 u2 u3 rfl h01 h02 h03 h12 h13 h23 x1 hx1
  obtain ⟨z1, hz1, ey1z1⟩ := hmatch u1 u2 u0 u3 (by ext w; simp; tauto) h12 h01.symm h13 h02.symm h23 h03 y1 hy1
  obtain ⟨x2, hx2, ez1x2⟩ := hmatch u2 u0 u1 u3 (by ext w; simp; tauto) h02.symm h12.symm h23 h01 h03 h13 z1 hz1
  obtain ⟨y2, hy2, ex2y2⟩ := hmatch u0 u1 u2 u3 rfl h01 h02 h03 h12 h13 h23 x2 hx2
  have hx12 : x1 ≠ x2 := fun e => by subst e; exact hallTF x1 y1 z1 ex1y1 ez1x2.symm ey1z1
  have hy12 : y1 ≠ y2 := fun e => by subst e; exact hallTF y1 z1 x2 ey1z1 ex2y2.symm ez1x2
  have hvB0 : v ∈ B0 := Finset.mem_insert_self _ _
  have hu0B0 : u0 ∈ B0 := Finset.mem_insert_of_mem (by rw [hNv]; simp)
  have hu1B0 : u1 ∈ B0 := Finset.mem_insert_of_mem (by rw [hNv]; simp)
  exact cycle8_of_eight v u0 x1 y1 z1 x2 y2 u1
    (H.ne_of_adj hu0) (hne_disj hB0U0 hvB0 hx1) (hne_disj hB0U1 hvB0 hy1)
    (hne_disj hB0U2 hvB0 hz1) (hne_disj hB0U0 hvB0 hx2) (hne_disj hB0U1 hvB0 hy2) (H.ne_of_adj hu1)
    (hne_disj hB0U0 hu0B0 hx1) (hne_disj hB0U1 hu0B0 hy1) (hne_disj hB0U2 hu0B0 hz1)
    (hne_disj hB0U0 hu0B0 hx2) (hne_disj hB0U1 hu0B0 hy2) h01
    (hne_disj hU01 hx1 hy1) (hne_disj hU02 hx1 hz1) hx12 (hne_disj hU01 hx1 hy2) (hne_disj hB0U0 hu1B0 hx1).symm
    (hne_disj hU12 hy1 hz1) (hne_disj hU01 hx2 hy1).symm hy12 (hne_disj hB0U1 hu1B0 hy1).symm
    (hne_disj hU02 hx2 hz1).symm (hne_disj hU12 hy2 hz1).symm (hne_disj hB0U2 hu1B0 hz1).symm
    (hne_disj hU01 hx2 hy2) (hne_disj hB0U0 hu1B0 hx2).symm
    (hne_disj hB0U1 hu1B0 hy2).symm
    hu0 ((mem_neighborFinset H u0 x1).mp (Finset.mem_of_mem_erase hx1))
    ex1y1 ey1z1 ez1x2 ex2y2
    ((mem_neighborFinset H u1 y2).mp (Finset.mem_of_mem_erase hy2)).symm hu1.symm

private lemma not_cycle4_of_sq
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) :
    ¬ cycleGraph 4 ⊑ H := by
  rintro ⟨f⟩
  have h01 : H.Adj (f 0) (f 1) := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 0 1)
  have h12 : H.Adj (f 1) (f 2) := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 1 2)
  have h23 : H.Adj (f 2) (f 3) := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 2 3)
  have h30 : H.Adj (f 3) (f 0) := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 3 0)
  rcases hsq (f 0) (f 1) (f 2) (f 3) h01 h12 h23 h30 with h | h
  · exact absurd (f.injective h) (by decide)
  · exact absurd (f.injective h) (by decide)

end Helpers

/-- Mixed 4-regular `C_4`-free graphs with a triangle, a 5-cycle, and a triangle-free vertex
on `17 ≤ |W|` vertices contain a cycle of length `2 ^ k` (`3 ≤ k`). -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    cycleGraph 5 ⊑ H →
    17 ≤ Fintype.card W →
    (∃ v, ∀ a b, H.Adj v a → H.Adj v b → ¬ H.Adj a b) →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Triangle-covered 4-regular `C_4`-free graphs with a 5-cycle on `17 ≤ |W|` vertices (and at
least one 1-triangle vertex whenever `|W| ≤ 20`) contain a cycle of length `2 ^ k` (`3 ≤ k`). -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) →
    cycleGraph 5 ⊑ H →
    17 ≤ Fintype.card W →
    (Fintype.card W ≤ 20 → ∃ v a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b ∧
      ∀ c d, H.Adj v c → H.Adj v d → c ≠ a → c ≠ b → ¬ H.Adj c d) →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1.H1 := by
  classical
  intro h1 h2 W H _ _ hne hd hsq htri h5 hn
  have h4 : ¬ cycleGraph 4 ⊑ H := not_cycle4_of_sq H hsq
  by_cases hle16 : Fintype.card W ≤ 16
  · exact ⟨3, le_rfl, cycle8_of_card_le_16 H hd h4 hn hle16⟩
  · have hge17 : 17 ≤ Fintype.card W := by omega
    by_cases htf : ∃ v, IsTriFreeAt H v
    · exact h1 W H hne hd hsq htri h5 hge17 htf
    · have hallTri : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b := by
        intro v
        have hv : ¬ IsTriFreeAt H v := fun h => htf ⟨v, h⟩
        unfold IsTriFreeAt at hv
        push Not at hv
        exact hv
      by_cases hle20 : Fintype.card W ≤ 20
      · by_cases hall2 : ∀ v, HasTwoTriAt H v
        · exact ⟨3, le_rfl, cycle8_of_all_two_tri H hd h4 hn hle20 hall2⟩
        · push Not at hall2
          obtain ⟨v0, hv0_not2⟩ := hall2
          have hone : HasOneTriAt H v0 := by
            rcases classify_vertex H hd h4 v0 with h0 | h1' | h2'
            · exact (htf ⟨v0, h0⟩).elim
            · exact h1'
            · exact (hv0_not2 h2').elim
          exact h2 W H hne hd hsq hallTri h5 hge17 (fun _ => ⟨v0, hone⟩)
      · exact h2 W H hne hd hsq hallTri h5 hge17 (fun h => absurd h hle20)

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H1_R1
