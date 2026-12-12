import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H2_R1

open SimpleGraph

section Helpers

variable {W : Type} (H : SimpleGraph W)

private abbrev IsTriEdge (u v : W) : Prop :=
  H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v

private abbrev HasTwoTri (v : W) : Prop :=
  ∀ u, H.Adj v u → ∃ w, H.Adj v w ∧ H.Adj w u

private abbrev HasOneTri (v : W) : Prop :=
  ∃ u, H.Adj v u ∧ ¬ ∃ w, H.Adj v w ∧ H.Adj w u

private lemma tri_unique_partner
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {v a b c : W} (hva : H.Adj v a) (hvb : H.Adj v b) (hvc : H.Adj v c)
    (hab : H.Adj a b) (hac : H.Adj a c) : b = c := by
  rcases hc4 v b a c hvb hab.symm hac hvc.symm with h | h
  · exact (H.ne_of_adj hva h).elim
  · exact h

private lemma card_four_elems {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hs1 : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have hs2 : ((s.erase a).erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, hs1]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card)
  have hs3 : (((s.erase a).erase b).erase c).card = 1 := by rw [Finset.card_erase_of_mem hc, hs2]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hs3
  have hd_mem : d ∈ ((s.erase a).erase b).erase c := by rw [hd]; exact Finset.mem_singleton_self d
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
  have hdc : d ≠ c := Finset.ne_of_mem_erase hd_mem
  have hdb : d ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd_mem)
  have hda : d ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem))
  refine ⟨a, b, c, d, hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · by_cases hxc : x = c
        · exact Or.inr (Or.inr (Or.inl hxc))
        · have : x ∈ (((s.erase a).erase b).erase c) :=
            Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
          rw [hd, Finset.mem_singleton] at this
          exact Or.inr (Or.inr (Or.inr this))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ha
    · exact Finset.mem_of_mem_erase hb
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem))

private lemma card_three_elems {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hs1 : (s.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have hs2 : ((s.erase a).erase b).card = 1 := by rw [Finset.card_erase_of_mem hb, hs1]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hs2
  have hc_mem : c ∈ (s.erase a).erase b := by rw [hc]; exact Finset.mem_singleton_self c
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc_mem
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_mem)
  refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · have : x ∈ (s.erase a).erase b := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
        rw [hc, Finset.mem_singleton] at this
        exact Or.inr (Or.inr this)
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact Finset.mem_of_mem_erase hb
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_mem)

variable [Fintype W] [DecidableRel H.Adj]

private def triSet [DecidableEq W] : Finset (Finset W) :=
  Finset.univ.filter (fun s => s.card = 3 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → H.Adj x y)

private lemma mem_triSet_triple [DecidableEq W] {a b c : W}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) :
    ({a, b, c} : Finset W) ∈ triSet H := by
  have hne_ab : a ≠ b := H.ne_of_adj hab
  have hne_ac : a ≠ c := H.ne_of_adj hac
  have hne_bc : b ≠ c := H.ne_of_adj hbc
  rw [triSet, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]),
        Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim

private lemma tri_inter_le_one [DecidableEq W]
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {s t : Finset W} (hs : s ∈ triSet H) (ht : t ∈ triSet H) (hne : s ≠ t) :
    (s ∩ t).card ≤ 1 := by
  by_contra hlt
  have hge : 2 ≤ (s ∩ t).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ t).card)
  rw [Finset.mem_inter] at hu hv
  rw [triSet, Finset.mem_filter] at hs ht
  have hs_rem : ((s.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv.1⟩),
        Finset.card_erase_of_mem hu.1, hs.2.1]
  have ht_rem : ((t.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv.2⟩),
        Finset.card_erase_of_mem hu.2, ht.2.1]
  obtain ⟨w1, hw1⟩ := Finset.card_eq_one.mp hs_rem
  obtain ⟨w2, hw2⟩ := Finset.card_eq_one.mp ht_rem
  have hw1_m : w1 ∈ (s.erase u).erase v := by rw [hw1]; exact Finset.mem_singleton_self w1
  have hw2_m : w2 ∈ (t.erase u).erase v := by rw [hw2]; exact Finset.mem_singleton_self w2
  have hw1_v : w1 ≠ v := Finset.ne_of_mem_erase hw1_m
  have hw1_u : w1 ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw1_m)
  have hw1_s : w1 ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw1_m)
  have hw2_v : w2 ≠ v := Finset.ne_of_mem_erase hw2_m
  have hw2_u : w2 ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw2_m)
  have hw2_t : w2 ∈ t := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2_m)
  have h12 : w1 = w2 := by
    rcases hc4 u w1 v w2 (hs.2.2 u hu.1 w1 hw1_s hw1_u.symm)
        (hs.2.2 w1 hw1_s v hv.1 hw1_v) (ht.2.2 v hv.2 w2 hw2_t hw2_v.symm)
        (ht.2.2 w2 hw2_t u hu.2 hw2_u) with h | h
    · exact (huv h).elim
    · exact h
  apply hne
  ext x
  constructor
  · intro hx
    by_cases hxu : x = u
    · exact hxu ▸ hu.2
    · by_cases hxv : x = v
      · exact hxv ▸ hv.2
      · have : x ∈ (s.erase u).erase v := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
        rw [hw1, Finset.mem_singleton] at this
        exact this ▸ h12 ▸ hw2_t
  · intro hx
    by_cases hxu : x = u
    · exact hxu ▸ hu.1
    · by_cases hxv : x = v
      · exact hxv ▸ hv.1
      · have : x ∈ (t.erase u).erase v := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
        rw [hw2, Finset.mem_singleton] at this
        exact this ▸ h12.symm ▸ hw1_s

private lemma tri_third_vertex [DecidableEq W] {s : Finset W} (hs : s ∈ triSet H)
    {u v : W} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) :
    ∃ w ∈ s, w ≠ u ∧ w ≠ v ∧ s = {u, v, w} := by
  rw [triSet, Finset.mem_filter] at hs
  have hrem : ((s.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
        Finset.card_erase_of_mem hu, hs.2.1]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrem
  have hwm : w ∈ (s.erase u).erase v := by rw [hw]; exact Finset.mem_singleton_self w
  have hwv : w ≠ v := Finset.ne_of_mem_erase hwm
  have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hwm)
  have hws : w ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwm)
  refine ⟨w, hws, hwu, hwv, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · have : x ∈ (s.erase u).erase v := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
        rw [hw, Finset.mem_singleton] at this
        exact Or.inr (Or.inr this)
  · rintro (rfl | rfl | rfl)
    · exact hu
    · exact hv
    · exact hws

-- Exact local decomposition at any vertex v in a 4-regular C4-free graph where every vertex is in a triangle
private lemma vertex_tri_dichotomy [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) (v : W) :
    (HasTwoTri H v ∧ ∃ t1 t2, t1 ≠ t2 ∧ t1 ∈ triSet H ∧ t2 ∈ triSet H ∧
      (triSet H).filter (fun s => v ∈ s) = {t1, t2}) ∨
    (HasOneTri H v ∧ ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      H.neighborFinset v = {a, b, c, d} ∧ H.Adj a b ∧
      ¬ H.Adj a c ∧ ¬ H.Adj a d ∧ ¬ H.Adj b c ∧ ¬ H.Adj b d ∧ ¬ H.Adj c d ∧
      (triSet H).filter (fun s => v ∈ s) = {{v, a, b}}) := by
  obtain ⟨a, b, hva, hvb, hab⟩ := htri v
  have hcard : (H.neighborFinset v).card = 4 := by
    rw [card_neighborFinset_eq_degree, hdeg v]
  have ha_m : a ∈ H.neighborFinset v := (mem_neighborFinset H v a).mpr hva
  have hb_m : b ∈ H.neighborFinset v := (mem_neighborFinset H v b).mpr hvb
  have hne_ab : a ≠ b := H.ne_of_adj hab
  have hrem2 : (((H.neighborFinset v).erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, hb_m⟩),
        Finset.card_erase_of_mem ha_m, hcard]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (((H.neighborFinset v).erase a).erase b).card)
  have hrem1 : ((((H.neighborFinset v).erase a).erase b).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem hc, hrem2]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hrem1
  have hd_m : d ∈ (((H.neighborFinset v).erase a).erase b).erase c := by rw [hd]; simp
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
  have hc_m : c ∈ H.neighborFinset v := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  have hdc : d ≠ c := Finset.ne_of_mem_erase hd_m
  have hdb : d ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd_m)
  have hda : d ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_m))
  have hd_mem : d ∈ H.neighborFinset v :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_m))
  have hvc : H.Adj v c := (mem_neighborFinset H v c).mp hc_m
  have hvd : H.Adj v d := (mem_neighborFinset H v d).mp hd_mem
  have hNv : H.neighborFinset v = {a, b, c, d} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · by_cases hxc : x = c
          · exact Or.inr (Or.inr (Or.inl hxc))
          · have : x ∈ (((H.neighborFinset v).erase a).erase b).erase c :=
              Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
            rw [hd, Finset.mem_singleton] at this
            exact Or.inr (Or.inr (Or.inr this))
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hnac : ¬ H.Adj a c := fun h => hcb (tri_unique_partner H hc4 hva hvb hvc hab h).symm
  have hnad : ¬ H.Adj a d := fun h => hdb (tri_unique_partner H hc4 hva hvb hvd hab h).symm
  have hnbc : ¬ H.Adj b c := fun h => hca (tri_unique_partner H hc4 hvb hva hvc hab.symm h).symm
  have hnbd : ¬ H.Adj b d := fun h => hda (tri_unique_partner H hc4 hvb hva hvd hab.symm h).symm
  have ht1 : ({v, a, b} : Finset W) ∈ triSet H := mem_triSet_triple H hva hvb hab
  have hmem_classify : ∀ s ∈ triSet H, v ∈ s → s = {v, a, b} ∨ (H.Adj c d ∧ s = {v, c, d}) := by
    intro s hs hvs
    have hs_adj := (Finset.mem_filter.mp hs).2.2
    have hrem_s : (s.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvs, (Finset.mem_filter.mp hs).2.1]
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (s.erase v).card)
    have hps : p ∈ s := Finset.mem_of_mem_erase hp
    have hqs : q ∈ s := Finset.mem_of_mem_erase hq
    have hpv : p ≠ v := Finset.ne_of_mem_erase hp
    have hqv : q ≠ v := Finset.ne_of_mem_erase hq
    have hvp : H.Adj v p := hs_adj v hvs p hps hpv.symm
    have hvq : H.Adj v q := hs_adj v hvs q hqs hqv.symm
    have h_pq : H.Adj p q := hs_adj p hps q hqs hpq
    have hs_eq : s = {v, p, q} := by
      obtain ⟨w, hws, hwv, hwp, heqw⟩ := tri_third_vertex H hs hvs hps hpv.symm
      have hqm : q ∈ ({v, p, w} : Finset W) := heqw ▸ hqs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
      have hqw : q = w := (hqm.resolve_left hqv).resolve_left hpq.symm
      rw [← hqw] at heqw; exact heqw
    have hpm : p ∈ ({a, b, c, d} : Finset W) := hNv ▸ (mem_neighborFinset H v p).mpr hvp
    have hqm : q ∈ ({a, b, c, d} : Finset W) := hNv ▸ (mem_neighborFinset H v q).mpr hvq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpm hqm
    rcases hpm with rfl | rfl | rfl | rfl
    · rcases hqm with rfl | rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact Or.inl hs_eq
      · exact (hnac h_pq).elim
      · exact (hnad h_pq).elim
    · rcases hqm with rfl | rfl | rfl | rfl
      · exact Or.inl (by rw [hs_eq, Finset.pair_comm])
      · exact (hpq rfl).elim
      · exact (hnbc h_pq).elim
      · exact (hnbd h_pq).elim
    · rcases hqm with rfl | rfl | rfl | rfl
      · exact (hnac h_pq.symm).elim
      · exact (hnbc h_pq.symm).elim
      · exact (hpq rfl).elim
      · exact Or.inr ⟨h_pq, hs_eq⟩
    · rcases hqm with rfl | rfl | rfl | rfl
      · exact (hnad h_pq.symm).elim
      · exact (hnbd h_pq.symm).elim
      · exact Or.inr ⟨h_pq.symm, by rw [hs_eq, Finset.pair_comm]⟩
      · exact (hpq rfl).elim
  by_cases hcd : H.Adj c d
  · left
    have ht2 : ({v, c, d} : Finset W) ∈ triSet H := mem_triSet_triple H hvc hvd hcd
    have htne : ({v, a, b} : Finset W) ≠ {v, c, d} := by
      intro heq
      have : a ∈ ({v, c, d} : Finset W) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | h | h
      · exact H.ne_of_adj hva rfl
      · exact hca h.symm
      · exact hda h.symm
    refine ⟨?_, {v, a, b}, {v, c, d}, htne, ht1, ht2, ?_⟩
    · intro u hvu
      have hum : u ∈ H.neighborFinset v := (mem_neighborFinset H v u).mpr hvu
      rw [hNv] at hum
      simp only [Finset.mem_insert, Finset.mem_singleton] at hum
      rcases hum with rfl | rfl | rfl | rfl
      · exact ⟨b, hvb, hab.symm⟩
      · exact ⟨a, hva, hab⟩
      · exact ⟨d, hvd, hcd.symm⟩
      · exact ⟨c, hvc, hcd⟩
    · ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hvs⟩
        rcases hmem_classify s hs hvs with h | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨ht1, by simp⟩
        · exact ⟨ht2, by simp⟩
  · right
    refine ⟨?_, a, b, c, d, hne_ab, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm,
      hNv, hab, hnac, hnad, hnbc, hnbd, hcd, ?_⟩
    · refine ⟨c, hvc, ?_⟩
      rintro ⟨w, hvw, hwc⟩
      have hwm : w ∈ H.neighborFinset v := (mem_neighborFinset H v w).mpr hvw
      rw [hNv] at hwm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
      rcases hwm with rfl | rfl | rfl | rfl
      · exact hnac hwc
      · exact hnbc hwc
      · exact H.ne_of_adj hwc rfl
      · exact hcd hwc.symm
    · ext s
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hvs⟩
        rcases hmem_classify s hs hvs with h | ⟨h_cd, _⟩
        · exact h
        · exact (hcd h_cd).elim
      · rintro rfl
        exact ⟨ht1, by simp⟩

private lemma triCount_le_two [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) (v : W) :
    ((triSet H).filter (fun s => v ∈ s)).card ≤ 2 := by
  rcases vertex_tri_dichotomy H hdeg hc4 htri v with
    ⟨_, t1, t2, hne, _, _, hfilt⟩ | ⟨_, a, b, c, d, _, _, _, _, _, _, _, _, _, _, _, _, _, hfilt⟩
  · rw [hfilt, Finset.card_pair hne]
  · rw [hfilt, Finset.card_singleton]; omega

private lemma not_hasTwoTri_and_hasOneTri (v : W) : ¬ (HasTwoTri H v ∧ HasOneTri H v) := by
  rintro ⟨h2, u, hvu, hno⟩
  exact hno (h2 u hvu)

-- Theorem A: The triangle-intersection graph is completely acyclic!
private lemma triGraph_acyclic [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b)
    (hcyc : ∀ n, 5 ≤ n → ∀ x : ℕ → W, (∀ k, x (k + n) = x k) → (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1))) :
    ∀ m, 3 ≤ m → ∀ f : ℕ → Finset W, (∀ k, f (k + m) = f k) →
      (∀ k, f k ∈ triSet H) →
      (∀ k, f k ≠ f (k + 1) ∧ ∃ v, v ∈ f k ∧ v ∈ f (k + 1)) →
      (∀ a b, a < m → b < m → f a = f b → a = b) → False := by
  intro m hm f hf_per hf_T hf_adj hf_inj
  have hf_mod : ∀ k, f (k % m) = f k := by
    intro k
    have hdiv : k = k % m + m * (k / m) := (Nat.mod_add_div k m).symm
    conv_rhs => rw [hdiv]
    induction (k / m) with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hf_per, ih]
  -- Pick periodic intersection vertices v k ∈ f k ∩ f (k + 1)
  let v : ℕ → W := fun k => Classical.choose (hf_adj (k % m)).2
  have hv_per : ∀ k, v (k + m) = v k := by
    intro k; simp only [v, Nat.add_mod_right]
  have hv_mem1 : ∀ k, v k ∈ f k := by
    intro k
    have h := (Classical.choose_spec (hf_adj (k % m)).2).1
    exact (hf_mod k) ▸ h
  have hv_mem2 : ∀ k, v k ∈ f (k + 1) := by
    intro k
    have h := (Classical.choose_spec (hf_adj (k % m)).2).2
    have hmod : (k % m + 1) % m = (k + 1) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hfeq : f (k % m + 1) = f (k + 1) := by
      rw [← hf_mod (k % m + 1), hmod, hf_mod (k + 1)]
    exact hfeq ▸ h
  have hno3 : ∀ u s1 s2 s3, s1 ∈ triSet H → s2 ∈ triSet H → s3 ∈ triSet H →
      u ∈ s1 → u ∈ s2 → u ∈ s3 → s1 = s2 ∨ s1 = s3 ∨ s2 = s3 := by
    intro u s1 s2 s3 h1 h2 h3 hu1 hu2 hu3
    by_contra h
    push Not at h
    rcases h with ⟨h12, h13, h23⟩
    have hsub : ({s1, s2, s3} : Finset (Finset W)) ⊆ (triSet H).filter (fun s => u ∈ s) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rw [Finset.mem_filter]
      rcases hs with rfl | rfl | rfl
      · exact ⟨h1, hu1⟩
      · exact ⟨h2, hu2⟩
      · exact ⟨h3, hu3⟩
    have hcard3 : ({s1, s2, s3} : Finset (Finset W)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hle := triCount_le_two H hdeg hc4 htri u
    have := Finset.card_le_card hsub
    omega
  -- v is injective on 0..m-1
  have hv_inj : ∀ a b, a < m → b < m → v a = v b → a = b := by
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
    have hmem_a : v a ∈ f a := hv_mem1 a
    have hmem_a1 : v a ∈ f (a + 1) := hv_mem2 a
    have hmem_b : v a ∈ f b := hab ▸ hv_mem1 b
    have hmem_b1 : v a ∈ f (b + 1) := hab ▸ hv_mem2 b
    have hfa_ne : f a ≠ f (a + 1) := (hf_adj a).1
    have hfb_ne : f b ≠ f (b + 1) := (hf_adj b).1
    have hfb_eq : f b = f (a + 1) := by
      rcases hno3 (v a) (f a) (f (a + 1)) (f b) (hf_T a) (hf_T (a + 1)) (hf_T b)
          hmem_a hmem_a1 hmem_b with h | h | h
      · exact (hfa_ne h).elim
      · exact (hne (hf_inj a b ha hb h)).elim
      · exact h.symm
    have hba1 : b = a + 1 := by
      have ha1_lt : a + 1 < m := by omega
      exact (hf_inj (a + 1) b ha1_lt hb hfb_eq.symm).symm
    have hfb1_eq : f (b + 1) = f a := by
      rcases hno3 (v a) (f a) (f (a + 1)) (f (b + 1)) (hf_T a) (hf_T (a + 1)) (hf_T (b + 1))
          hmem_a hmem_a1 hmem_b1 with h | h | h
      · exact (hfa_ne h).elim
      · exact h.symm
      · rw [← hfb_eq] at h; exact (hfb_ne h).elim
    by_cases hb1 : b + 1 < m
    · have : b + 1 = a := hf_inj (b + 1) a hb1 ha hfb1_eq
      omega
    · have hb1m : b + 1 = m := by omega
      rw [hb1m, ← Nat.zero_add m, hf_per] at hfb1_eq
      have : 0 = a := hf_inj 0 a (by omega) ha hfb1_eq
      omega
  have hv_adj : ∀ k, H.Adj (v k) (v (k + 1)) := by
    intro k
    have hne : v k ≠ v (k + 1) := by
      intro heq
      have h1 : v (k % m) = v ((k + 1) % m) := by
        have hmk : v (k % m) = v k := by
          have hdiv : k = k % m + m * (k / m) := (Nat.mod_add_div k m).symm
          conv_rhs => rw [hdiv]
          induction (k / m) with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hv_per, ih]
        have hmk1 : v ((k + 1) % m) = v (k + 1) := by
          have hdiv : k + 1 = (k + 1) % m + m * ((k + 1) / m) := (Nat.mod_add_div (k + 1) m).symm
          conv_rhs => rw [hdiv]
          induction ((k + 1) / m) with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hv_per, ih]
        rw [hmk, hmk1, heq]
      have hmod := hv_inj (k % m) ((k + 1) % m) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
      have : k % m + 1 < m ∨ k % m + 1 = m := by
        have := Nat.mod_lt k (by omega : 0 < m); omega
      rcases this with hlt | heqm
      · have hmod1 : (k + 1) % m = k % m + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hlt]
        omega
      · have hmod1 : (k + 1) % m = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), heqm, Nat.mod_self]
        omega
    exact (Finset.mem_filter.mp (hf_T (k + 1))).2.2 (v k) (hv_mem2 k) (v (k + 1)) (hv_mem1 (k + 1)) hne
  have hv_tri : ∀ k, ∃ w, H.Adj (v k) w ∧ H.Adj w (v (k + 1)) := by
    intro k
    have hne : v k ≠ v (k + 1) := H.ne_of_adj (hv_adj k)
    obtain ⟨w, hws, hwu, hwv, _⟩ := tri_third_vertex H (hf_T (k + 1)) (hv_mem2 k) (hv_mem1 (k + 1)) hne
    have hs_adj := (Finset.mem_filter.mp (hf_T (k + 1))).2.2
    exact ⟨w, hs_adj (v k) (hv_mem2 k) w hws hwu.symm, hs_adj w hws (v (k + 1)) (hv_mem1 (k + 1)) hwv⟩
  by_cases hm5 : 5 ≤ m
  · obtain ⟨k, hk⟩ := hcyc m hm5 v hv_per hv_adj hv_inj
    exact hk (hv_tri k)
  · by_cases hm4 : m = 4
    · subst hm4
      have h01 := hv_adj 0
      have h12 := hv_adj 1
      have h23 := hv_adj 2
      have h30 : H.Adj (v 3) (v 0) := by
        have h := hv_adj 3
        have h40 : v 4 = v 0 := hv_per 0
        rwa [h40] at h
      rcases hc4 (v 0) (v 1) (v 2) (v 3) h01 h12 h23 h30 with h | h
      · have := hv_inj 0 2 (by omega) (by omega) h; omega
      · have := hv_inj 1 3 (by omega) (by omega) h; omega
    · have hm3 : m = 3 := by omega
      subst hm3
      have h01 : v 0 ≠ v 1 := H.ne_of_adj (hv_adj 0)
      have h12 : v 1 ≠ v 2 := H.ne_of_adj (hv_adj 1)
      have h20 : v 2 ≠ v 0 := by
        have h := H.ne_of_adj (hv_adj 2)
        have h30 : v 3 = v 0 := hv_per 0
        rwa [h30] at h
      have hv2_f0 : v 2 ∈ f 0 := by
        have h := hv_mem2 2
        have h30 : f 3 = f 0 := hf_per 0
        rwa [h30] at h
      obtain ⟨w0, hw0_f0, hw0_v2, hw0_v0, _⟩ := tri_third_vertex H (hf_T 0) hv2_f0 (hv_mem1 0) h20
      obtain ⟨w1, hw1_f1, hw1_v0, hw1_v1, _⟩ := tri_third_vertex H (hf_T 1) (hv_mem2 0) (hv_mem1 1) h01
      obtain ⟨w2, hw2_f2, hw2_v1, hw2_v2, _⟩ := tri_third_vertex H (hf_T 2) (hv_mem2 1) (hv_mem1 2) h12
      have hf01 : f 0 ≠ f 1 := fun h => by have := hf_inj 0 1 (by omega) (by omega) h; omega
      have hf02 : f 0 ≠ f 2 := fun h => by have := hf_inj 0 2 (by omega) (by omega) h; omega
      have hf12 : f 1 ≠ f 2 := fun h => by have := hf_inj 1 2 (by omega) (by omega) h; omega
      have hw0_v1 : w0 ≠ v 1 := fun h => by
        rcases hno3 (v 1) (f 0) (f 1) (f 2) (hf_T 0) (hf_T 1) (hf_T 2)
            (h ▸ hw0_f0) (hv_mem1 1) (hv_mem2 1) with e | e | e
        · exact hf01 e
        · exact hf02 e
        · exact hf12 e
      have hw1_v2 : w1 ≠ v 2 := fun h => by
        rcases hno3 (v 2) (f 0) (f 1) (f 2) (hf_T 0) (hf_T 1) (hf_T 2)
            hv2_f0 (h ▸ hw1_f1) (hv_mem1 2) with e | e | e
        · exact hf01 e
        · exact hf02 e
        · exact hf12 e
      have hw2_v0 : w2 ≠ v 0 := fun h => by
        rcases hno3 (v 0) (f 0) (f 1) (f 2) (hf_T 0) (hf_T 1) (hf_T 2)
            (hv_mem1 0) (hv_mem2 0) (h ▸ hw2_f2) with e | e | e
        · exact hf01 e
        · exact hf02 e
        · exact hf12 e
      have hw01 : w0 ≠ w1 := fun h => by
        have hle := tri_inter_le_one H hc4 (hf_T 0) (hf_T 1) hf01
        have hsub : ({w0, v 0} : Finset W) ⊆ f 0 ∩ f 1 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_inter]
          rcases hx with rfl | rfl
          · exact ⟨hw0_f0, h ▸ hw1_f1⟩
          · exact ⟨hv_mem1 0, hv_mem2 0⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hw0_v0] at this; omega
      have hw12 : w1 ≠ w2 := fun h => by
        have hle := tri_inter_le_one H hc4 (hf_T 1) (hf_T 2) hf12
        have hsub : ({w1, v 1} : Finset W) ⊆ f 1 ∩ f 2 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_inter]
          rcases hx with rfl | rfl
          · exact ⟨hw1_f1, h ▸ hw2_f2⟩
          · exact ⟨hv_mem1 1, hv_mem2 1⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hw1_v1] at this; omega
      have hw20 : w2 ≠ w0 := fun h => by
        have hle := tri_inter_le_one H hc4 (hf_T 2) (hf_T 0) hf02.symm
        have hsub : ({w2, v 2} : Finset W) ⊆ f 2 ∩ f 0 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_inter]
          rcases hx with rfl | rfl
          · exact ⟨hw2_f2, h ▸ hw0_f0⟩
          · exact ⟨hv_mem1 2, hv2_f0⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hw2_v2] at this; omega
      have a0 := (Finset.mem_filter.mp (hf_T 0)).2.2
      have a1 := (Finset.mem_filter.mp (hf_T 1)).2.2
      have a2 := (Finset.mem_filter.mp (hf_T 2)).2.2
      -- 6-cycle of triangle edges: v0 - w1 - v1 - w2 - v2 - w0 - v0
      let x : ℕ → W := fun k =>
        match k % 6 with
        | 0 => v 0
        | 1 => w1
        | 2 => v 1
        | 3 => w2
        | 4 => v 2
        | _ => w0
      have hx_per : ∀ k, x (k + 6) = x k := by intro k; simp [x]
      have hx_adj_tri : ∀ k, H.Adj (x k) (x (k + 1)) ∧ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1)) := by
        intro k
        have hmod : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
        have hlt : k % 6 < 6 := Nat.mod_lt k (by omega)
        simp only [x, hmod]
        have hm_cases : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
        rcases hm_cases with h | h | h | h | h | h <;> rw [h]
        · exact ⟨a1 (v 0) (hv_mem2 0) w1 hw1_f1 hw1_v0.symm,
            v 1, a1 (v 0) (hv_mem2 0) (v 1) (hv_mem1 1) h01, a1 (v 1) (hv_mem1 1) w1 hw1_f1 hw1_v1.symm⟩
        · exact ⟨a1 w1 hw1_f1 (v 1) (hv_mem1 1) hw1_v1,
            v 0, a1 w1 hw1_f1 (v 0) (hv_mem2 0) hw1_v0, a1 (v 0) (hv_mem2 0) (v 1) (hv_mem1 1) h01⟩
        · exact ⟨a2 (v 1) (hv_mem2 1) w2 hw2_f2 hw2_v1.symm,
            v 2, a2 (v 1) (hv_mem2 1) (v 2) (hv_mem1 2) h12, a2 (v 2) (hv_mem1 2) w2 hw2_f2 hw2_v2.symm⟩
        · exact ⟨a2 w2 hw2_f2 (v 2) (hv_mem1 2) hw2_v2,
            v 1, a2 w2 hw2_f2 (v 1) (hv_mem2 1) hw2_v1, a2 (v 1) (hv_mem2 1) (v 2) (hv_mem1 2) h12⟩
        · exact ⟨a0 (v 2) hv2_f0 w0 hw0_f0 hw0_v2.symm,
            v 0, a0 (v 2) hv2_f0 (v 0) (hv_mem1 0) h20, a0 (v 0) (hv_mem1 0) w0 hw0_f0 hw0_v0.symm⟩
        · exact ⟨a0 w0 hw0_f0 (v 0) (hv_mem1 0) hw0_v0,
            v 2, a0 w0 hw0_f0 (v 2) hv2_f0 hw0_v2, a0 (v 2) hv2_f0 (v 0) (hv_mem1 0) h20⟩
      have hx_inj : ∀ a b, a < 6 → b < 6 → x a = x b → a = b := by
        intro a b ha hb hab
        have ha_c : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
        have hb_c : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
        rcases ha_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [x] at hab <;>
        (first | rfl | exact (hw1_v0.symm hab).elim | exact (h01 hab).elim |
          exact (hw2_v0.symm hab).elim | exact (h20.symm hab).elim | exact (hw0_v0.symm hab).elim |
          exact (hw1_v0 hab).elim | exact (hw1_v1 hab).elim | exact (hw12 hab).elim |
          exact (hw1_v2 hab).elim | exact (hw01.symm hab).elim | exact (h01.symm hab).elim |
          exact (hw1_v1.symm hab).elim | exact (hw2_v1.symm hab).elim | exact (h12 hab).elim |
          exact (hw0_v1.symm hab).elim | exact (hw2_v0 hab).elim | exact (hw12.symm hab).elim |
          exact (hw2_v1 hab).elim | exact (hw2_v2 hab).elim | exact (hw20 hab).elim |
          exact (h20 hab).elim | exact (hw1_v2.symm hab).elim | exact (h12.symm hab).elim |
          exact (hw2_v2.symm hab).elim | exact (hw0_v2.symm hab).elim | exact (hw0_v0 hab).elim |
          exact (hw01 hab).elim | exact (hw0_v1 hab).elim | exact (hw20.symm hab).elim |
          exact (hw0_v2 hab).elim)
      obtain ⟨k, hk⟩ := hcyc 6 (by omega) x hx_per (fun k => (hx_adj_tri k).1) hx_inj
      exact hk (hx_adj_tri k).2

-- Every nonempty finite acyclic graph has a vertex of degree <= 1
private lemma acyclic_exists_deg_le_one {α : Type*} [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R]
    (h_irrefl : ∀ x, ¬ R x x)
    (S : Finset α) (hS : S.Nonempty)
    (hacyc : ∀ m, 3 ≤ m → ∀ f : ℕ → α, (∀ k, f (k + m) = f k) →
      (∀ k, f k ∈ S) → (∀ k, R (f k) (f (k + 1))) →
      (∀ a b, a < m → b < m → f a = f b → a = b) → False) :
    ∃ x ∈ S, (S.filter (R x)).card ≤ 1 := by
  classical
  by_contra hno
  push Not at hno
  -- Every x ∈ S has >= 2 R-neighbors in S; build an infinite non-backtracking walk in S
  obtain ⟨x0, hx0⟩ := hS
  have hstep : ∀ x y : α, x ∈ S → ∃ z ∈ S, R x z ∧ z ≠ y := by
    intro x y hx
    have hge2 : 2 ≤ (S.filter (R x)).card := hno x hx
    have hpos : 0 < ((S.filter (R x)).erase y).card := by
      have := Finset.card_erase_le (s := S.filter (R x)) (a := y)
      by_cases hy : y ∈ S.filter (R x)
      · rw [Finset.card_erase_of_mem hy]; omega
      · rw [Finset.erase_eq_of_notMem hy]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hzy : z ≠ y := Finset.ne_of_mem_erase hz
    have hzm := Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)
    exact ⟨z, hzm.1, hzm.2, hzy⟩
  let walk : ℕ → {p : α × α // p.1 ∈ S ∧ p.2 ∈ S ∧ R p.1 p.2} :=
    Nat.rec
      (let h1 := hstep x0 x0 hx0
       ⟨(x0, Classical.choose h1), hx0, (Classical.choose_spec h1).1, (Classical.choose_spec h1).2.1⟩)
      (fun _ prev =>
       let hnext := hstep prev.1.2 prev.1.1 prev.2.2.1
       ⟨(prev.1.2, Classical.choose hnext), prev.2.2.1,
         (Classical.choose_spec hnext).1, (Classical.choose_spec hnext).2.1⟩)
  let g : ℕ → α := fun k => (walk k).1.1
  have hg_mem : ∀ k, g k ∈ S := fun k => (walk k).2.1
  have hg_next : ∀ k, (walk k).1.2 = g (k + 1) := fun _ => rfl
  have hg_adj : ∀ k, R (g k) (g (k + 1)) := fun k => by
    have h := (walk k).2.2.2; rwa [hg_next k] at h
  have hg_noback : ∀ k, g (k + 2) ≠ g k := fun k => by
    have hspec := Classical.choose_spec (hstep (walk k).1.2 (walk k).1.1 (walk k).2.2.1)
    exact hspec.2.2
  -- Pigeonhole: there exist i < j with g i = g j
  have hex_rep : ∃ d, 0 < d ∧ ∃ i, g i = g (i + d) := by
    have hnotinj : ¬ Function.Injective (fun k : Fin (S.card + 1) => (⟨g k.val, hg_mem k.val⟩ : {x // x ∈ S})) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard
      omega
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    have hval : g a.val = g b.val := congrArg Subtype.val hab
    have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact ⟨b.val - a.val, by omega, a.val, by rw [Nat.add_sub_cancel' (by omega)]; exact hval⟩
    · exact ⟨a.val - b.val, by omega, b.val, by rw [Nat.add_sub_cancel' (by omega)]; exact hval.symm⟩
  let m := Nat.find hex_rep
  have hm_spec := Nat.find_spec hex_rep
  have hm_pos : 0 < m := hm_spec.1
  obtain ⟨i0, hi0_raw⟩ := hm_spec.2
  have hi0 : g i0 = g (i0 + m) := hi0_raw
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have h12 : m = 1 ∨ m = 2 := by omega
    rcases h12 with hm1 | hm2
    · rw [hm1] at hi0
      exact h_irrefl (g i0) (hi0 ▸ hg_adj i0)
    · rw [hm2] at hi0
      exact hg_noback i0 hi0.symm
  -- Build periodic cycle f k = g (i0 + k % m)
  let f : ℕ → α := fun k => g (i0 + k % m)
  have hf_per : ∀ k, f (k + m) = f k := by intro k; simp [f]
  have hf_mem : ∀ k, f k ∈ S := fun k => hg_mem _
  have hf_adj : ∀ k, R (f k) (f (k + 1)) := by
    intro k
    have hlt := Nat.mod_lt k hm_pos
    by_cases hlast : k % m + 1 < m
    · have hmod1 : (k + 1) % m = k % m + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hlast]
      simp only [f, hmod1, ← Nat.add_assoc]
      exact hg_adj (i0 + k % m)
    · have heqm : k % m + 1 = m := by omega
      have hmod1 : (k + 1) % m = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), heqm, Nat.mod_self]
      simp only [f, hmod1, Nat.add_zero]
      have h1 := hg_adj (i0 + k % m)
      rw [Nat.add_assoc, heqm, ← hi0] at h1
      exact h1
  have hf_inj : ∀ a b, a < m → b < m → f a = f b → a = b := by
    intro a b ha hb hab
    by_contra hne
    simp only [f, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsmall : b - a < m := by omega
      have hnot := Nat.find_min hex_rep hsmall
      exact hnot ⟨by omega, i0 + a, by rw [Nat.add_assoc, Nat.add_sub_cancel' (by omega)]; exact hab⟩
    · have hsmall : a - b < m := by omega
      have hnot := Nat.find_min hex_rep hsmall
      exact hnot ⟨by omega, i0 + b, by rw [Nat.add_assoc, Nat.add_sub_cancel' (by omega)]; exact hab.symm⟩
  exact hacyc m hm_ge3 f hf_per hf_mem hf_adj hf_inj

-- Sum of degrees in a nonempty finite acyclic graph is <= 2 * (|S| - 1)
private lemma acyclic_sum_deg_le {α : Type*} [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R]
    (h_irrefl : ∀ x, ¬ R x x) (h_symm : ∀ x y, R x y → R y x)
    (n : ℕ) :
    ∀ S : Finset α, S.card = n → S.Nonempty →
    (∀ m, 3 ≤ m → ∀ f : ℕ → α, (∀ k, f (k + m) = f k) →
      (∀ k, f k ∈ S) → (∀ k, R (f k) (f (k + 1))) →
      (∀ a b, a < m → b < m → f a = f b → a = b) → False) →
    ∑ x ∈ S, (S.filter (R x)).card ≤ 2 * (S.card - 1) := by
  induction n with
  | zero => intro S hcard hne; exfalso; have := Finset.card_pos.mpr hne; omega
  | succ k ih =>
    intro S hcard hne hacyc
    by_cases hk : k = 0
    · subst hk
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.sub_self, Nat.mul_zero]
      have hemp : ({x} : Finset α).filter (R x) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hr⟩; exact h_irrefl y hr
      rw [hemp, Finset.card_empty]
    · obtain ⟨v, hvS, hv_deg⟩ := acyclic_exists_deg_le_one R h_irrefl S hne hacyc
      let S' := S.erase v
      have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem hvS, hcard]; omega
      have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hS'_acyc : ∀ m, 3 ≤ m → ∀ f : ℕ → α, (∀ j, f (j + m) = f j) →
          (∀ j, f j ∈ S') → (∀ j, R (f j) (f (j + 1))) →
          (∀ a b, a < m → b < m → f a = f b → a = b) → False := by
        intro m hm f hp hfm ha hi
        exact hacyc m hm f hp (fun j => Finset.mem_of_mem_erase (hfm j)) ha hi
      have hih := ih S' hS'_card hS'_ne hS'_acyc
      have hsplit : ∑ x ∈ S, (S.filter (R x)).card =
          (S.filter (R v)).card + ∑ x ∈ S', (S.filter (R x)).card := by
        rw [← Finset.add_sum_erase S (fun x => (S.filter (R x)).card) hvS]
      have hdiff : ∑ x ∈ S', (S.filter (R x)).card =
          ∑ x ∈ S', (S'.filter (R x)).card + (S.filter (R v)).card := by
        have hpt : ∀ x ∈ S', (S.filter (R x)).card =
            (S'.filter (R x)).card + if R v x then 1 else 0 := by
          intro x hx
          have hxv : x ≠ v := Finset.ne_of_mem_erase hx
          have hS_eq : S = insert v S' := (Finset.insert_erase hvS).symm
          conv_lhs => rw [hS_eq, Finset.filter_insert]
          by_cases hrvx : R v x
          · have hr : R x v := h_symm v x hrvx
            rw [if_pos hr, if_pos hrvx, Finset.card_insert_of_notMem]
            intro hmem; exact (Finset.notMem_erase v S) (Finset.mem_filter.mp hmem).1
          · have hr : ¬ R x v := fun h => hrvx (h_symm x v h)
            rw [if_neg hr, if_neg hrvx, Nat.add_zero]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext x
        simp only [Finset.mem_filter, S', Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hxS⟩, hrvx⟩; exact ⟨hxS, hrvx⟩
        · rintro ⟨hxS, hrvx⟩; exact ⟨⟨fun h => h_irrefl v (h ▸ hrvx), hxS⟩, hrvx⟩
      rw [hsplit, hdiff]
      omega

-- Theorem B: |V1| >= |V2| + 3!
private lemma oneTri_ge_twoTri_add_three [DecidableEq W]
    (hne : Nonempty W) (hdeg : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b)
    (hcyc : ∀ n, 5 ≤ n → ∀ x : ℕ → W, (∀ k, x (k + n) = x k) → (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1))) :
    Nat.card {v : W // HasTwoTri H v} + 3 ≤ Nat.card {v : W // HasOneTri H v} := by
  let T := triSet H
  have hT_ne : T.Nonempty := by
    obtain ⟨v0⟩ := hne
    obtain ⟨a, b, hva, hvb, hab⟩ := htri v0
    exact ⟨{v0, a, b}, mem_triSet_triple H hva hvb hab⟩
  let QAdj : Finset W → Finset W → Prop := fun s t => s ≠ t ∧ (s ∩ t).Nonempty
  have hQ_irrefl : ∀ s, ¬ QAdj s s := fun _ h => h.1 rfl
  have hQ_symm : ∀ s t, QAdj s t → QAdj t s := by
    rintro s t ⟨hne, ⟨v, hv⟩⟩
    exact ⟨hne.symm, ⟨v, by rwa [Finset.inter_comm]⟩⟩
  have hQ_acyc : ∀ m, 3 ≤ m → ∀ f : ℕ → Finset W, (∀ k, f (k + m) = f k) →
      (∀ k, f k ∈ T) → (∀ k, QAdj (f k) (f (k + 1))) →
      (∀ a b, a < m → b < m → f a = f b → a = b) → False := by
    intro m hm f hp hfm ha hi
    exact triGraph_acyclic H hdeg hc4 htri hcyc m hm f hp hfm
      (fun k => ⟨(ha k).1, let ⟨v, hv⟩ := (ha k).2; ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩⟩) hi
  have hsum_deg := acyclic_sum_deg_le QAdj hQ_irrefl hQ_symm T.card T rfl hT_ne hQ_acyc
  -- For each t ∈ T, (T.filter (QAdj t)).card = (t.filter (HasTwoTri H)).card
  have hdeg_eq : ∀ t ∈ T, (T.filter (QAdj t)).card = (t.filter (HasTwoTri H)).card := by
    intro t ht
    refine Finset.card_bij (fun s _ => Classical.choose (Finset.mem_filter.mp ‹s ∈ T.filter (QAdj t)›).2.2) ?_ ?_ ?_
    · intro s hs
      have hsm := Finset.mem_filter.mp hs
      set v := Classical.choose hsm.2.2
      have hv_inter : v ∈ t ∩ s := Classical.choose_spec hsm.2.2
      rw [Finset.mem_inter] at hv_inter
      rw [Finset.mem_filter]
      refine ⟨hv_inter.1, ?_⟩
      rcases vertex_tri_dichotomy H hdeg hc4 htri v with ⟨h2, _⟩ | ⟨_, a, b, c, d, _, _, _, _, _, _, _, _, _, _, _, _, _, hfilt⟩
      · exact h2
      · exfalso
        have ht_in : t ∈ ({({v, a, b} : Finset W)} : Finset (Finset W)) := by
          rw [← hfilt, Finset.mem_filter]; exact ⟨ht, hv_inter.1⟩
        have hs_in : s ∈ ({({v, a, b} : Finset W)} : Finset (Finset W)) := by
          rw [← hfilt, Finset.mem_filter]; exact ⟨hsm.1, hv_inter.2⟩
        simp only [Finset.mem_singleton] at ht_in hs_in
        exact hsm.2.1 (ht_in.trans hs_in.symm)
    · intro s1 hs1 s2 hs2 heq
      have h1 := Finset.mem_filter.mp hs1
      have h2 := Finset.mem_filter.mp hs2
      set v1 := Classical.choose h1.2.2
      set v2 := Classical.choose h2.2.2
      have hv1 : v1 ∈ t ∩ s1 := Classical.choose_spec h1.2.2
      have hv2 : v2 ∈ t ∩ s2 := Classical.choose_spec h2.2.2
      rw [Finset.mem_inter] at hv1 hv2
      have hv1_s2 : v1 ∈ s2 := heq ▸ hv2.2
      rcases vertex_tri_dichotomy H hdeg hc4 htri v1 with ⟨_, r1, r2, hne_r, _, _, hfilt⟩ | ⟨_, a, b, c, d, _, _, _, _, _, _, _, _, _, _, _, _, _, hfilt⟩
      · have mt : t ∈ ({r1, r2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨ht, hv1.1⟩
        have m1 : s1 ∈ ({r1, r2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨h1.1, hv1.2⟩
        have m2 : s2 ∈ ({r1, r2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨h2.1, hv1_s2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at mt m1 m2
        rcases mt with rfl | rfl
        · have h1r := m1.resolve_left h1.2.1.symm
          have h2r := m2.resolve_left h2.2.1.symm
          exact h1r.trans h2r.symm
        · have h1r := m1.resolve_right h1.2.1.symm
          have h2r := m2.resolve_right h2.2.1.symm
          exact h1r.trans h2r.symm
      · exfalso
        have mt : t ∈ ({({v1, a, b} : Finset W)} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨ht, hv1.1⟩
        have m1 : s1 ∈ ({({v1, a, b} : Finset W)} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨h1.1, hv1.2⟩
        simp only [Finset.mem_singleton] at mt m1
        exact h1.2.1 (mt.trans m1.symm)
    · intro v hv
      rw [Finset.mem_filter] at hv
      rcases vertex_tri_dichotomy H hdeg hc4 htri v with ⟨_, r1, r2, hne_r, hr1, hr2, hfilt⟩ | ⟨h1, _⟩
      · have mt : t ∈ ({r1, r2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨ht, hv.1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at mt
        have hr1v : v ∈ r1 := (Finset.mem_filter.mp (by rw [hfilt]; simp : r1 ∈ (triSet H).filter (fun s => v ∈ s))).2
        have hr2v : v ∈ r2 := (Finset.mem_filter.mp (by rw [hfilt]; simp : r2 ∈ (triSet H).filter (fun s => v ∈ s))).2
        rcases mt with rfl | rfl
        · have hs_mem : r2 ∈ T.filter (QAdj t) :=
            Finset.mem_filter.mpr ⟨hr2, hne_r, ⟨v, Finset.mem_inter.mpr ⟨hv.1, hr2v⟩⟩⟩
          refine ⟨r2, hs_mem, ?_⟩
          have hch := Classical.choose_spec (Finset.mem_filter.mp hs_mem).2.2
          have hle := tri_inter_le_one H hc4 ht hr2 hne_r
          exact Finset.card_le_one.mp hle _ hch v (Finset.mem_inter.mpr ⟨hv.1, hr2v⟩)
        · have hs_mem : r1 ∈ T.filter (QAdj t) :=
            Finset.mem_filter.mpr ⟨hr1, hne_r.symm, ⟨v, Finset.mem_inter.mpr ⟨hv.1, hr1v⟩⟩⟩
          refine ⟨r1, hs_mem, ?_⟩
          have hch := Classical.choose_spec (Finset.mem_filter.mp hs_mem).2.2
          have hle := tri_inter_le_one H hc4 ht hr1 hne_r.symm
          exact Finset.card_le_one.mp hle _ hch v (Finset.mem_inter.mpr ⟨hv.1, hr1v⟩)
      · exact (not_hasTwoTri_and_hasOneTri H v ⟨hv.2, h1⟩).elim
  let V1 := Finset.univ.filter (HasOneTri H)
  let V2 := Finset.univ.filter (HasTwoTri H)
  -- Double count ∑ t ∈ T, (t.filter (HasTwoTri H)).card = 2 * V2.card
  have hsum_V2 : ∑ t ∈ T, (t.filter (HasTwoTri H)).card = 2 * V2.card := by
    have hlhs : ∑ t ∈ T, (t.filter (HasTwoTri H)).card =
        ∑ v ∈ V2, (T.filter (fun t => v ∈ t)).card := by
      trans ∑ t ∈ T, ∑ v ∈ V2, if v ∈ t then 1 else 0
      · refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext v; simp [V2, and_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.card_filter]
    rw [hlhs]
    have hpt : ∀ v ∈ V2, (T.filter (fun t => v ∈ t)).card = 2 := by
      intro v hv
      have hv2 : HasTwoTri H v := (Finset.mem_filter.mp hv).2
      rcases vertex_tri_dichotomy H hdeg hc4 htri v with ⟨_, r1, r2, hne_r, _, _, hfilt⟩ | ⟨h1, _⟩
      · rw [show T = triSet H from rfl, hfilt, Finset.card_pair hne_r]
      · exact (not_hasTwoTri_and_hasOneTri H v ⟨hv2, h1⟩).elim
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Double count 3 * T.card = V1.card + 2 * V2.card
  have hsum_all : 3 * T.card = V1.card + 2 * V2.card := by
    have h1 : ∑ t ∈ T, t.card = 3 * T.card := by
      have hpt : ∀ t ∈ T, t.card = 3 := fun t ht => (Finset.mem_filter.mp ht).2.1
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ t ∈ T, t.card = ∑ v : W, (T.filter (fun t => v ∈ t)).card := by
      trans ∑ t ∈ T, ∑ v : W, if v ∈ t then 1 else 0
      · refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext v; simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.card_filter]
    have hdisj : Disjoint V1 V2 := Finset.disjoint_left.mpr (fun v h1 h2 =>
      not_hasTwoTri_and_hasOneTri H v ⟨(Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h1).2⟩)
    have hunion : V1 ∪ V2 = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, V1, V2]
      rcases vertex_tri_dichotomy H hdeg hc4 htri v with ⟨h2, _⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1
    have h3 : ∑ v : W, (T.filter (fun t => v ∈ t)).card = V1.card + 2 * V2.card := by
      rw [← hunion, Finset.sum_union hdisj]
      have hs1 : ∑ v ∈ V1, (T.filter (fun t => v ∈ t)).card = V1.card := by
        have hpt : ∀ v ∈ V1, (T.filter (fun t => v ∈ t)).card = 1 := by
          intro v hv
          have hv1 : HasOneTri H v := (Finset.mem_filter.mp hv).2
          rcases vertex_tri_dichotomy H hdeg hc4 htri v with ⟨h2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfilt⟩
          · exact (not_hasTwoTri_and_hasOneTri H v ⟨h2, hv1⟩).elim
          · rw [show T = triSet H from rfl, hfilt, Finset.card_singleton]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
      have hs2 : ∑ v ∈ V2, (T.filter (fun t => v ∈ t)).card = 2 * V2.card := by
        have hpt : ∀ v ∈ V2, (T.filter (fun t => v ∈ t)).card = 2 := by
          intro v hv
          have hv2 : HasTwoTri H v := (Finset.mem_filter.mp hv).2
          rcases vertex_tri_dichotomy H hdeg hc4 htri v with ⟨_, r1, r2, hne_r, _, _, hfilt⟩ | ⟨h1, _⟩
          · rw [show T = triSet H from rfl, hfilt, Finset.card_pair hne_r]
          · exact (not_hasTwoTri_and_hasOneTri H v ⟨hv2, h1⟩).elim
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hs1, hs2]
    omega
  have h2V2_le : 2 * V2.card ≤ 2 * (T.card - 1) := by
    rw [← hsum_V2, ← Finset.sum_congr rfl hdeg_eq]
    exact hsum_deg
  have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
  have hV_ineq : V2.card + 3 ≤ V1.card := by omega
  have hnc1 : Nat.card {v : W // HasOneTri H v} = V1.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hnc2 : Nat.card {v : W // HasTwoTri H v} = V2.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

-- From any 1-triangle vertex v, the 2-ball has 15 vertices, so 15 <= |W|
private lemma card_ge_15_of_oneTri [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b)
    {v : W} (hv1 : HasOneTri H v) : 15 ≤ Fintype.card W := by
  rcases vertex_tri_dichotomy H hdeg hc4 htri v with ⟨h2, _⟩ |
    ⟨_, a, b, c, d, hab, hac, had, hbc, hbd, hcd, hNv, eab, nac, nad, nbc, nbd, ncd, _⟩
  · exact (not_hasTwoTri_and_hasOneTri H v ⟨h2, hv1⟩).elim
  have hva : H.Adj v a := (mem_neighborFinset H v a).mp (by rw [hNv]; simp)
  have hvb : H.Adj v b := (mem_neighborFinset H v b).mp (by rw [hNv]; simp)
  have hvc : H.Adj v c := (mem_neighborFinset H v c).mp (by rw [hNv]; simp)
  have hvd : H.Adj v d := (mem_neighborFinset H v d).mp (by rw [hNv]; simp)
  let B0 := insert v (H.neighborFinset v)
  let A := ((H.neighborFinset a).erase v).erase b
  let B := ((H.neighborFinset b).erase v).erase a
  let C := (H.neighborFinset c).erase v
  let D := (H.neighborFinset d).erase v
  have hB0c : B0.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]), card_neighborFinset_eq_degree, hdeg v]
  have hAc : A.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(H.ne_of_adj hvb).symm, (mem_neighborFinset H a b).mpr eab⟩),
        Finset.card_erase_of_mem ((mem_neighborFinset H a v).mpr hva.symm),
        card_neighborFinset_eq_degree, hdeg a]
  have hBc : B.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(H.ne_of_adj hva).symm, (mem_neighborFinset H b a).mpr eab.symm⟩),
        Finset.card_erase_of_mem ((mem_neighborFinset H b v).mpr hvb.symm),
        card_neighborFinset_eq_degree, hdeg b]
  have hCc : C.card = 3 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset H c v).mpr hvc.symm),
        card_neighborFinset_eq_degree, hdeg c]
  have hDc : D.card = 3 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset H d v).mpr hvd.symm),
        card_neighborFinset_eq_degree, hdeg d]
  have hB0A : Disjoint B0 A := Finset.disjoint_left.mpr fun x hxB0 hxA => by
    have hxb : x ≠ b := Finset.ne_of_mem_erase hxA
    have hxv : x ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxA)
    have hax : H.Adj a x := (mem_neighborFinset H a x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxA))
    simp only [B0, Finset.mem_insert, hNv, Finset.mem_singleton] at hxB0
    rcases hxB0 with rfl | rfl | rfl | rfl | rfl
    · exact hxv rfl
    · exact H.ne_of_adj hax rfl
    · exact hxb rfl
    · exact nac hax
    · exact nad hax
  have hB0B : Disjoint B0 B := Finset.disjoint_left.mpr fun x hxB0 hxB => by
    have hxa : x ≠ a := Finset.ne_of_mem_erase hxB
    have hxv : x ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxB)
    have hbx : H.Adj b x := (mem_neighborFinset H b x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxB))
    simp only [B0, Finset.mem_insert, hNv, Finset.mem_singleton] at hxB0
    rcases hxB0 with rfl | rfl | rfl | rfl | rfl
    · exact hxv rfl
    · exact hxa rfl
    · exact H.ne_of_adj hbx rfl
    · exact nbc hbx
    · exact nbd hbx
  have hB0C : Disjoint B0 C := Finset.disjoint_left.mpr fun x hxB0 hxC => by
    have hxv : x ≠ v := Finset.ne_of_mem_erase hxC
    have hcx : H.Adj c x := (mem_neighborFinset H c x).mp (Finset.mem_of_mem_erase hxC)
    simp only [B0, Finset.mem_insert, hNv, Finset.mem_singleton] at hxB0
    rcases hxB0 with rfl | rfl | rfl | rfl | rfl
    · exact hxv rfl
    · exact nac hcx.symm
    · exact nbc hcx.symm
    · exact H.ne_of_adj hcx rfl
    · exact ncd hcx
  have hB0D : Disjoint B0 D := Finset.disjoint_left.mpr fun x hxB0 hxD => by
    have hxv : x ≠ v := Finset.ne_of_mem_erase hxD
    have hdx : H.Adj d x := (mem_neighborFinset H d x).mp (Finset.mem_of_mem_erase hxD)
    simp only [B0, Finset.mem_insert, hNv, Finset.mem_singleton] at hxB0
    rcases hxB0 with rfl | rfl | rfl | rfl | rfl
    · exact hxv rfl
    · exact nad hdx.symm
    · exact nbd hdx.symm
    · exact ncd hdx.symm
    · exact H.ne_of_adj hdx rfl
  have hdisj2 : ∀ u1 u2, H.Adj v u1 → H.Adj v u2 → u1 ≠ u2 →
      Disjoint ((H.neighborFinset u1).erase v) ((H.neighborFinset u2).erase v) := by
    intro u1 u2 hu1 hu2 hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx1
    have h1 : H.Adj u1 x := (mem_neighborFinset H u1 x).mp (Finset.mem_of_mem_erase hx1)
    have h2 : H.Adj u2 x := (mem_neighborFinset H u2 x).mp (Finset.mem_of_mem_erase hx2)
    rcases hc4 v u1 x u2 hu1 h1 h2.symm hu2.symm with h | h
    · exact hxv h.symm
    · exact hne h
  have hAB : Disjoint A B := (hdisj2 a b hva hvb hab).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hAC : Disjoint A C := (hdisj2 a c hva hvc hac).mono (Finset.erase_subset _ _) (Finset.Subset.refl _)
  have hAD : Disjoint A D := (hdisj2 a d hva hvd had).mono (Finset.erase_subset _ _) (Finset.Subset.refl _)
  have hBC : Disjoint B C := (hdisj2 b c hvb hvc hbc).mono (Finset.erase_subset _ _) (Finset.Subset.refl _)
  have hBD : Disjoint B D := (hdisj2 b d hvb hvd hbd).mono (Finset.erase_subset _ _) (Finset.Subset.refl _)
  have hCD : Disjoint C D := hdisj2 c d hvc hvd hcd
  have hcard15 : (B0 ∪ A ∪ B ∪ C ∪ D).card = 15 := by
    rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hB0D, hAD, hBD, hCD]),
        Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hB0C, hAC, hBC]),
        Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hB0B, hAB]),
        Finset.card_union_of_disjoint hB0A]
    omega
  have := Finset.card_le_univ (B0 ∪ A ∪ B ∪ C ∪ D)
  omega

-- Theorem C: When every vertex lies in a unique triangle, distinct triangles share at most one edge,
-- 3 ∣ |W|, and 21 ≤ |W| (triangle-inflation of a simple 6-regular graph)!
private lemma unique_tri_disjoint [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b)
    (hall1 : ∀ v, HasOneTri H v)
    {s t : Finset W} (hs : s ∈ triSet H) (ht : t ∈ triSet H) (hne : s ≠ t) :
    Disjoint s t := by
  refine Finset.disjoint_left.mpr fun v hvs hvt => ?_
  rcases vertex_tri_dichotomy H hdeg hc4 htri v with ⟨h2, _⟩ |
    ⟨_, a, b, c, d, _, _, _, _, _, _, _, _, _, _, _, _, _, hfilt⟩
  · exact not_hasTwoTri_and_hasOneTri H v ⟨h2, hall1 v⟩
  · have ms : s ∈ ({({v, a, b} : Finset W)} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨hs, hvs⟩
    have mt : t ∈ ({({v, a, b} : Finset W)} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨ht, hvt⟩
    simp only [Finset.mem_singleton] at ms mt
    exact hne (ms.trans mt.symm)

private lemma unique_tri_at_most_one_edge [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b)
    (hall1 : ∀ v, HasOneTri H v)
    {s t : Finset W} (hs : s ∈ triSet H) (ht : t ∈ triSet H) (hne : s ≠ t)
    {a1 a2 b1 b2 : W} (ha1 : a1 ∈ s) (ha2 : a2 ∈ s) (hb1 : b1 ∈ t) (hb2 : b2 ∈ t)
    (e1 : H.Adj a1 b1) (e2 : H.Adj a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hdisj := unique_tri_disjoint H hdeg hc4 htri hall1 hs ht hne
  have hsa := (Finset.mem_filter.mp hs).2.2
  have hta := (Finset.mem_filter.mp ht).2.2
  by_cases ha : a1 = a2
  · refine ⟨ha, ?_⟩
    by_contra hb
    rw [← ha] at e2
    have htri2 : ({a1, b1, b2} : Finset W) ∈ triSet H := mem_triSet_triple H e1 e2 (hta b1 hb1 b2 hb2 hb)
    have hne_s : ({a1, b1, b2} : Finset W) ≠ s := fun heq =>
      Finset.disjoint_left.mp hdisj (heq ▸ (by simp : b1 ∈ ({a1, b1, b2} : Finset W))) hb1
    exact Finset.disjoint_left.mp (unique_tri_disjoint H hdeg hc4 htri hall1 htri2 hs hne_s) (by simp) ha1
  · by_cases hb : b1 = b2
    · exfalso
      rw [← hb] at e2
      have htri2 : ({b1, a1, a2} : Finset W) ∈ triSet H := mem_triSet_triple H e1.symm e2.symm (hsa a1 ha1 a2 ha2 ha)
      have hne_t : ({b1, a1, a2} : Finset W) ≠ t := fun heq =>
        Finset.disjoint_left.mp hdisj ha1 (heq ▸ (by simp : a1 ∈ ({b1, a1, a2} : Finset W)))
      exact Finset.disjoint_left.mp (unique_tri_disjoint H hdeg hc4 htri hall1 htri2 ht hne_t) (by simp) hb1
    · exfalso
      rcases hc4 a1 a2 b2 b1 (hsa a1 ha1 a2 ha2 ha) e2 (hta b2 hb2 b1 hb1 (Ne.symm hb)) e1.symm with h | h
      · exact Finset.disjoint_left.mp hdisj ha1 (h ▸ hb2)
      · exact Finset.disjoint_left.mp hdisj ha2 (h ▸ hb1)

private lemma unique_tri_card_ge_21_and_dvd3 [DecidableEq W]
    (hne : Nonempty W) (hdeg : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b)
    (hall1 : ∀ v, HasOneTri H v) :
    21 ≤ Fintype.card W ∧ 3 ∣ Fintype.card W := by
  let T := triSet H
  have hcov : ∀ v : W, ∃! t ∈ T, v ∈ t := by
    intro v
    rcases vertex_tri_dichotomy H hdeg hc4 htri v with ⟨h2, _⟩ |
      ⟨_, a, b, c, d, _, _, _, _, _, _, _, _, _, _, _, _, _, hfilt⟩
    · exact (not_hasTwoTri_and_hasOneTri H v ⟨h2, hall1 v⟩).elim
    · have ht_in : ({v, a, b} : Finset W) ∈ T.filter (fun s => v ∈ s) := by rw [show T = triSet H from rfl, hfilt]; simp
      have htm := Finset.mem_filter.mp ht_in
      refine ⟨{v, a, b}, htm, ?_⟩
      intro s hs
      have : s ∈ ({({v, a, b} : Finset W)} : Finset (Finset W)) := by
        rw [← hfilt, Finset.mem_filter]; exact hs
      exact Finset.mem_singleton.mp this
  let triOf : W → Finset W := fun v => Classical.choose (hcov v)
  have htriOf_mem : ∀ v, triOf v ∈ T := fun v => (Classical.choose_spec (hcov v)).1.1
  have htriOf_in : ∀ v, v ∈ triOf v := fun v => (Classical.choose_spec (hcov v)).1.2
  have htriOf_eq : ∀ v t, t ∈ T → v ∈ t → t = triOf v :=
    fun v t ht hvt => (Classical.choose_spec (hcov v)).2 t ⟨ht, hvt⟩
  -- 3 * T.card = Fintype.card W
  have hcard_eq : Fintype.card W = 3 * T.card := by
    have h1 : ∑ t ∈ T, t.card = 3 * T.card := by
      rw [Finset.sum_congr rfl (fun t ht => (Finset.mem_filter.mp ht).2.1),
          Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ t ∈ T, t.card = Fintype.card W := by
      have hunion : T.biUnion id = Finset.univ := by
        ext v; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
        exact ⟨triOf v, htriOf_mem v, htriOf_in v⟩
      have hpw : (T : Set (Finset W)).PairwiseDisjoint id := fun s hs t ht hst =>
        unique_tri_disjoint H hdeg hc4 htri hall1 hs ht hst
      have hbi := Finset.card_biUnion hpw
      rw [hunion, Finset.card_univ] at hbi
      exact hbi.symm
    omega
  -- Pick a triangle t0 = {x0, x1, x2} and map the 6 non-triangle edges leaving t0 to 6 distinct triangles != t0
  obtain ⟨v0⟩ := hne
  let t0 := triOf v0
  have ht0 : t0 ∈ T := htriOf_mem v0
  -- For every x ∈ t0, (H.neighborFinset x \ t0) has card 2
  have hnon_card : ∀ x ∈ t0, ((H.neighborFinset x) \ t0).card = 2 := by
    intro x hxt0
    have ht0_adj := (Finset.mem_filter.mp ht0).2.2
    have hsub : t0.erase x ⊆ H.neighborFinset x := by
      intro y hy
      exact (mem_neighborFinset H x y).mpr (ht0_adj x hxt0 y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm)
    have hinter : H.neighborFinset x ∩ t0 = t0.erase x := by
      ext y; simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hyN, hyt0⟩
        exact ⟨(H.ne_of_adj ((mem_neighborFinset H x y).mp hyN)).symm, hyt0⟩
      · rintro ⟨hyx, hyt0⟩
        exact ⟨hsub (Finset.mem_erase.mpr ⟨hyx, hyt0⟩), hyt0⟩
    have h_sdiff := Finset.card_sdiff_add_card_inter (H.neighborFinset x) t0
    rw [hinter, Finset.card_erase_of_mem hxt0, (Finset.mem_filter.mp ht0).2.1,
        card_neighborFinset_eq_degree, hdeg x] at h_sdiff
    omega
  let E := t0.sigma (fun x => (H.neighborFinset x) \ t0)
  have hE_card : E.card = 6 := by
    rw [Finset.card_sigma, Finset.sum_congr rfl hnon_card, Finset.sum_const,
        (Finset.mem_filter.mp ht0).2.1]
    rfl
  have h_img_sub : E.image (fun p => triOf p.2) ⊆ T.erase t0 := by
    intro s hs
    obtain ⟨⟨x, y⟩, hxyE, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_sigma, Finset.mem_sdiff] at hxyE
    refine Finset.mem_erase.mpr ⟨?_, htriOf_mem y⟩
    intro heq
    exact hxyE.2.2 (heq ▸ htriOf_in y)
  have h_img_inj : Set.InjOn (fun p : Σ _ : W, W => triOf p.2) (E : Set (Σ _ : W, W)) := by
    intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sdiff] at hp1 hp2
    have hne_t : t0 ≠ triOf p1.2 := fun e => hp1.2.2 (e ▸ htriOf_in p1.2)
    have hadj1 : H.Adj p1.1 p1.2 := (mem_neighborFinset H p1.1 p1.2).mp hp1.2.1
    have hadj2 : H.Adj p2.1 p2.2 := (mem_neighborFinset H p2.1 p2.2).mp hp2.2.1
    have hp2_in : p2.2 ∈ triOf p1.2 := by dsimp only at heq; rw [heq]; exact htriOf_in p2.2
    have hpair := unique_tri_at_most_one_edge H hdeg hc4 htri hall1 ht0 (htriOf_mem p1.2) hne_t
      hp1.1 hp2.1 (htriOf_in p1.2) hp2_in hadj1 hadj2
    cases p1; cases p2; simp only at hpair; rw [hpair.1, hpair.2]
  have h6_le : 6 ≤ (T.erase t0).card := by
    rw [← hE_card, ← Finset.card_image_of_injOn h_img_inj]
    exact Finset.card_le_card h_img_sub
  have h7_le : 7 ≤ T.card := by
    rw [Finset.card_erase_of_mem ht0] at h6_le; omega
  exact ⟨by omega, ⟨T.card, hcard_eq⟩⟩

end Helpers

def H1 : Prop := ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    21 ≤ Fintype.card W → 3 ∣ Fintype.card W →
    (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) →
    (∀ v, ∃ u, H.Adj v u ∧ ¬ ∃ w, H.Adj v w ∧ H.Adj w u) →
    (∀ a1 a2 a3 b1 b2 b3,
      H.Adj a1 a2 → H.Adj a2 a3 → H.Adj a1 a3 →
      H.Adj b1 b2 → H.Adj b2 b3 → H.Adj b1 b3 →
      a1 ≠ b1 → a1 ≠ b2 → a1 ≠ b3 →
      H.Adj a1 b1 → ¬ H.Adj a1 b2 ∧ ¬ H.Adj a2 b2) →
    (∀ n, 5 ≤ n → ∀ x : ℕ → W, (∀ k, x (k + n) = x k) → (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

def H2 : Prop := ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    15 ≤ Fintype.card W →
    (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) →
    (∃ v, ∀ u, H.Adj v u → ∃ w, H.Adj v w ∧ H.Adj w u) →
    Nat.card {v : W // ∀ u, H.Adj v u → ∃ w, H.Adj v w ∧ H.Adj w u} + 3 ≤
      Nat.card {v : W // ∃ u, H.Adj v u ∧ ¬ ∃ w, H.Adj v w ∧ H.Adj w u} →
    (∀ m, 3 ≤ m → ∀ f : ℕ → Finset W, (∀ k, f (k + m) = f k) →
      (∀ k, (f k).card = 3 ∧ ∀ x ∈ f k, ∀ y ∈ f k, x ≠ y → H.Adj x y) →
      (∀ k, f k ≠ f (k + 1) ∧ ∃ v, v ∈ f k ∧ v ∈ f (k + 1)) →
      (∀ a b, a < m → b < m → f a = f b → a = b) → False) →
    (∀ n, 5 ≤ n → ∀ x : ℕ → W, (∀ k, x (k + n) = x k) → (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3.H2
  intro W H _ _ hne hdeg hc4 htri hcyc
  classical
  have hineq := oneTri_ge_twoTri_add_three H hne hdeg hc4 htri hcyc
  have hacyc := triGraph_acyclic H hdeg hc4 htri hcyc
  by_cases h2ex : ∃ v, HasTwoTri H v
  · have hv1_ex : ∃ v, HasOneTri H v := by
      have hpos : 0 < Nat.card {v : W // HasOneTri H v} := by omega
      rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hpos
      obtain ⟨⟨v, hv⟩⟩ := hpos
      exact ⟨v, hv⟩
    obtain ⟨v1, hv1⟩ := hv1_ex
    have h15 := card_ge_15_of_oneTri H hdeg hc4 htri hv1
    exact h2 W H h15 hdeg hc4 htri h2ex hineq
      (fun m hm f hp hft hfa hfi => hacyc m hm f hp (fun k => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hft k⟩) hfa hfi)
      hcyc
  · have hall1 : ∀ v, HasOneTri H v := by
      intro v
      rcases vertex_tri_dichotomy H hdeg hc4 htri v with ⟨h2v, _⟩ | ⟨h1v, _⟩
      · exact (h2ex ⟨v, h2v⟩).elim
      · exact h1v
    obtain ⟨h21, hdvd3⟩ := unique_tri_card_ge_21_and_dvd3 H hne hdeg hc4 htri hall1
    refine h1 W H h21 hdvd3 hdeg hc4 htri hall1 ?_ hcyc
    intro a1 a2 a3 b1 b2 b3 ea12 ea23 ea13 eb12 eb23 eb13 h11 h12 h13 eab1
    have hs : ({a1, a2, a3} : Finset W) ∈ triSet H := mem_triSet_triple H ea12 ea13 ea23
    have ht : ({b1, b2, b3} : Finset W) ∈ triSet H := mem_triSet_triple H eb12 eb13 eb23
    have hne_st : ({a1, a2, a3} : Finset W) ≠ {b1, b2, b3} := by
      intro heq
      have : a1 ∈ ({b1, b2, b3} : Finset W) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact h11 h
      · exact h12 h
      · exact h13 h
    refine ⟨?_, ?_⟩
    · intro eab2
      have := unique_tri_at_most_one_edge H hdeg hc4 htri hall1 hs ht hne_st
        (by simp) (by simp) (by simp) (by simp) eab1 eab2
      exact H.ne_of_adj eb12 this.2
    · intro ea2b2
      have := unique_tri_at_most_one_edge H hdeg hc4 htri hall1 hs ht hne_st
        (by simp) (by simp) (by simp) (by simp) eab1 ea2b2
      exact H.ne_of_adj ea12 this.1

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H2_R1
