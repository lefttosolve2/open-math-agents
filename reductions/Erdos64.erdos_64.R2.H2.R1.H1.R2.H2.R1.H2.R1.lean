import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
# Elimination of `n = 21` (`L(Heawood)`), `n = 22`, and All-2-Triangle Components up to `|S| = 24` for Erdos Problem 64

We strengthen `OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1.H2` (4-regular `{C_4, C_5}`-free graphs
containing a triangle on `21 ≤ |W|` vertices) with pure structural graph theory (zero brute force):

1. **1-Triangle Vertex Expansion (`card_ge_23_of_oneTri_on_tri`)**:
   If any vertex of a triangle `{a, b, c}` has only 1 incident triangle, the 6 outer neighbors of
   `{a, b, c}` have pairwise disjoint further neighborhoods (`C_4`-free + `C_5`-free), of sizes at
   least `3, 3, 2, 2, 2, 2`, forcing `3 + 6 + 14 = 23 ≤ Fintype.card W`.
2. **All-2-Triangle Component Theorem (`cycle8_of_all_tri_twoTri_le_16`)**:
   When every vertex of every triangle lies in 2 triangles, the set `T = triSet H` of all triangles
   forms a 3-regular `{C_3, C_4, C_5}`-free intersection graph `Q` with `3 * |T| = 2 * |S|`
   (so `2 ∣ |T|` and `14 ≤ |T|`, `21 ≤ |S|`). For `|T| ≤ 16` (covering `L(Heawood)` at `|T| = 14`,
   `|S| = 21` and all 16-vertex cubic girth-6 graphs at `|T| = 16`, `|S| = 24`), edge-2-ball
   counting `|B_2^Q(t_0, t_1)| = 14` leaves `|R_Q| ≤ 2` absorbing at most `6 < 8` edges from
   `P_0 ∪ P_1`, forcing a 6-cycle in `Q` that lifts via 2 triangle detours to an explicit `C_8` in `H`.
3. **Consequences**:
   - Eliminates `|W| = 21` (explicit `C_8` in `L(Heawood)`) and `|W| = 22` (impossible).
   - Pushes the open lower bound from **`21 ≤ |W|` to `23 ≤ |W|`** (`H1`, some triangle has a
     1-triangle vertex) and **`27 ≤ |W|`** (`H2`, every triangle vertex lies in 2 triangles,
     forcing `18 ≤ |T|` and `27 ≤ |S| ≤ |W|`).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H2_R1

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

private lemma tri_unique_partner
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {v a b c : W} (hva : H.Adj v a) (hvb : H.Adj v b) (hvc : H.Adj v c)
    (hab : H.Adj a b) (hac : H.Adj a c) : b = c := by
  rcases hsq v b a c hvb hab.symm hac hvc.symm with h | h
  · exact (H.ne_of_adj hva h).elim
  · exact h

private lemma card_two_elems {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2) :
    ∃ a b : α, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  exact ⟨a, b, hab, rfl⟩

variable [Fintype W] [DecidableRel H.Adj]

private def triSet [DecidableEq W] : Finset (Finset W) :=
  Finset.univ.filter (fun s => s.card = 3 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → H.Adj x y)

private lemma mem_triSet_triple [DecidableEq W] {a b c : W}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) :
    ({a, b, c} : Finset W) ∈ triSet H := by
  have h1 : a ≠ b := H.ne_of_adj hab
  have h2 : a ≠ c := H.ne_of_adj hac
  have h3 : b ≠ c := H.ne_of_adj hbc
  rw [triSet, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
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

private lemma tri_inter_le_one [DecidableEq W]
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {s t : Finset W} (hs : s ∈ triSet H) (ht : t ∈ triSet H) (hne : s ≠ t) :
    (s ∩ t).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  by_contra huv
  rw [Finset.mem_inter] at hu hv
  obtain ⟨w1, hw1s, hw1u, hw1v, hs_eq⟩ := tri_third_vertex H hs hu.1 hv.1 huv
  obtain ⟨w2, hw2t, hw2u, hw2v, ht_eq⟩ := tri_third_vertex H ht hu.2 hv.2 huv
  have hsa := (Finset.mem_filter.mp hs).2.2
  have hta := (Finset.mem_filter.mp ht).2.2
  rcases hsq u w1 v w2 (hsa u hu.1 w1 hw1s hw1u.symm) (hsa w1 hw1s v hv.1 hw1v)
      (hta v hv.2 w2 hw2t hw2v.symm) (hta w2 hw2t u hu.2 hw2u) with h | h
  · exact huv h
  · apply hne; rw [hs_eq, ht_eq, h]

private lemma two_tri_incident_of_hasTwo [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {v : W} (hv_tri : ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b)
    (hv2 : ∀ u, H.Adj v u → ∃ w, H.Adj v w ∧ H.Adj w u) :
    ∃ t1 t2, t1 ≠ t2 ∧ t1 ∈ triSet H ∧ t2 ∈ triSet H ∧
      (triSet H).filter (fun s => v ∈ s) = {t1, t2} := by
  obtain ⟨a, b, hva, hvb, hab⟩ := hv_tri
  have hcard : (H.neighborFinset v).card = 4 := by rw [card_neighborFinset_eq_degree, hdeg v]
  have hrem2 : (((H.neighborFinset v).erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(H.ne_of_adj hab).symm, (H.mem_neighborFinset v b).mpr hvb⟩),
        Finset.card_erase_of_mem ((H.mem_neighborFinset v a).mpr hva), hcard]
  obtain ⟨c, d, hcd_ne, hrem_eq⟩ := card_two_elems hrem2
  have hc_m : c ∈ ((H.neighborFinset v).erase a).erase b := by rw [hrem_eq]; simp
  have hd_m : d ∈ ((H.neighborFinset v).erase a).erase b := by rw [hrem_eq]; simp
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc_m
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_m)
  have hdb : d ≠ b := Finset.ne_of_mem_erase hd_m
  have hda : d ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd_m)
  have hvc : H.Adj v c := (H.mem_neighborFinset v c).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_m))
  have hvd : H.Adj v d := (H.mem_neighborFinset v d).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_m))
  have hNv : H.neighborFinset v = {a, b, c, d} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxa : x = a; · exact Or.inl hxa
      by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
      have : x ∈ ((H.neighborFinset v).erase a).erase b := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
      rw [hrem_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact Or.inr (Or.inr this)
    · rintro (h | h | h | h) <;> rw [h]
      · exact (H.mem_neighborFinset v a).mpr hva
      · exact (H.mem_neighborFinset v b).mpr hvb
      · exact (H.mem_neighborFinset v c).mpr hvc
      · exact (H.mem_neighborFinset v d).mpr hvd
  have hnac : ¬ H.Adj a c := fun h => hcb (tri_unique_partner H hsq hva hvb hvc hab h).symm
  have hnad : ¬ H.Adj a d := fun h => hdb (tri_unique_partner H hsq hva hvb hvd hab h).symm
  have hnbc : ¬ H.Adj b c := fun h => hca (tri_unique_partner H hsq hvb hva hvc hab.symm h).symm
  have hnbd : ¬ H.Adj b d := fun h => hda (tri_unique_partner H hsq hvb hva hvd hab.symm h).symm
  obtain ⟨w, hvw, hwc⟩ := hv2 c hvc
  have hcd : H.Adj c d := by
    have hwm : w ∈ ({a, b, c, d} : Finset W) := hNv ▸ (H.mem_neighborFinset v w).mpr hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
    rcases hwm with rfl | rfl | rfl | rfl
    · exact (hnac hwc).elim
    · exact (hnbc hwc).elim
    · exact (H.ne_of_adj hwc rfl).elim
    · exact hwc.symm
  have ht1 : ({v, a, b} : Finset W) ∈ triSet H := mem_triSet_triple H hva hvb hab
  have ht2 : ({v, c, d} : Finset W) ∈ triSet H := mem_triSet_triple H hvc hvd hcd
  have htne : ({v, a, b} : Finset W) ≠ {v, c, d} := by
    intro heq
    have : a ∈ ({v, c, d} : Finset W) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact H.ne_of_adj hva h.symm
    · exact hca h.symm
    · exact hda h.symm
  refine ⟨{v, a, b}, {v, c, d}, htne, ht1, ht2, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hvs⟩
    have hs_adj := (Finset.mem_filter.mp hs).2.2
    have hrem_s : (s.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvs, (Finset.mem_filter.mp hs).2.1]
    obtain ⟨p, q, hpq, hspq⟩ := card_two_elems hrem_s
    have hp : p ∈ s.erase v := by rw [hspq]; simp
    have hq : q ∈ s.erase v := by rw [hspq]; simp
    have hps : p ∈ s := Finset.mem_of_mem_erase hp
    have hqs : q ∈ s := Finset.mem_of_mem_erase hq
    have hpv : p ≠ v := Finset.ne_of_mem_erase hp
    have hqv : q ≠ v := Finset.ne_of_mem_erase hq
    have hvp : H.Adj v p := hs_adj v hvs p hps hpv.symm
    have hvq : H.Adj v q := hs_adj v hvs q hqs hqv.symm
    have h_pq : H.Adj p q := hs_adj p hps q hqs hpq
    have hs_eq : s = {v, p, q} := by
      obtain ⟨w', hw's, _, _, heqw⟩ := tri_third_vertex H hs hvs hps hpv.symm
      have hqm : q ∈ ({v, p, w'} : Finset W) := heqw ▸ hqs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
      have hqw' : q = w' := (hqm.resolve_left hqv).resolve_left hpq.symm
      rw [← hqw'] at heqw; exact heqw
    have hpm : p ∈ ({a, b, c, d} : Finset W) := hNv ▸ (H.mem_neighborFinset v p).mpr hvp
    have hqm : q ∈ ({a, b, c, d} : Finset W) := hNv ▸ (H.mem_neighborFinset v q).mpr hvq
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
      · exact Or.inr hs_eq
    · rcases hqm with rfl | rfl | rfl | rfl
      · exact (hnad h_pq.symm).elim
      · exact (hnbd h_pq.symm).elim
      · exact Or.inr (by rw [hs_eq, Finset.pair_comm])
      · exact (hpq rfl).elim
  · rintro (rfl | rfl)
    · exact ⟨ht1, by simp⟩
    · exact ⟨ht2, by simp⟩

-- Result 1: Any triangle containing a 1-triangle vertex in a 4-regular {C4, C5}-free graph forces 23 <= |W|!
private lemma card_ge_23_of_oneTri_on_tri [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (h5 : ¬ cycleGraph 5 ⊑ H)
    {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (hc1 : ∃ u, H.Adj c u ∧ ¬ ∃ w, H.Adj c w ∧ H.Adj w u) :
    23 ≤ Fintype.card W := by
  have hab_ne : a ≠ b := H.ne_of_adj hab
  have hbc_ne : b ≠ c := H.ne_of_adj hbc
  have hca_ne : c ≠ a := H.ne_of_adj hca
  let T0 : Finset W := {a, b, c}
  let A := ((H.neighborFinset a).erase b).erase c
  let B := ((H.neighborFinset b).erase a).erase c
  let C := ((H.neighborFinset c).erase a).erase b
  have hT0c : T0.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]),
        Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton]
  have hAc : A.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc_ne.symm, (H.mem_neighborFinset a c).mpr hca.symm⟩),
        Finset.card_erase_of_mem ((H.mem_neighborFinset a b).mpr hab), card_neighborFinset_eq_degree, hdeg a]
  have hBc : B.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hca_ne, (H.mem_neighborFinset b c).mpr hbc⟩),
        Finset.card_erase_of_mem ((H.mem_neighborFinset b a).mpr hab.symm), card_neighborFinset_eq_degree, hdeg b]
  have hCc : C.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, (H.mem_neighborFinset c b).mpr hbc.symm⟩),
        Finset.card_erase_of_mem ((H.mem_neighborFinset c a).mpr hca), card_neighborFinset_eq_degree, hdeg c]
  have hT0A : Disjoint T0 A := Finset.disjoint_left.mpr fun x hxT hxA => by
    simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with h | h | h
    · rw [h] at hxA; exact H.ne_of_adj ((H.mem_neighborFinset a a).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxA))) rfl
    · rw [h] at hxA; exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxA) rfl
    · rw [h] at hxA; exact Finset.ne_of_mem_erase hxA rfl
  have hT0B : Disjoint T0 B := Finset.disjoint_left.mpr fun x hxT hxB => by
    simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with h | h | h
    · rw [h] at hxB; exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxB) rfl
    · rw [h] at hxB; exact H.ne_of_adj ((H.mem_neighborFinset b b).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxB))) rfl
    · rw [h] at hxB; exact Finset.ne_of_mem_erase hxB rfl
  have hT0C : Disjoint T0 C := Finset.disjoint_left.mpr fun x hxT hxC => by
    simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with h | h | h
    · rw [h] at hxC; exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxC) rfl
    · rw [h] at hxC; exact Finset.ne_of_mem_erase hxC rfl
    · rw [h] at hxC; exact H.ne_of_adj ((H.mem_neighborFinset c c).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxC))) rfl
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB => by
    have hax : H.Adj a x := (H.mem_neighborFinset a x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxA))
    have hbx : H.Adj b x := (H.mem_neighborFinset b x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxB))
    exact Finset.ne_of_mem_erase hxA (tri_unique_partner H hsq hab hca.symm hax hbc hbx).symm
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun x hxA hxC => by
    have hax : H.Adj a x := (H.mem_neighborFinset a x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxA))
    have hcx : H.Adj c x := (H.mem_neighborFinset c x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxC))
    exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxA) (tri_unique_partner H hsq hca.symm hab hax hbc.symm hcx).symm
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC => by
    have hbx : H.Adj b x := (H.mem_neighborFinset b x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxB))
    have hcx : H.Adj c x := (H.mem_neighborFinset c x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxC))
    exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxB) (tri_unique_partner H hsq hbc hab.symm hbx hca hcx).symm
  let L1 := A ∪ B ∪ C
  let B1 := T0 ∪ L1
  have hL1c : L1.card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        Finset.card_union_of_disjoint hAB, hAc, hBc, hCc]
  have hT0L1 : Disjoint T0 L1 :=
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hT0A, hT0B⟩, hT0C⟩
  have hB1c : B1.card = 9 := by rw [Finset.card_union_of_disjoint hT0L1, hT0c, hL1c]
  -- No edges between A, B, C (else C4!)
  have hno_cross : ∀ x ∈ L1, ∀ y ∈ L1,
      ((x ∈ A ∧ y ∈ B) ∨ (x ∈ A ∧ y ∈ C) ∨ (x ∈ B ∧ y ∈ C)) → ¬ H.Adj x y := by
    intro x _ y _ hcase hxy
    rcases hcase with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases hsq a x y b
        ((H.mem_neighborFinset a x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        hxy ((H.mem_neighborFinset b y).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))).symm
        hab.symm with h | h
      · exact Finset.disjoint_left.mp hT0B (by simp [T0]) (h ▸ hy)
      · exact Finset.disjoint_left.mp hT0A (by simp [T0]) (h.symm ▸ hx)
    · rcases hsq a x y c
        ((H.mem_neighborFinset a x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        hxy ((H.mem_neighborFinset c y).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))).symm
        hca with h | h
      · exact Finset.disjoint_left.mp hT0C (by simp [T0]) (h ▸ hy)
      · exact Finset.disjoint_left.mp hT0A (by simp [T0]) (h.symm ▸ hx)
    · rcases hsq b x y c
        ((H.mem_neighborFinset b x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        hxy ((H.mem_neighborFinset c y).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))).symm
        hbc.symm with h | h
      · exact Finset.disjoint_left.mp hT0C (by simp [T0]) (h ▸ hy)
      · exact Finset.disjoint_left.mp hT0B (by simp [T0]) (h.symm ▸ hx)
  -- The two vertices of C are NOT adjacent (because hc1 says c has a non-triangle edge!)
  obtain ⟨c1, c2, hc12, hC_eq⟩ := card_two_elems hCc
  have hnc12 : ¬ H.Adj c1 c2 := by
    intro ec12
    obtain ⟨u, hcu, hno⟩ := hc1
    have hum : u ∈ H.neighborFinset c := (H.mem_neighborFinset c u).mpr hcu
    by_cases hua : u = a
    · exact hno ⟨b, hbc.symm, hua ▸ hab.symm⟩
    · by_cases hub : u = b
      · exact hno ⟨a, hca, hub ▸ hab⟩
      · have huC : u ∈ C := Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, hum⟩⟩
        rw [hC_eq] at huC; simp only [Finset.mem_insert, Finset.mem_singleton] at huC
        have hc1C : c1 ∈ C := by rw [hC_eq]; simp
        have hc2C : c2 ∈ C := by rw [hC_eq]; simp
        have hcc1 : H.Adj c c1 := (H.mem_neighborFinset c c1).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc1C))
        have hcc2 : H.Adj c c2 := (H.mem_neighborFinset c c2).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc2C))
        rcases huC with rfl | rfl
        · exact hno ⟨c2, hcc2, ec12.symm⟩
        · exact hno ⟨c1, hcc1, ec12⟩
  -- For each x ∈ L1, define its outer neighborhood E x = (H.neighborFinset x) \ B1
  let E : W → Finset W := fun x => (H.neighborFinset x) \ B1
  -- For x ∈ A ∪ B, |E x| >= 2; for x ∈ C, |E x| = 3!
  have hE_card_AB : ∀ x ∈ A ∪ B, 2 ≤ (E x).card := by
    intro x hx
    have hsub : H.neighborFinset x ∩ B1 ⊆ if x ∈ A then insert a (A.erase x) else insert b (B.erase x) := by
      intro w hw
      rw [Finset.mem_inter] at hw
      have hxw : H.Adj x w := (H.mem_neighborFinset x w).mp hw.1
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rw [if_pos hxA]
        rcases Finset.mem_union.mp hw.2 with hwT | hwL
        · simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hwT
          rcases hwT with h | h | h
          · rw [h]; exact Finset.mem_insert_self a _
          · exfalso; rw [h] at hxw
            have hax : H.Adj a x := (H.mem_neighborFinset a x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxA))
            exact Finset.ne_of_mem_erase hxA (tri_unique_partner H hsq hab hca.symm hax hbc hxw.symm).symm
          · exfalso; rw [h] at hxw
            have hax : H.Adj a x := (H.mem_neighborFinset a x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxA))
            exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxA) (tri_unique_partner H hsq hca.symm hab hax hbc.symm hxw.symm).symm
        · rcases Finset.mem_union.mp hwL with hwAB | hwC
          · rcases Finset.mem_union.mp hwAB with hwA | hwB
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(H.ne_of_adj hxw).symm, hwA⟩)
            · exact (hno_cross x (Finset.mem_union_left _ hx) w hwL (Or.inl ⟨hxA, hwB⟩) hxw).elim
          · exact (hno_cross x (Finset.mem_union_left _ hx) w hwL (Or.inr (Or.inl ⟨hxA, hwC⟩)) hxw).elim
      · have hxnotA : x ∉ A := Finset.disjoint_right.mp hAB hxB
        rw [if_neg hxnotA]
        rcases Finset.mem_union.mp hw.2 with hwT | hwL
        · simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hwT
          rcases hwT with h | h | h
          · exfalso; rw [h] at hxw
            have hbx : H.Adj b x := (H.mem_neighborFinset b x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxB))
            exact Finset.ne_of_mem_erase hxB (tri_unique_partner H hsq hab.symm hbc hbx hca.symm hxw.symm).symm
          · rw [h]; exact Finset.mem_insert_self b _
          · exfalso; rw [h] at hxw
            have hbx : H.Adj b x := (H.mem_neighborFinset b x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxB))
            exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxB) (tri_unique_partner H hsq hbc hab.symm hbx hca hxw.symm).symm
        · rcases Finset.mem_union.mp hwL with hwAB | hwC
          · rcases Finset.mem_union.mp hwAB with hwA | hwB
            · exact (hno_cross w hwL x (Finset.mem_union_left _ hx) (Or.inl ⟨hwA, hxB⟩) hxw.symm).elim
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(H.ne_of_adj hxw).symm, hwB⟩)
          · exact (hno_cross x (Finset.mem_union_left _ hx) w hwL (Or.inr (Or.inr ⟨hxB, hwC⟩)) hxw).elim
    have hle2 : (H.neighborFinset x ∩ B1).card ≤ 2 := by
      refine (Finset.card_le_card hsub).trans ?_
      split_ifs with hxA
      · exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_erase_of_mem hxA, hAc])
      · have hxB : x ∈ B := (Finset.mem_union.mp hx).resolve_left hxA
        exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_erase_of_mem hxB, hBc])
    have hsdiff := Finset.card_sdiff_add_card_inter (H.neighborFinset x) B1
    rw [card_neighborFinset_eq_degree, hdeg x] at hsdiff
    change (E x).card + (H.neighborFinset x ∩ B1).card = 4 at hsdiff
    omega
  have hE_card_C : ∀ x ∈ C, 3 ≤ (E x).card := by
    intro x hxC
    have hsub : H.neighborFinset x ∩ B1 ⊆ {c} := by
      intro w hw
      rw [Finset.mem_inter] at hw
      have hxw : H.Adj x w := (H.mem_neighborFinset x w).mp hw.1
      rcases Finset.mem_union.mp hw.2 with hwT | hwL
      · simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hwT
        rcases hwT with h | h | h
        · exfalso; rw [h] at hxw
          have hcx : H.Adj c x := (H.mem_neighborFinset c x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxC))
          exact Finset.ne_of_mem_erase hxC (tri_unique_partner H hsq hca hbc.symm hcx hab hxw.symm).symm
        · exfalso; rw [h] at hxw
          have hcx : H.Adj c x := (H.mem_neighborFinset c x).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxC))
          exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxC) (tri_unique_partner H hsq hbc.symm hca hcx hab.symm hxw.symm).symm
        · rw [h]; exact Finset.mem_singleton_self c
      · exfalso
        rcases Finset.mem_union.mp hwL with hwAB | hwC
        · rcases Finset.mem_union.mp hwAB with hwA | hwB
          · exact hno_cross w hwL x (Finset.mem_union_right _ hxC) (Or.inr (Or.inl ⟨hwA, hxC⟩)) hxw.symm
          · exact hno_cross w hwL x (Finset.mem_union_right _ hxC) (Or.inr (Or.inr ⟨hwB, hxC⟩)) hxw.symm
        · rw [hC_eq] at hxC hwC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxC hwC
          rcases hxC with h1 | h1 <;> rcases hwC with h2 | h2 <;> rw [h1, h2] at hxw
          · exact H.ne_of_adj hxw rfl
          · exact hnc12 hxw
          · exact hnc12 hxw.symm
          · exact H.ne_of_adj hxw rfl
    have hle1 : (H.neighborFinset x ∩ B1).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hsdiff := Finset.card_sdiff_add_card_inter (H.neighborFinset x) B1
    rw [card_neighborFinset_eq_degree, hdeg x] at hsdiff
    change (E x).card + (H.neighborFinset x ∩ B1).card = 4 at hsdiff
    omega
  -- All 6 sets E x (x ∈ L1) are pairwise disjoint (C4-free within same block, C5-free across distinct blocks!)
  have hE_pw : (L1 : Set W).PairwiseDisjoint E := by
    intro x hx y hy hxy
    refine Finset.disjoint_left.mpr fun z hzx hzy => ?_
    have hxz : H.Adj x z := (H.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp hzx).1
    have hyz : H.Adj y z := (H.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp hzy).1
    have hzB1 : z ∉ B1 := (Finset.mem_sdiff.mp hzx).2
    have hpar : ∀ u ∈ L1, (u ∈ A ∧ H.Adj a u) ∨ (u ∈ B ∧ H.Adj b u) ∨ (u ∈ C ∧ H.Adj c u) := fun u hu => by
      rcases Finset.mem_union.mp hu with huAB | huC
      · rcases Finset.mem_union.mp huAB with huA | huB
        · exact Or.inl ⟨huA, (H.mem_neighborFinset a u).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huA))⟩
        · exact Or.inr (Or.inl ⟨huB, (H.mem_neighborFinset b u).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huB))⟩)
      · exact Or.inr (Or.inr ⟨huC, (H.mem_neighborFinset c u).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huC))⟩)
    have hsame : ∀ t ∈ T0, H.Adj t x → H.Adj t y → False := fun t ht htx hty => by
      rcases hsq t x z y htx hxz hyz.symm hty.symm with h | h
      · exact hzB1 (Finset.mem_union_left _ (h ▸ ht))
      · exact hxy h
    have hdiff : ∀ t1 t2, t1 ∈ T0 → t2 ∈ T0 → t1 ≠ t2 → H.Adj t1 t2 →
        H.Adj t1 x → H.Adj t2 y → x ≠ t2 → y ≠ t1 → False :=
      fun t1 t2 ht1 ht2 ht12 e12 e1x e2y hx2 hy1 => by
        have hx1 : x ≠ t1 := (H.ne_of_adj e1x).symm
        have hy2 : y ≠ t2 := (H.ne_of_adj e2y).symm
        have hz1 : z ≠ t1 := fun e => hzB1 (Finset.mem_union_left _ (e ▸ ht1))
        have hz2 : z ≠ t2 := fun e => hzB1 (Finset.mem_union_left _ (e ▸ ht2))
        have hzx_ne : z ≠ x := (H.ne_of_adj hxz).symm
        have hzy_ne : z ≠ y := (H.ne_of_adj hyz).symm
        exact h5 (OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1.copy_five H t1 x z y t2
          e1x hxz hyz.symm e2y.symm e12.symm
          hx1.symm hz1.symm hy1.symm ht12
          hzx_ne.symm hxy hx2 hzy_ne hz2 hy2)
    rcases hpar x hx with ⟨hxA, eax⟩ | ⟨hxB, ebx⟩ | ⟨hxC, ecx⟩ <;>
    rcases hpar y hy with ⟨hyA, eay⟩ | ⟨hyB, eby⟩ | ⟨hyC, ecy⟩
    · exact hsame a (by simp [T0]) eax eay
    · exact hdiff a b (by simp [T0]) (by simp [T0]) hab_ne hab eax eby
        (fun e => Finset.disjoint_left.mp hT0A (by simp [T0]) (e ▸ hxA))
        (fun e => Finset.disjoint_left.mp hT0B (by simp [T0]) (e ▸ hyB))
    · exact hdiff a c (by simp [T0]) (by simp [T0]) hca_ne.symm hca.symm eax ecy
        (fun e => Finset.disjoint_left.mp hT0A (by simp [T0]) (e ▸ hxA))
        (fun e => Finset.disjoint_left.mp hT0C (by simp [T0]) (e ▸ hyC))
    · exact hdiff b a (by simp [T0]) (by simp [T0]) hab_ne.symm hab.symm ebx eay
        (fun e => Finset.disjoint_left.mp hT0B (by simp [T0]) (e ▸ hxB))
        (fun e => Finset.disjoint_left.mp hT0A (by simp [T0]) (e ▸ hyA))
    · exact hsame b (by simp [T0]) ebx eby
    · exact hdiff b c (by simp [T0]) (by simp [T0]) hbc_ne hbc ebx ecy
        (fun e => Finset.disjoint_left.mp hT0B (by simp [T0]) (e ▸ hxB))
        (fun e => Finset.disjoint_left.mp hT0C (by simp [T0]) (e ▸ hyC))
    · exact hdiff c a (by simp [T0]) (by simp [T0]) hca_ne hca ecx eay
        (fun e => Finset.disjoint_left.mp hT0C (by simp [T0]) (e ▸ hxC))
        (fun e => Finset.disjoint_left.mp hT0A (by simp [T0]) (e ▸ hyA))
    · exact hdiff c b (by simp [T0]) (by simp [T0]) hbc_ne.symm hbc.symm ecx eby
        (fun e => Finset.disjoint_left.mp hT0C (by simp [T0]) (e ▸ hxC))
        (fun e => Finset.disjoint_left.mp hT0B (by simp [T0]) (e ▸ hyB))
    · exact hsame c (by simp [T0]) ecx ecy
  have hB1_L2 : Disjoint B1 (L1.biUnion E) := by
    rw [Finset.disjoint_biUnion_right]
    intro x _
    exact Finset.disjoint_left.mpr fun z hzB hzE => (Finset.mem_sdiff.mp hzE).2 hzB
  have hsum_L2 : 14 ≤ (L1.biUnion E).card := by
    rw [Finset.card_biUnion hE_pw, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)]
    have h1 : 8 ≤ ∑ x ∈ A ∪ B, (E x).card := by
      calc 8 = ∑ _x ∈ A ∪ B, 2 := by rw [Finset.sum_const, Finset.card_union_of_disjoint hAB, hAc, hBc]; rfl
        _ ≤ ∑ x ∈ A ∪ B, (E x).card := Finset.sum_le_sum hE_card_AB
    have h2 : 6 ≤ ∑ x ∈ C, (E x).card := by
      calc 6 = ∑ _x ∈ C, 3 := by rw [Finset.sum_const, hCc]; rfl
        _ ≤ ∑ x ∈ C, (E x).card := Finset.sum_le_sum hE_card_C
    omega
  have htot := Finset.card_le_univ (B1 ∪ L1.biUnion E)
  rw [Finset.card_union_of_disjoint hB1_L2, hB1c] at htot
  omega

-- Result 2: When every vertex of every triangle is a 2-triangle vertex, either 27 <= |W| or cycleGraph 8 ⊑ H!
private lemma all_tri_twoTri_ge_27_or_C8 [DecidableEq W]
    (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)
    (h5 : ¬ cycleGraph 5 ⊑ H)
    (hall2 : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj c a → ∀ u, H.Adj a u → ∃ w, H.Adj a w ∧ H.Adj w u) :
    27 ≤ Fintype.card W ∨ cycleGraph 8 ⊑ H := by
  let T := triSet H
  let S := Finset.univ.filter (fun v : W => ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b)
  have hS_two : ∀ v ∈ S, ∃ t1 t2, t1 ≠ t2 ∧ t1 ∈ T ∧ t2 ∈ T ∧ T.filter (fun s => v ∈ s) = {t1, t2} := by
    intro v hv
    have hv_tri : ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b := (Finset.mem_filter.mp hv).2
    obtain ⟨a, b, hva, hvb, hab⟩ := hv_tri
    exact two_tri_incident_of_hasTwo H hdeg hsq ⟨a, b, hva, hvb, hab⟩ (hall2 v a b hva hab hvb.symm)
  have hT_sub_S : ∀ t ∈ T, ∀ v ∈ t, v ∈ S := by
    intro t ht v hvt
    have ht_adj := (Finset.mem_filter.mp ht).2.2
    have hrem : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, (Finset.mem_filter.mp ht).2.1]
    obtain ⟨a, b, hab, heq⟩ := card_two_elems hrem
    have ha : a ∈ t.erase v := by rw [heq]; simp
    have hb : b ∈ t.erase v := by rw [heq]; simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, a, b,
      ht_adj v hvt a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha).symm,
      ht_adj v hvt b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm,
      ht_adj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab⟩
  -- Double count: 3 * T.card = 2 * S.card
  have hdc : 3 * T.card = 2 * S.card := by
    have h1 : ∑ t ∈ T, t.card = 3 * T.card := by
      rw [Finset.sum_congr rfl (fun t ht => (Finset.mem_filter.mp ht).2.1),
          Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ t ∈ T, t.card = ∑ v ∈ S, (T.filter (fun t => v ∈ t)).card := by
      trans ∑ t ∈ T, ∑ v ∈ S, if v ∈ t then 1 else 0
      · refine Finset.sum_congr rfl (fun t ht => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext v; simp only [Finset.mem_filter]
        exact ⟨fun hv => ⟨hT_sub_S t ht v hv, hv⟩, fun h => h.2⟩
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.card_filter]
    have h3 : ∑ v ∈ S, (T.filter (fun t => v ∈ t)).card = 2 * S.card := by
      have hpt : ∀ v ∈ S, (T.filter (fun t => v ∈ t)).card = 2 := by
        intro v hv
        obtain ⟨t1, t2, hne, _, _, hfilt⟩ := hS_two v hv
        rw [hfilt, Finset.card_pair hne]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- If 17 <= T.card, then since 3 * T.card = 2 * S.card, T.card is even -> 18 <= T.card -> 27 <= S.card <= |W|!
  by_cases hT17 : 17 ≤ T.card
  · left
    have hS_le : S.card ≤ Fintype.card W := Finset.card_le_univ S
    omega
  · right
    have hT_le16 : T.card ≤ 16 := by omega
    have hT_ne : T.Nonempty := by
      obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
      exact ⟨{a, b, c}, mem_triSet_triple H hab hca.symm hbc⟩
    -- Q-graph on T: s ~ t iff s ≠ t ∧ (s ∩ t).Nonempty
    let QAdj : Finset W → Finset W → Prop := fun s t => s ≠ t ∧ (s ∩ t).Nonempty
    have hQ_symm : ∀ s t, QAdj s t → QAdj t s := by
      rintro s t ⟨hne, v, hv⟩; exact ⟨hne.symm, v, by rwa [Finset.inter_comm]⟩
    have hno3 : ∀ v s1 s2 s3, s1 ∈ T → s2 ∈ T → s3 ∈ T →
        v ∈ s1 → v ∈ s2 → v ∈ s3 → s1 = s2 ∨ s1 = s3 ∨ s2 = s3 := by
      intro v s1 s2 s3 h1 h2 h3 hv1 hv2 hv3
      obtain ⟨r1, r2, _, _, _, hfilt⟩ := hS_two v (hT_sub_S s1 h1 v hv1)
      have m1 : s1 ∈ ({r1, r2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨h1, hv1⟩
      have m2 : s2 ∈ ({r1, r2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨h2, hv2⟩
      have m3 : s3 ∈ ({r1, r2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨h3, hv3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3
      rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> rcases m3 with rfl | rfl <;> tauto
    -- Q is 3-regular on T
    have hQ_deg : ∀ t ∈ T, (T.filter (QAdj t)).card = 3 := by
      intro t ht
      have hbij : (T.filter (QAdj t)).card = t.card := by
        refine Finset.card_bij (fun s hs => Classical.choose (Finset.mem_filter.mp hs).2.2) ?_ ?_ ?_
        · intro s hs
          exact (Finset.mem_inter.mp (Classical.choose_spec (Finset.mem_filter.mp hs).2.2)).1
        · intro s1 hs1 s2 hs2 heq
          have h1 := Finset.mem_filter.mp hs1
          have h2 := Finset.mem_filter.mp hs2
          have hv1 := Finset.mem_inter.mp (Classical.choose_spec h1.2.2)
          have hv2 := Finset.mem_inter.mp (Classical.choose_spec h2.2.2)
          rcases hno3 _ t s1 s2 ht h1.1 h2.1 hv1.1 hv1.2 (heq ▸ hv2.2) with h | h | h
          · exact (h1.2.1 h).elim
          · exact (h2.2.1 h).elim
          · exact h
        · intro v hvt
          obtain ⟨r1, r2, hne_r, hr1, hr2, hfilt⟩ := hS_two v (hT_sub_S t ht v hvt)
          have mt : t ∈ ({r1, r2} : Finset (Finset W)) := by rw [← hfilt, Finset.mem_filter]; exact ⟨ht, hvt⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at mt
          have hr1v : v ∈ r1 := (Finset.mem_filter.mp (by rw [hfilt]; simp : r1 ∈ T.filter (fun s => v ∈ s))).2
          have hr2v : v ∈ r2 := (Finset.mem_filter.mp (by rw [hfilt]; simp : r2 ∈ T.filter (fun s => v ∈ s))).2
          rcases mt with ht1 | ht2
          · have hr2_mem : r2 ∈ T.filter (QAdj t) :=
              Finset.mem_filter.mpr ⟨hr2, by rw [ht1]; exact hne_r, ⟨v, Finset.mem_inter.mpr ⟨hvt, hr2v⟩⟩⟩
            refine ⟨r2, hr2_mem, ?_⟩
            exact Finset.card_le_one.mp (tri_inter_le_one H hsq ht hr2 (Finset.mem_filter.mp hr2_mem).2.1)
              _ (Classical.choose_spec (Finset.mem_filter.mp hr2_mem).2.2) v (Finset.mem_inter.mpr ⟨hvt, hr2v⟩)
          · have hr1_mem : r1 ∈ T.filter (QAdj t) :=
              Finset.mem_filter.mpr ⟨hr1, by rw [ht2]; exact hne_r.symm, ⟨v, Finset.mem_inter.mpr ⟨hvt, hr1v⟩⟩⟩
            refine ⟨r1, hr1_mem, ?_⟩
            exact Finset.card_le_one.mp (tri_inter_le_one H hsq ht hr1 (Finset.mem_filter.mp hr1_mem).2.1)
              _ (Classical.choose_spec (Finset.mem_filter.mp hr1_mem).2.2) v (Finset.mem_inter.mpr ⟨hvt, hr1v⟩)
      rw [hbij, (Finset.mem_filter.mp ht).2.1]
    -- Q has no C3, no C4, and no C5!
    have hQ_no3 : ∀ s1 s2 s3, s1 ∈ T → s2 ∈ T → s3 ∈ T →
        QAdj s1 s2 → QAdj s2 s3 → QAdj s3 s1 → False := by
      intro s1 s2 s3 h1 h2 h3 e12 e23 e31
      obtain ⟨v1, hv1⟩ := e12.2; obtain ⟨v2, hv2⟩ := e23.2; obtain ⟨v3, hv3⟩ := e31.2
      rw [Finset.mem_inter] at hv1 hv2 hv3
      have hv12 : v1 ≠ v2 := fun e => by
        rcases hno3 v1 s1 s2 s3 h1 h2 h3 hv1.1 hv1.2 (e ▸ hv2.2) with h | h | h
        · exact e12.1 h
        · exact e31.1 h.symm
        · exact e23.1 h
      have hv23 : v2 ≠ v3 := fun e => by
        rcases hno3 v2 s1 s2 s3 h1 h2 h3 (e ▸ hv3.2) hv2.1 hv2.2 with h | h | h
        · exact e12.1 h
        · exact e31.1 h.symm
        · exact e23.1 h
      have hv31 : v3 ≠ v1 := fun e => by
        rcases hno3 v3 s1 s2 s3 h1 h2 h3 hv3.2 (e ▸ hv1.2) hv3.1 with h | h | h
        · exact e12.1 h
        · exact e31.1 h.symm
        · exact e23.1 h
      obtain ⟨w, hws2, hw1, hw2, _⟩ := tri_third_vertex H h2 hv1.2 hv2.1 hv12
      have a1 := (Finset.mem_filter.mp h1).2.2
      have a2 := (Finset.mem_filter.mp h2).2.2
      have a3 := (Finset.mem_filter.mp h3).2.2
      rcases hsq v1 w v2 v3 (a2 v1 hv1.2 w hws2 hw1.symm) (a2 w hws2 v2 hv2.1 hw2)
          (a3 v2 hv2.2 v3 hv3.1 hv23) (a1 v3 hv3.2 v1 hv1.1 hv31) with h | h
      · exact hv12 h
      · rcases hno3 v3 s1 s2 s3 h1 h2 h3 hv3.2 (h ▸ hws2) hv3.1 with e | e | e
        · exact e12.1 e
        · exact e31.1 e.symm
        · exact e23.1 e
    have hQ_no4 : ∀ s1 s2 s3 s4, s1 ∈ T → s2 ∈ T → s3 ∈ T → s4 ∈ T →
        QAdj s1 s2 → QAdj s2 s3 → QAdj s3 s4 → QAdj s4 s1 → s1 = s3 ∨ s2 = s4 := by
      intro s1 s2 s3 s4 h1 h2 h3 h4 e12 e23 e34 e41
      by_contra h
      push Not at h
      obtain ⟨h13, h24⟩ := h
      obtain ⟨v1, hv1⟩ := e12.2; obtain ⟨v2, hv2⟩ := e23.2
      obtain ⟨v3, hv3⟩ := e34.2; obtain ⟨v4, hv4⟩ := e41.2
      rw [Finset.mem_inter] at hv1 hv2 hv3 hv4
      have hne12 : v1 ≠ v2 := fun e => by
        rcases hno3 v1 s1 s2 s3 h1 h2 h3 hv1.1 hv1.2 (e ▸ hv2.2) with h | h | h
        · exact e12.1 h
        · exact h13 h
        · exact e23.1 h
      have hne23 : v2 ≠ v3 := fun e => by
        rcases hno3 v2 s2 s3 s4 h2 h3 h4 hv2.1 hv2.2 (e ▸ hv3.2) with h | h | h
        · exact e23.1 h
        · exact h24 h
        · exact e34.1 h
      have hne34 : v3 ≠ v4 := fun e => by
        rcases hno3 v3 s3 s4 s1 h3 h4 h1 hv3.1 hv3.2 (e ▸ hv4.2) with h | h | h
        · exact e34.1 h
        · exact h13.symm h
        · exact e41.1 h
      have hne41 : v4 ≠ v1 := fun e => by
        rcases hno3 v4 s4 s1 s2 h4 h1 h2 hv4.1 hv4.2 (e ▸ hv1.2) with h | h | h
        · exact e41.1 h
        · exact h24.symm h
        · exact e12.1 h
      have hne13 : v1 ≠ v3 := fun e => by
        rcases hno3 v1 s1 s2 s3 h1 h2 h3 hv1.1 hv1.2 (e ▸ hv3.1) with h | h | h
        · exact e12.1 h
        · exact h13 h
        · exact e23.1 h
      have hne24 : v2 ≠ v4 := fun e => by
        rcases hno3 v2 s2 s3 s4 h2 h3 h4 hv2.1 hv2.2 (e ▸ hv4.1) with h | h | h
        · exact e23.1 h
        · exact h24 h
        · exact e34.1 h
      rcases hsq v1 v2 v3 v4
        ((Finset.mem_filter.mp h2).2.2 v1 hv1.2 v2 hv2.1 hne12)
        ((Finset.mem_filter.mp h3).2.2 v2 hv2.2 v3 hv3.1 hne23)
        ((Finset.mem_filter.mp h4).2.2 v3 hv3.2 v4 hv4.1 hne34)
        ((Finset.mem_filter.mp h1).2.2 v4 hv4.2 v1 hv1.1 hne41) with h | h
      · exact hne13 h
      · exact hne24 h
    have hQ_no5 : ∀ s1 s2 s3 s4 s5, s1 ∈ T → s2 ∈ T → s3 ∈ T → s4 ∈ T → s5 ∈ T →
        s1 ≠ s3 → s1 ≠ s4 → s2 ≠ s4 → s2 ≠ s5 → s3 ≠ s5 →
        QAdj s1 s2 → QAdj s2 s3 → QAdj s3 s4 → QAdj s4 s5 → QAdj s5 s1 → False := by
      intro s1 s2 s3 s4 s5 h1 h2 h3 h4 h5T h13 h14 h24 h25 h35 e12 e23 e34 e45 e51
      obtain ⟨v1, hv1⟩ := e12.2; obtain ⟨v2, hv2⟩ := e23.2; obtain ⟨v3, hv3⟩ := e34.2
      obtain ⟨v4, hv4⟩ := e45.2; obtain ⟨v5, hv5⟩ := e51.2
      rw [Finset.mem_inter] at hv1 hv2 hv3 hv4 hv5
      have hd : ∀ {v a b c}, a ∈ T → b ∈ T → c ∈ T → a ≠ b → a ≠ c → b ≠ c →
          v ∈ a → v ∈ b → v ∈ c → False := fun {v a b c} ha hb hc hab hac hbc h1' h2' h3' => by
        rcases hno3 v a b c ha hb hc h1' h2' h3' with e | e | e
        · exact hab e
        · exact hac e
        · exact hbc e
      have h12 : v1 ≠ v2 := fun e => hd h1 h2 h3 e12.1 h13 e23.1 hv1.1 hv1.2 (e ▸ hv2.2)
      have h23 : v2 ≠ v3 := fun e => hd h2 h3 h4 e23.1 h24 e34.1 hv2.1 hv2.2 (e ▸ hv3.2)
      have h34 : v3 ≠ v4 := fun e => hd h3 h4 h5T e34.1 h35 e45.1 hv3.1 hv3.2 (e ▸ hv4.2)
      have h45 : v4 ≠ v5 := fun e => hd h4 h5T h1 e45.1 h14.symm e51.1 hv4.1 hv4.2 (e ▸ hv5.2)
      have h51 : v5 ≠ v1 := fun e => hd h5T h1 h2 e51.1 h25.symm e12.1 hv5.1 hv5.2 (e ▸ hv1.2)
      have hv13 : v1 ≠ v3 := fun e => hd h1 h2 h3 e12.1 h13 e23.1 hv1.1 hv1.2 (e ▸ hv3.1)
      have hv14 : v1 ≠ v4 := fun e => hd h1 h2 h4 e12.1 h14 h24 hv1.1 hv1.2 (e ▸ hv4.1)
      have hv24 : v2 ≠ v4 := fun e => hd h2 h3 h4 e23.1 h24 e34.1 hv2.1 hv2.2 (e ▸ hv4.1)
      have hv25 : v2 ≠ v5 := fun e => hd h2 h3 h5T e23.1 h25 h35 hv2.1 hv2.2 (e ▸ hv5.1)
      have hv35 : v3 ≠ v5 := fun e => hd h3 h4 h5T e34.1 h35 e45.1 hv3.1 hv3.2 (e ▸ hv5.1)
      exact h5 (OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1.copy_five H v1 v2 v3 v4 v5
        ((Finset.mem_filter.mp h2).2.2 v1 hv1.2 v2 hv2.1 h12)
        ((Finset.mem_filter.mp h3).2.2 v2 hv2.2 v3 hv3.1 h23)
        ((Finset.mem_filter.mp h4).2.2 v3 hv3.2 v4 hv4.1 h34)
        ((Finset.mem_filter.mp h5T).2.2 v4 hv4.2 v5 hv5.1 h45)
        ((Finset.mem_filter.mp h1).2.2 v5 hv5.2 v1 hv1.1 h51)
        h12 hv13 hv14 h51.symm h23 hv24 hv25 h34 hv35 h45)
    -- Helper: any 6-cycle in Q lifts by 2 triangle detours (at s0 and s5) to an explicit C8 in H!
    have hlift_C6 : ∀ s0 s1 s2 s3 s4 s5,
        s0 ∈ T → s1 ∈ T → s2 ∈ T → s3 ∈ T → s4 ∈ T → s5 ∈ T →
        s0 ≠ s1 → s0 ≠ s2 → s0 ≠ s3 → s0 ≠ s4 → s0 ≠ s5 →
        s1 ≠ s2 → s1 ≠ s3 → s1 ≠ s4 → s1 ≠ s5 →
        s2 ≠ s3 → s2 ≠ s4 → s2 ≠ s5 →
        s3 ≠ s4 → s3 ≠ s5 → s4 ≠ s5 →
        QAdj s0 s1 → QAdj s1 s2 → QAdj s2 s3 → QAdj s3 s4 → QAdj s4 s5 → QAdj s5 s0 →
        cycleGraph 8 ⊑ H := by
      intro s0 s1 s2 s3 s4 s5 h0 h1 h2 h3 h4 h5T
        n01 n02 n03 n04 n05 n12 n13 n14 n15 n23 n24 n25 n34 n35 n45
        e01 e12 e23 e34 e45 e50
      obtain ⟨v0, hv0⟩ := e01.2; obtain ⟨v1, hv1⟩ := e12.2; obtain ⟨v2, hv2⟩ := e23.2
      obtain ⟨v3, hv3⟩ := e34.2; obtain ⟨v4, hv4⟩ := e45.2; obtain ⟨v5, hv5⟩ := e50.2
      rw [Finset.mem_inter] at hv0 hv1 hv2 hv3 hv4 hv5
      have hd : ∀ {v a b c}, a ∈ T → b ∈ T → c ∈ T → a ≠ b → a ≠ c → b ≠ c →
          v ∈ a → v ∈ b → v ∈ c → False := fun {v a b c} ha hb hc hab hac hbc h1' h2' h3' => by
        rcases hno3 v a b c ha hb hc h1' h2' h3' with e | e | e
        · exact hab e
        · exact hac e
        · exact hbc e
      have hv01 : v0 ≠ v1 := fun e => hd h0 h1 h2 n01 n02 n12 hv0.1 hv0.2 (e ▸ hv1.2)
      have hv02 : v0 ≠ v2 := fun e => hd h0 h1 h2 n01 n02 n12 hv0.1 hv0.2 (e ▸ hv2.1)
      have hv03 : v0 ≠ v3 := fun e => hd h0 h1 h3 n01 n03 n13 hv0.1 hv0.2 (e ▸ hv3.1)
      have hv04 : v0 ≠ v4 := fun e => hd h0 h1 h4 n01 n04 n14 hv0.1 hv0.2 (e ▸ hv4.1)
      have hv05 : v0 ≠ v5 := fun e => hd h0 h1 h5T n01 n05 n15 hv0.1 hv0.2 (e ▸ hv5.1)
      have hv12 : v1 ≠ v2 := fun e => hd h1 h2 h3 n12 n13 n23 hv1.1 hv1.2 (e ▸ hv2.2)
      have hv13 : v1 ≠ v3 := fun e => hd h1 h2 h3 n12 n13 n23 hv1.1 hv1.2 (e ▸ hv3.1)
      have hv14 : v1 ≠ v4 := fun e => hd h1 h2 h4 n12 n14 n24 hv1.1 hv1.2 (e ▸ hv4.1)
      have hv15 : v1 ≠ v5 := fun e => hd h1 h2 h5T n12 n15 n25 hv1.1 hv1.2 (e ▸ hv5.1)
      have hv23 : v2 ≠ v3 := fun e => hd h2 h3 h4 n23 n24 n34 hv2.1 hv2.2 (e ▸ hv3.2)
      have hv24 : v2 ≠ v4 := fun e => hd h2 h3 h4 n23 n24 n34 hv2.1 hv2.2 (e ▸ hv4.1)
      have hv25 : v2 ≠ v5 := fun e => hd h2 h3 h5T n23 n25 n35 hv2.1 hv2.2 (e ▸ hv5.1)
      have hv34 : v3 ≠ v4 := fun e => hd h3 h4 h5T n34 n35 n45 hv3.1 hv3.2 (e ▸ hv4.2)
      have hv35 : v3 ≠ v5 := fun e => hd h3 h4 h5T n34 n35 n45 hv3.1 hv3.2 (e ▸ hv5.1)
      have hv45 : v4 ≠ v5 := fun e => hd h4 h5T h0 n45 n04.symm n05.symm hv4.1 hv4.2 (e ▸ hv5.2)
      obtain ⟨w0, hw0_s0, hw0_v5, hw0_v0, _⟩ := tri_third_vertex H h0 hv5.2 hv0.1 hv05.symm
      obtain ⟨w5, hw5_s5, hw5_v4, hw5_v5, _⟩ := tri_third_vertex H h5T hv4.2 hv5.1 hv45
      have hw0_v1 : w0 ≠ v1 := fun e => hd h0 h1 h2 n01 n02 n12 (e ▸ hw0_s0) hv1.1 hv1.2
      have hw0_v2 : w0 ≠ v2 := fun e => hd h0 h2 h3 n02 n03 n23 (e ▸ hw0_s0) hv2.1 hv2.2
      have hw0_v3 : w0 ≠ v3 := fun e => hd h0 h3 h4 n03 n04 n34 (e ▸ hw0_s0) hv3.1 hv3.2
      have hw0_v4 : w0 ≠ v4 := fun e => hd h0 h4 h5T n04 n05 n45 (e ▸ hw0_s0) hv4.1 hv4.2
      have hw5_v0 : w5 ≠ v0 := fun e => hd h5T h0 h1 n05.symm n15.symm n01 (e ▸ hw5_s5) hv0.1 hv0.2
      have hw5_v1 : w5 ≠ v1 := fun e => hd h5T h1 h2 n15.symm n25.symm n12 (e ▸ hw5_s5) hv1.1 hv1.2
      have hw5_v2 : w5 ≠ v2 := fun e => hd h5T h2 h3 n25.symm n35.symm n23 (e ▸ hw5_s5) hv2.1 hv2.2
      have hw5_v3 : w5 ≠ v3 := fun e => hd h5T h3 h4 n35.symm n45.symm n34 (e ▸ hw5_s5) hv3.1 hv3.2
      have hw50 : w5 ≠ w0 := fun e => hw0_v5 (Finset.card_le_one.mp (tri_inter_le_one H hsq h0 h5T n05)
        w0 (Finset.mem_inter.mpr ⟨hw0_s0, e ▸ hw5_s5⟩) v5 (Finset.mem_inter.mpr ⟨hv5.2, hv5.1⟩))
      -- 8-cycle: v0 - v1 - v2 - v3 - v4 - w5 - v5 - w0 - v0
      exact cycle8_of_eight H v0 v1 v2 v3 v4 w5 v5 w0
        hv01 hv02 hv03 hv04 hw5_v0.symm hv05 hw0_v0.symm
        hv12 hv13 hv14 hw5_v1.symm hv15 hw0_v1.symm
        hv23 hv24 hw5_v2.symm hv25 hw0_v2.symm
        hv34 hw5_v3.symm hv35 hw0_v3.symm
        hw5_v4.symm hv45 hw0_v4.symm
        hw5_v5 hw50 hw0_v5.symm
        ((Finset.mem_filter.mp h1).2.2 v0 hv0.2 v1 hv1.1 hv01)
        ((Finset.mem_filter.mp h2).2.2 v1 hv1.2 v2 hv2.1 hv12)
        ((Finset.mem_filter.mp h3).2.2 v2 hv2.2 v3 hv3.1 hv23)
        ((Finset.mem_filter.mp h4).2.2 v3 hv3.2 v4 hv4.1 hv34)
        ((Finset.mem_filter.mp h5T).2.2 v4 hv4.2 w5 hw5_s5 hw5_v4.symm)
        ((Finset.mem_filter.mp h5T).2.2 w5 hw5_s5 v5 hv5.1 hw5_v5)
        ((Finset.mem_filter.mp h0).2.2 v5 hv5.2 w0 hw0_s0 hw0_v5.symm)
        ((Finset.mem_filter.mp h0).2.2 w0 hw0_s0 v0 hv0.1 hw0_v0)
    -- Build the 14-vertex edge-2-ball B2Q(t0, t1) in Q!
    obtain ⟨t0, ht0⟩ := hT_ne
    have hN0_pos : 0 < (T.filter (QAdj t0)).card := by rw [hQ_deg t0 ht0]; omega
    obtain ⟨t1, ht1_m⟩ := Finset.card_pos.mp hN0_pos
    rw [Finset.mem_filter] at ht1_m
    have ht1 : t1 ∈ T := ht1_m.1
    have et01 : QAdj t0 t1 := ht1_m.2
    have hP_c : ((T.filter (QAdj t0)).erase t1).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ht1, et01⟩), hQ_deg t0 ht0]
    have hQ_c : ((T.filter (QAdj t1)).erase t0).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ht0, hQ_symm t0 t1 et01⟩), hQ_deg t1 ht1]
    obtain ⟨p0, p1, hp01, hP_eq⟩ := card_two_elems hP_c
    obtain ⟨q0, q1, hq01, hQ_eq⟩ := card_two_elems hQ_c
    have hp0_m : p0 ∈ (T.filter (QAdj t0)).erase t1 := by rw [hP_eq]; simp
    have hp1_m : p1 ∈ (T.filter (QAdj t0)).erase t1 := by rw [hP_eq]; simp
    have hq0_m : q0 ∈ (T.filter (QAdj t1)).erase t0 := by rw [hQ_eq]; simp
    have hq1_m : q1 ∈ (T.filter (QAdj t1)).erase t0 := by rw [hQ_eq]; simp
    have hp0T : p0 ∈ T := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp0_m)).1
    have hp1T : p1 ∈ T := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp1_m)).1
    have hq0T : q0 ∈ T := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq0_m)).1
    have hq1T : q1 ∈ T := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq1_m)).1
    have ep0 : QAdj t0 p0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp0_m)).2
    have ep1 : QAdj t0 p1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp1_m)).2
    have eq0 : QAdj t1 q0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq0_m)).2
    have eq1 : QAdj t1 q1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq1_m)).2
    let P0 := (T.filter (QAdj p0)).erase t0
    let P1 := (T.filter (QAdj p1)).erase t0
    let Q0 := (T.filter (QAdj q0)).erase t1
    let Q1 := (T.filter (QAdj q1)).erase t1
    have hP0c : P0.card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ht0, hQ_symm _ _ ep0⟩), hQ_deg p0 hp0T]
    have hP1c : P1.card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ht0, hQ_symm _ _ ep1⟩), hQ_deg p1 hp1T]
    have hQ0c : Q0.card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ht1, hQ_symm _ _ eq0⟩), hQ_deg q0 hq0T]
    have hQ1c : Q1.card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ht1, hQ_symm _ _ eq1⟩), hQ_deg q1 hq1T]
    -- All 6 core triangles t0, t1, p0, p1, q0, q1 are pairwise distinct
    have ht0_p0 : t0 ≠ p0 := ep0.1
    have ht0_p1 : t0 ≠ p1 := ep1.1
    have ht0_q0 : t0 ≠ q0 := (Finset.ne_of_mem_erase hq0_m).symm
    have ht0_q1 : t0 ≠ q1 := (Finset.ne_of_mem_erase hq1_m).symm
    have ht1_p0 : t1 ≠ p0 := (Finset.ne_of_mem_erase hp0_m).symm
    have ht1_p1 : t1 ≠ p1 := (Finset.ne_of_mem_erase hp1_m).symm
    have ht1_q0 : t1 ≠ q0 := eq0.1
    have ht1_q1 : t1 ≠ q1 := eq1.1
    have hp0_q0 : p0 ≠ q0 := fun e => hQ_no3 t0 p0 t1 ht0 hp0T ht1 ep0 (e ▸ hQ_symm _ _ eq0) (hQ_symm _ _ et01)
    have hp0_q1 : p0 ≠ q1 := fun e => hQ_no3 t0 p0 t1 ht0 hp0T ht1 ep0 (e ▸ hQ_symm _ _ eq1) (hQ_symm _ _ et01)
    have hp1_q0 : p1 ≠ q0 := fun e => hQ_no3 t0 p1 t1 ht0 hp1T ht1 ep1 (e ▸ hQ_symm _ _ eq0) (hQ_symm _ _ et01)
    have hp1_q1 : p1 ≠ q1 := fun e => hQ_no3 t0 p1 t1 ht0 hp1T ht1 ep1 (e ▸ hQ_symm _ _ eq1) (hQ_symm _ _ et01)
    let CoreQ : Finset (Finset W) := {t0, t1, p0, p1, q0, q1}
    have hCoreQc : CoreQ.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [et01.1, ht0_p0, ht0_p1, ht0_q0, ht0_q1]),
          Finset.card_insert_of_notMem (by simp [ht1_p0, ht1_p1, ht1_q0, ht1_q1]),
          Finset.card_insert_of_notMem (by simp [hp01, hp0_q0, hp0_q1]),
          Finset.card_insert_of_notMem (by simp [hp1_q0, hp1_q1]),
          Finset.card_pair hq01]
    -- Disjointness of CoreQ, P0, P1, Q0, Q1
    have hdisj_CP : ∀ p, p ∈ ({p0, p1} : Finset (Finset W)) → Disjoint CoreQ ((T.filter (QAdj p)).erase t0) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      have hpT : p ∈ T := by rcases hp with rfl | rfl <;> assumption
      have ep : QAdj t0 p := by rcases hp with rfl | rfl <;> assumption
      refine Finset.disjoint_left.mpr fun s hsC hsP => ?_
      have hs_t0 : s ≠ t0 := Finset.ne_of_mem_erase hsP
      have hsT : s ∈ T := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hsP)).1
      have eps : QAdj p s := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hsP)).2
      simp only [CoreQ, Finset.mem_insert, Finset.mem_singleton] at hsC
      rcases hsC with hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq
      · exact hs_t0 hs_eq
      · rw [hs_eq] at eps; exact hQ_no3 t0 p t1 ht0 hpT ht1 ep eps (hQ_symm _ _ et01)
      · rw [hs_eq] at eps
        rcases hp with hp_eq | hp_eq
        · rw [hp_eq] at eps; exact eps.1 rfl
        · rw [hp_eq] at eps; exact hQ_no3 t0 p1 p0 ht0 hp1T hp0T ep1 eps (hQ_symm _ _ ep0)
      · rw [hs_eq] at eps
        rcases hp with hp_eq | hp_eq
        · rw [hp_eq] at eps; exact hQ_no3 t0 p0 p1 ht0 hp0T hp1T ep0 eps (hQ_symm _ _ ep1)
        · rw [hp_eq] at eps; exact eps.1 rfl
      · rw [hs_eq] at eps
        rcases hQ_no4 t0 p q0 t1 ht0 hpT hq0T ht1 ep eps (hQ_symm _ _ eq0) (hQ_symm _ _ et01) with h | h
        · exact ht0_q0 h
        · rcases hp with hp_eq | hp_eq <;> rw [hp_eq] at h
          · exact ht1_p0 h.symm
          · exact ht1_p1 h.symm
      · rw [hs_eq] at eps
        rcases hQ_no4 t0 p q1 t1 ht0 hpT hq1T ht1 ep eps (hQ_symm _ _ eq1) (hQ_symm _ _ et01) with h | h
        · exact ht0_q1 h
        · rcases hp with hp_eq | hp_eq <;> rw [hp_eq] at h
          · exact ht1_p0 h.symm
          · exact ht1_p1 h.symm
    have hdisj_CQ : ∀ q, q ∈ ({q0, q1} : Finset (Finset W)) → Disjoint CoreQ ((T.filter (QAdj q)).erase t1) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hqT : q ∈ T := by rcases hq with rfl | rfl <;> assumption
      have eq' : QAdj t1 q := by rcases hq with rfl | rfl <;> assumption
      refine Finset.disjoint_left.mpr fun s hsC hsQ => ?_
      have hs_t1 : s ≠ t1 := Finset.ne_of_mem_erase hsQ
      have hsT : s ∈ T := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hsQ)).1
      have eqs : QAdj q s := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hsQ)).2
      simp only [CoreQ, Finset.mem_insert, Finset.mem_singleton] at hsC
      rcases hsC with hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq
      · rw [hs_eq] at eqs; exact hQ_no3 t1 q t0 ht1 hqT ht0 eq' eqs et01
      · exact hs_t1 hs_eq
      · rw [hs_eq] at eqs
        rcases hQ_no4 t1 q p0 t0 ht1 hqT hp0T ht0 eq' eqs (hQ_symm _ _ ep0) et01 with h | h
        · exact ht1_p0 h
        · rcases hq with hq_eq | hq_eq <;> rw [hq_eq] at h
          · exact ht0_q0 h.symm
          · exact ht0_q1 h.symm
      · rw [hs_eq] at eqs
        rcases hQ_no4 t1 q p1 t0 ht1 hqT hp1T ht0 eq' eqs (hQ_symm _ _ ep1) et01 with h | h
        · exact ht1_p1 h
        · rcases hq with hq_eq | hq_eq <;> rw [hq_eq] at h
          · exact ht0_q0 h.symm
          · exact ht0_q1 h.symm
      · rw [hs_eq] at eqs
        rcases hq with hq_eq | hq_eq
        · rw [hq_eq] at eqs; exact eqs.1 rfl
        · rw [hq_eq] at eqs; exact hQ_no3 t1 q1 q0 ht1 hq1T hq0T eq1 eqs (hQ_symm _ _ eq0)
      · rw [hs_eq] at eqs
        rcases hq with hq_eq | hq_eq
        · rw [hq_eq] at eqs; exact hQ_no3 t1 q0 q1 ht1 hq0T hq1T eq0 eqs (hQ_symm _ _ eq1)
        · rw [hq_eq] at eqs; exact eqs.1 rfl
    have hP0P1 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun s hs0 hs1 => by
      rcases hQ_no4 t0 p0 s p1 ht0 hp0T (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs0)).1 hp1T
          ep0 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs0)).2
          (hQ_symm _ _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs1)).2) (hQ_symm _ _ ep1) with h | h
      · exact Finset.ne_of_mem_erase hs0 h.symm
      · exact hp01 h
    have hQ0Q1 : Disjoint Q0 Q1 := Finset.disjoint_left.mpr fun s hs0 hs1 => by
      rcases hQ_no4 t1 q0 s q1 ht1 hq0T (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs0)).1 hq1T
          eq0 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs0)).2
          (hQ_symm _ _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs1)).2) (hQ_symm _ _ eq1) with h | h
      · exact Finset.ne_of_mem_erase hs0 h.symm
      · exact hq01 h
    have hPQ_disj : ∀ p q, p ∈ ({p0, p1} : Finset (Finset W)) → q ∈ ({q0, q1} : Finset (Finset W)) →
        Disjoint ((T.filter (QAdj p)).erase t0) ((T.filter (QAdj q)).erase t1) := by
      intro p q hp hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      have hpT : p ∈ T := by rcases hp with rfl | rfl <;> assumption
      have hqT : q ∈ T := by rcases hq with rfl | rfl <;> assumption
      have ep : QAdj t0 p := by rcases hp with rfl | rfl <;> assumption
      have eq' : QAdj t1 q := by rcases hq with rfl | rfl <;> assumption
      have hpq : p ≠ q := by rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> assumption
      have hpt1 : p ≠ t1 := by rcases hp with rfl | rfl <;> exact Ne.symm (by assumption)
      have hqt0 : q ≠ t0 := by rcases hq with rfl | rfl <;> exact Ne.symm (by assumption)
      refine Finset.disjoint_left.mpr fun s hsP hsQ => ?_
      have hsT : s ∈ T := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hsP)).1
      have hsp : QAdj p s := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hsP)).2
      have hsq' : QAdj q s := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hsQ)).2
      exact hQ_no5 t0 p s q t1 ht0 hpT hsT hqT ht1
        (Finset.ne_of_mem_erase hsP).symm hqt0.symm hpq hpt1 (Finset.ne_of_mem_erase hsQ)
        ep hsp (hQ_symm _ _ hsq') (hQ_symm _ _ eq') (hQ_symm _ _ et01)
    let Ps := P0 ∪ P1
    let Qs := Q0 ∪ Q1
    let B2Q := CoreQ ∪ Ps ∪ Qs
    have hPsc : Ps.card = 4 := by rw [Finset.card_union_of_disjoint hP0P1, hP0c, hP1c]
    have hQsc : Qs.card = 4 := by rw [Finset.card_union_of_disjoint hQ0Q1, hQ0c, hQ1c]
    have hCPs : Disjoint CoreQ Ps := Finset.disjoint_union_right.mpr ⟨hdisj_CP p0 (by simp), hdisj_CP p1 (by simp)⟩
    have hCQs : Disjoint CoreQ Qs := Finset.disjoint_union_right.mpr ⟨hdisj_CQ q0 (by simp), hdisj_CQ q1 (by simp)⟩
    have hPsQs : Disjoint Ps Qs := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hPQ_disj p0 q0 (by simp) (by simp), hPQ_disj p0 q1 (by simp) (by simp)⟩,
       Finset.disjoint_union_right.mpr ⟨hPQ_disj p1 q0 (by simp) (by simp), hPQ_disj p1 q1 (by simp) (by simp)⟩⟩
    have hB2Qc : B2Q.card = 14 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hCQs, hPsQs⟩),
          Finset.card_union_of_disjoint hCPs, hCoreQc, hPsc, hQsc]
    have hB2Q_sub : B2Q ⊆ T := by
      intro s hs
      simp only [B2Q, CoreQ, Ps, Qs, P0, P1, Q0, Q1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with (((rfl | rfl | rfl | rfl | rfl | rfl) | (h | h)) | (h | h))
      · exact ht0
      · exact ht1
      · exact hp0T
      · exact hp1T
      · exact hq0T
      · exact hq1T
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    let RQ := T \ B2Q
    have hRQ_le2 : RQ.card ≤ 2 := by
      have h := Finset.card_sdiff_add_card_eq_card hB2Q_sub
      change RQ.card + B2Q.card = T.card at h
      omega
    -- Every x ∈ Ps has 2 neighbors outside its parent p_i, and both lie in Qs ∪ RQ!
    have hPs_out : ∀ x ∈ Ps, 2 ≤ ((T.filter (QAdj x)) ∩ (Qs ∪ RQ)).card := by
      intro x hx
      have hxT : x ∈ T := hB2Q_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
      have hpar : ∃ p, p ∈ ({p0, p1} : Finset (Finset W)) ∧ x ∈ (T.filter (QAdj p)).erase t0 := by
        rcases Finset.mem_union.mp hx with h0 | h1
        · exact ⟨p0, by simp, h0⟩
        · exact ⟨p1, by simp, h1⟩
      obtain ⟨p, hp, hxp⟩ := hpar
      have hpT : p ∈ T := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
      have ep : QAdj t0 p := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
      have epx : QAdj p x := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxp)).2
      have hxt0 : x ≠ t0 := Finset.ne_of_mem_erase hxp
      have hsub : (T.filter (QAdj x)).erase p ⊆ (T.filter (QAdj x)) ∩ (Qs ∪ RQ) := by
        intro y hy
        have hyp : y ≠ p := Finset.ne_of_mem_erase hy
        have hy_f := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)
        have exy : QAdj x y := hy_f.2
        refine Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hy, ?_⟩
        by_cases hyB : y ∈ B2Q
        · apply Finset.mem_union_left
          rcases Finset.mem_union.mp hyB with hyCP | hyQs
          · exfalso
            rcases Finset.mem_union.mp hyCP with hyC | hyPs
            · simp only [CoreQ, Finset.mem_insert, Finset.mem_singleton] at hyC
              rcases hyC with hy_eq | hy_eq | hy_eq | hy_eq | hy_eq | hy_eq
              · rw [hy_eq] at exy; exact hQ_no3 t0 p x ht0 hpT hxT ep epx exy
              · rw [hy_eq] at exy
                rcases hQ_no4 t0 p x t1 ht0 hpT hxT ht1 ep epx exy (hQ_symm _ _ et01) with h | h
                · exact hxt0 h.symm
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                  rcases hp with hp_eq | hp_eq <;> rw [hp_eq] at h
                  · exact ht1_p0 h.symm
                  · exact ht1_p1 h.symm
              · rw [hy_eq] at hyp exy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                rcases hp with hp_eq | hp_eq
                · exact hyp hp_eq.symm
                · rw [hp_eq] at epx
                  rcases hQ_no4 t0 p1 x p0 ht0 hp1T hxT hp0T ep1 epx exy (hQ_symm _ _ ep0) with h | h
                  · exact hxt0 h.symm
                  · exact hp01 h.symm
              · rw [hy_eq] at hyp exy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                rcases hp with hp_eq | hp_eq
                · rw [hp_eq] at epx
                  rcases hQ_no4 t0 p0 x p1 ht0 hp0T hxT hp1T ep0 epx exy (hQ_symm _ _ ep1) with h | h
                  · exact hxt0 h.symm
                  · exact hp01 h
                · exact hyp hp_eq.symm
              · rw [hy_eq] at exy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                have hpt1 : p ≠ t1 := by rcases hp with rfl | rfl <;> exact Ne.symm (by assumption)
                have hpq0 : p ≠ q0 := by rcases hp with rfl | rfl <;> assumption
                exact hQ_no5 t0 p x q0 t1 ht0 hpT hxT hq0T ht1
                  hxt0.symm ht0_q0 hpq0 hpt1 (fun e => Finset.disjoint_left.mp hCPs (by simp [CoreQ]) (e ▸ hx))
                  ep epx exy (hQ_symm _ _ eq0) (hQ_symm _ _ et01)
              · rw [hy_eq] at exy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                have hpt1 : p ≠ t1 := by rcases hp with rfl | rfl <;> exact Ne.symm (by assumption)
                have hpq1 : p ≠ q1 := by rcases hp with rfl | rfl <;> assumption
                exact hQ_no5 t0 p x q1 t1 ht0 hpT hxT hq1T ht1
                  hxt0.symm ht0_q1 hpq1 hpt1 (fun e => Finset.disjoint_left.mp hCPs (by simp [CoreQ]) (e ▸ hx))
                  ep epx exy (hQ_symm _ _ eq1) (hQ_symm _ _ et01)
            · rcases Finset.mem_union.mp hyPs with hy0 | hy1
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                rcases hp with hp_eq | hp_eq
                · rw [hp_eq] at epx
                  exact hQ_no3 p0 x y hp0T hxT hy_f.1 epx exy (hQ_symm _ _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy0)).2)
                · rw [hp_eq] at epx
                  have hxp0 : x ≠ p0 := fun e => Finset.disjoint_left.mp hCPs (by simp [CoreQ]) (e ▸ hx)
                  have ht0y : t0 ≠ y := fun e => Finset.disjoint_left.mp hCPs (by simp [CoreQ]) (e ▸ Finset.mem_union_left _ hy0)
                  have hy_p1 : y ≠ p1 := fun e => Finset.disjoint_left.mp hCPs (by simp [CoreQ]) (e ▸ Finset.mem_union_left _ hy0)
                  exact hQ_no5 t0 p1 x y p0 ht0 hp1T hxT hy_f.1 hp0T
                    hxt0.symm ht0y hy_p1.symm hp01.symm hxp0
                    ep1 epx exy (hQ_symm _ _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy0)).2) (hQ_symm _ _ ep0)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                rcases hp with hp_eq | hp_eq
                · rw [hp_eq] at epx
                  have hxp1 : x ≠ p1 := fun e => Finset.disjoint_left.mp hCPs (by simp [CoreQ]) (e ▸ hx)
                  have ht0y : t0 ≠ y := fun e => Finset.disjoint_left.mp hCPs (by simp [CoreQ]) (e ▸ Finset.mem_union_right _ hy1)
                  have hy_p0 : y ≠ p0 := fun e => Finset.disjoint_left.mp hCPs (by simp [CoreQ]) (e ▸ Finset.mem_union_right _ hy1)
                  exact hQ_no5 t0 p0 x y p1 ht0 hp0T hxT hy_f.1 hp1T
                    hxt0.symm ht0y hy_p0.symm hp01 hxp1
                    ep0 epx exy (hQ_symm _ _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy1)).2) (hQ_symm _ _ ep1)
                · rw [hp_eq] at epx
                  exact hQ_no3 p1 x y hp1T hxT hy_f.1 epx exy (hQ_symm _ _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy1)).2)
          · exact hyQs
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy_f.1, hyB⟩)
      have hcard2 : ((T.filter (QAdj x)).erase p).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpT, hQ_symm _ _ epx⟩), hQ_deg x hxT]
      have := Finset.card_le_card hsub; omega
    -- Double-count edges between Ps and RQ: at most 3 * |RQ| <= 6, whereas Ps sends >= 8 edges to Qs ∪ RQ!
    have hsum_out : 8 ≤ ∑ x ∈ Ps, ((T.filter (QAdj x)) ∩ Qs).card + ∑ x ∈ Ps, ((T.filter (QAdj x)) ∩ RQ).card := by
      have h1 : 8 ≤ ∑ x ∈ Ps, ((T.filter (QAdj x)) ∩ (Qs ∪ RQ)).card := by
        calc 8 = ∑ _x ∈ Ps, 2 := by rw [Finset.sum_const, hPsc]; rfl
          _ ≤ _ := Finset.sum_le_sum hPs_out
      have h2 : ∀ x ∈ Ps, ((T.filter (QAdj x)) ∩ (Qs ∪ RQ)).card ≤
          ((T.filter (QAdj x)) ∩ Qs).card + ((T.filter (QAdj x)) ∩ RQ).card := fun x _ => by
        rw [Finset.inter_union_distrib_left]; exact Finset.card_union_le _ _
      have h3 := Finset.sum_le_sum h2
      rw [Finset.sum_add_distrib] at h3
      omega
    have hsum_RQ : ∑ x ∈ Ps, ((T.filter (QAdj x)) ∩ RQ).card ≤ 6 := by
      have heq : ∑ x ∈ Ps, ((T.filter (QAdj x)) ∩ RQ).card =
          ∑ r ∈ RQ, ((T.filter (QAdj r)) ∩ Ps).card := by
        trans ∑ x ∈ Ps, ∑ r ∈ RQ, if QAdj x r then 1 else 0
        · refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext r; simp only [Finset.mem_inter, Finset.mem_filter]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(Finset.mem_sdiff.mp h.1).1, h.2⟩, h.1⟩⟩
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_filter]
          exact ⟨fun h => ⟨⟨hB2Q_sub (Finset.mem_union_left _ (Finset.mem_union_right _ h.1)), hQ_symm _ _ h.2⟩, h.1⟩,
            fun h => ⟨h.2, hQ_symm _ _ h.1.2⟩⟩
      rw [heq]
      calc ∑ r ∈ RQ, ((T.filter (QAdj r)) ∩ Ps).card
          ≤ ∑ r ∈ RQ, (T.filter (QAdj r)).card := Finset.sum_le_sum (fun r _ => Finset.card_le_card Finset.inter_subset_left)
        _ = ∑ _r ∈ RQ, 3 := Finset.sum_congr rfl (fun r hr => hQ_deg r (Finset.mem_sdiff.mp hr).1)
        _ = 3 * RQ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 6 := by omega
    have hpos_Qs : 0 < ∑ x ∈ Ps, ((T.filter (QAdj x)) ∩ Qs).card := by omega
    obtain ⟨x, hxPs, hx_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos_Qs)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hx_pos)
    rw [Finset.mem_inter, Finset.mem_filter] at hy
    have exy : QAdj x y := hy.1.2
    have hyQs : y ∈ Qs := hy.2
    -- Identify parent p ∈ {p0, p1} of x and parent q ∈ {q0, q1} of y, then lift the 6-cycle t0 - p - x - y - q - t1 - t0!
    have hpar_x : ∃ p, p ∈ ({p0, p1} : Finset (Finset W)) ∧ x ∈ (T.filter (QAdj p)).erase t0 := by
      rcases Finset.mem_union.mp hxPs with h0 | h1
      · exact ⟨p0, by simp, h0⟩
      · exact ⟨p1, by simp, h1⟩
    have hpar_y : ∃ q, q ∈ ({q0, q1} : Finset (Finset W)) ∧ y ∈ (T.filter (QAdj q)).erase t1 := by
      rcases Finset.mem_union.mp hyQs with h0 | h1
      · exact ⟨q0, by simp, h0⟩
      · exact ⟨q1, by simp, h1⟩
    obtain ⟨p, hp, hxp⟩ := hpar_x
    obtain ⟨q, hq, hyq⟩ := hpar_y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    have hpT : p ∈ T := by rcases hp with rfl | rfl <;> assumption
    have hqT : q ∈ T := by rcases hq with rfl | rfl <;> assumption
    have ep : QAdj t0 p := by rcases hp with rfl | rfl <;> assumption
    have eq' : QAdj t1 q := by rcases hq with rfl | rfl <;> assumption
    have hp_t1 : p ≠ t1 := by rcases hp with rfl | rfl <;> exact Ne.symm (by assumption)
    have hq_t0 : q ≠ t0 := by rcases hq with rfl | rfl <;> exact Ne.symm (by assumption)
    have hpq : p ≠ q := by rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> assumption
    have hxT : x ∈ T := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxp)).1
    have hyT : y ∈ T := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyq)).1
    have epx : QAdj p x := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxp)).2
    have eqy : QAdj q y := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyq)).2
    have h_disj_xC : ∀ s ∈ CoreQ, s ≠ x := fun s hs e => Finset.disjoint_left.mp hCPs hs (e ▸ hxPs)
    have h_disj_yC : ∀ s ∈ CoreQ, s ≠ y := fun s hs e => Finset.disjoint_left.mp hCQs hs (e ▸ hyQs)
    have hpC : p ∈ CoreQ := by rcases hp with rfl | rfl <;> simp [CoreQ]
    have hqC : q ∈ CoreQ := by rcases hq with rfl | rfl <;> simp [CoreQ]
    exact hlift_C6 t0 p x y q t1 ht0 hpT hxT hyT hqT ht1
      ep.1 (h_disj_xC t0 (by simp [CoreQ])) (h_disj_yC t0 (by simp [CoreQ])) hq_t0.symm et01.1
      (h_disj_xC p hpC) (h_disj_yC p hpC) hpq hp_t1
      exy.1 (h_disj_xC q hqC).symm (h_disj_xC t1 (by simp [CoreQ])).symm
      (h_disj_yC q hqC).symm (h_disj_yC t1 (by simp [CoreQ])).symm eq'.1.symm
      ep epx exy (hQ_symm _ _ eqy) (hQ_symm _ _ eq') (hQ_symm _ _ et01)

end Helpers

/-- 4-regular `{C_4, C_5}`-free graphs on `23 ≤ |W|` vertices having a triangle with a 1-triangle
vertex contain a cycle of length `2 ^ k` (`3 ≤ k`). -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
      ∃ u, H.Adj c u ∧ ¬ ∃ w, H.Adj c w ∧ H.Adj w u) →
    ¬ cycleGraph 5 ⊑ H →
    23 ≤ Fintype.card W →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- 4-regular `{C_4, C_5}`-free graphs on `27 ≤ |W|` vertices containing a triangle, where every
vertex of every triangle lies in 2 triangles, contain a cycle of length `2 ^ k` (`3 ≤ k`). -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    (∀ a b c, H.Adj a b → H.Adj b c → H.Adj c a → ∀ u, H.Adj a u → ∃ w, H.Adj a w ∧ H.Adj w u) →
    ¬ cycleGraph 5 ⊑ H →
    27 ≤ Fintype.card W →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 W H _ _ hne hdeg hsq htri h5 _
  classical
  by_cases hall2 : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj c a → ∀ u, H.Adj a u → ∃ w, H.Adj a w ∧ H.Adj w u
  · rcases all_tri_twoTri_ge_27_or_C8 H hdeg hsq htri h5 hall2 with h27 | hC8
    · exact h2 W H hne hdeg hsq htri hall2 h5 h27
    · exact ⟨3, le_rfl, hC8⟩
  · push Not at hall2
    obtain ⟨a, b, c, hab, hbc, hca, u, hau, hno⟩ := hall2
    have hno' : ¬ ∃ w, H.Adj a w ∧ H.Adj w u := fun ⟨w, hw1, hw2⟩ => hno w hw1 hw2
    have h23 := card_ge_23_of_oneTri_on_tri H hdeg hsq h5 hbc hca hab ⟨u, hau, hno'⟩
    exact h1 W H hne hdeg hsq ⟨b, c, a, hbc, hca, hab, u, hau, hno'⟩ h5 h23

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H2_R1
