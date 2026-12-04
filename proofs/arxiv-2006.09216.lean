import OMAStatements.S_arxiv_2006_09216
import Mathlib

-- Theorem 4.1 of arXiv:2006.09216. Sort the m parts decreasingly and add m - 1 - 2j to the j-th
-- part (j = 0, ..., m - 1). This preserves the sum and is a bijection from partitions with all
-- parts > m + k - i onto partitions with parts at least k + 2 - i differing pairwise by at least 2,
-- which are exactly the partitions counted by b; the inverse subtracts the same staircase.

namespace OMA.Proof_arxiv_2006_09216

open Finset

/-- The `j`-th largest element of a multiset of naturals (0-indexed). -/
def el (s : Multiset ℕ) (j : ℕ) : ℕ := (s.sort (· ≥ ·)).getD j 0

lemma el_eq (s : Multiset ℕ) {j : ℕ} (h : j < (s.sort (· ≥ ·)).length) :
    el s j = (s.sort (· ≥ ·))[j] := List.getD_eq_getElem _ _ h

lemma map_el (s : Multiset ℕ) : (Multiset.range (Multiset.card s)).map (el s) = s := by
  conv_rhs => rw [← Multiset.sort_eq s (· ≥ ·)]
  rw [Multiset.range, Multiset.map_coe, Multiset.coe_eq_coe, ← Multiset.length_sort (· ≥ ·)]
  refine List.Perm.of_eq (List.ext_getElem (by simp) fun j h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_range]
  exact el_eq s h2

lemma el_mem (s : Multiset ℕ) {j : ℕ} (hj : j < Multiset.card s) : el s j ∈ s := by
  have := Multiset.mem_map_of_mem (el s) (Multiset.mem_range.2 hj)
  rwa [map_el] at this

lemma el_anti (s : Multiset ℕ) {a c : ℕ} (hac : a ≤ c) (hc : c < Multiset.card s) :
    el s c ≤ el s a := by
  rcases hac.lt_or_eq with h | rfl
  · have hp := List.pairwise_iff_getElem.1 (Multiset.pairwise_sort s (· ≥ ·)) a c
      (by simp; omega) (by simp; omega) h
    rw [el_eq s (by simp; omega), el_eq s (by simp; omega)]
    exact hp
  · exact le_rfl

lemma el_inj (s : Multiset ℕ) (hs : s.Nodup) {a c : ℕ} (ha : a < Multiset.card s)
    (hc : c < Multiset.card s) (h : el s a = el s c) : a = c := by
  have hn : (s.sort (· ≥ ·)).Nodup := Multiset.coe_nodup.1 (by rw [Multiset.sort_eq]; exact hs)
  rw [el_eq s (by simp; omega), el_eq s (by simp; omega)] at h
  exact (hn.getElem_inj_iff).1 h

lemma el_map (g : ℕ → ℕ) (m : ℕ) (hg : ∀ a c, a < c → c < m → g c ≤ g a) {j : ℕ} (hj : j < m) :
    el ((Multiset.range m).map g) j = g j := by
  have hs : ((Multiset.range m).map g).sort (· ≥ ·) = (List.range m).map g := by
    apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (Multiset.pairwise_sort _ _)
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp_of_mem fun _ hc h => hg _ _ h (List.mem_range.1 hc)
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; rfl
  simp [el, hs, hj]

lemma sum_shift {f g : ℕ → ℕ} {m : ℕ} (h : ∀ j < m, f j + (m - 1) = g j + 2 * j) :
    ∑ j ∈ range m, f j = ∑ j ∈ range m, g j := by
  have h1 : ∑ j ∈ range m, (f j + (m - 1)) = ∑ j ∈ range m, (g j + 2 * j) :=
    Finset.sum_congr rfl fun j hj => h j (mem_range.1 hj)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← Finset.mul_sum,
    mul_comm 2, Finset.sum_range_id_mul_two] at h1
  omega

/-- Add the staircase `m - 1, m - 3, ..., 1 - m` to the parts, largest first. -/
def up (s : Multiset ℕ) : Multiset ℕ :=
  (Multiset.range (Multiset.card s)).map fun j => el s j + (Multiset.card s - 1) - 2 * j

/-- Subtract the staircase `m - 1, m - 3, ..., 1 - m` from the parts, largest first. -/
def dn (s : Multiset ℕ) : Multiset ℕ :=
  (Multiset.range (Multiset.card s)).map fun j => el s j + 2 * j - (Multiset.card s - 1)

lemma card_up (s : Multiset ℕ) : Multiset.card (up s) = Multiset.card s := by simp [up]
lemma card_dn (s : Multiset ℕ) : Multiset.card (dn s) = Multiset.card s := by simp [dn]

section upside
variable (s : Multiset ℕ) (H : ∀ x ∈ s, Multiset.card s - 1 < x)
include H

lemma el_ge {j : ℕ} (hj : j < Multiset.card s) : Multiset.card s ≤ el s j := by
  have := H _ (el_mem s hj); omega

lemma up_gap {a c : ℕ} (hac : a < c) (hc : c < Multiset.card s) :
    el s c + (Multiset.card s - 1) - 2 * c + 2 ≤ el s a + (Multiset.card s - 1) - 2 * a := by
  have := el_anti s hac.le hc; have := el_ge s H hc; have := el_ge s H (hac.trans hc); omega

lemma el_up {j : ℕ} (hj : j < Multiset.card s) :
    el (up s) j = el s j + (Multiset.card s - 1) - 2 * j :=
  el_map _ _ (fun _ _ h hc => by have := up_gap s H h hc; omega) hj

lemma up_pos : ∀ x ∈ up s, 0 < x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
  have hj := Multiset.mem_range.1 hj
  have := el_ge s H hj; omega

lemma up_sum : (up s).sum = s.sum := by
  conv_rhs => rw [← map_el s]
  unfold up
  rw [Multiset.range, Multiset.map_coe, Multiset.map_coe, Multiset.sum_coe, Multiset.sum_coe,
    ← List.sum_toFinset _ List.nodup_range, ← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  exact (sum_shift fun j hj => by have := el_ge s H hj; omega).symm

lemma dn_up : dn (up s) = s := by
  conv_rhs => rw [← map_el s]
  unfold dn
  rw [card_up]
  refine Multiset.map_congr rfl fun j hj => ?_
  have hj := Multiset.mem_range.1 hj
  rw [el_up s H hj]
  have := el_ge s H hj; omega

end upside

section dnside
variable (s : Multiset ℕ) (Hp : ∀ x ∈ s, 0 < x) (Hn : s.Nodup) (Hc : ∀ x ∈ s, x + 1 ∉ s)
include Hn Hc

lemma dn_gap1 {a c : ℕ} (hac : a < c) (hc : c < Multiset.card s) : el s c + 2 ≤ el s a := by
  have h1 := el_anti s hac.le hc
  have h2 : el s c ≠ el s a := fun h => by
    have := el_inj s Hn hc (hac.trans hc) h; omega
  have h3 : el s c + 1 ≠ el s a := fun h => Hc _ (el_mem s hc) (h ▸ el_mem s (hac.trans hc))
  omega

lemma dn_gap {a c : ℕ} (hac : a ≤ c) (hc : c < Multiset.card s) :
    el s c + 2 * (c - a) ≤ el s a := by
  induction c, hac using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    have := dn_gap1 s Hn Hc (by omega : c < c + 1) hc
    have := ih (by omega); omega

include Hp in
lemma el_dn_ge {j : ℕ} (hj : j < Multiset.card s) :
    2 * (Multiset.card s - 1 - j) + 1 ≤ el s j := by
  have h1 := dn_gap s Hn Hc (a := j) (c := Multiset.card s - 1) (by omega) (by omega)
  have h2 := Hp _ (el_mem s (show Multiset.card s - 1 < Multiset.card s by omega))
  omega

include Hp in
lemma el_dn {j : ℕ} (hj : j < Multiset.card s) :
    el (dn s) j = el s j + 2 * j - (Multiset.card s - 1) :=
  el_map _ _ (fun a c h hc => by
    have := dn_gap s Hn Hc h.le hc; have := el_dn_ge s Hp Hn Hc hc; omega) hj

include Hp in
lemma dn_pos : ∀ x ∈ dn s, 0 < x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
  have hj := Multiset.mem_range.1 hj
  have := el_dn_ge s Hp Hn Hc hj; omega

include Hp in
lemma dn_sum : (dn s).sum = s.sum := by
  conv_rhs => rw [← map_el s]
  unfold dn
  rw [Multiset.range, Multiset.map_coe, Multiset.map_coe, Multiset.sum_coe, Multiset.sum_coe,
    ← List.sum_toFinset _ List.nodup_range, ← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  exact sum_shift fun j hj => by have := el_dn_ge s Hp Hn Hc hj; omega

include Hp in
lemma up_dn : up (dn s) = s := by
  conv_rhs => rw [← map_el s]
  unfold up
  rw [card_dn]
  refine Multiset.map_congr rfl fun j hj => ?_
  have hj := Multiset.mem_range.1 hj
  rw [el_dn s Hp Hn Hc hj]
  have := el_dn_ge s Hp Hn Hc hj; omega

end dnside

lemma gap_props (g : ℕ → ℕ) (m : ℕ) (hg : ∀ a c, a < c → c < m → g c + 2 ≤ g a) :
    ((Multiset.range m).map g).Nodup ∧
      ∀ x ∈ (Multiset.range m).map g, x + 1 ∉ (Multiset.range m).map g := by
  refine ⟨Multiset.Nodup.map_on (fun a ha c hc h => ?_) (Multiset.nodup_range m), ?_⟩
  · rw [Multiset.mem_range] at ha hc
    rcases lt_trichotomy a c with h' | h' | h'
    · have := hg a c h' hc; omega
    · exact h'
    · have := hg c a h' ha; omega
  · intro x hx hx1
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨c, hc, h⟩ := Multiset.mem_map.1 hx1
    rw [Multiset.mem_range] at ha hc
    rcases lt_trichotomy a c with h' | h' | h'
    · have := hg a c h' hc; omega
    · subst h'; omega
    · have := hg c a h' ha; omega

theorem main_proof (n m k i : ℕ) (hk : 1 ≤ k) (hi : i = 1 ∨ i = 2) :
    S_arxiv_2006_09216.c k i m n = S_arxiv_2006_09216.b k i m n := by
  unfold S_arxiv_2006_09216.c S_arxiv_2006_09216.b
  have hC : ∀ p : n.Partition, (Multiset.card p.parts = m ∧ ∀ x ∈ p.parts, m + k - i < x) →
      ∀ x ∈ p.parts, Multiset.card p.parts - 1 < x := by
    intro p hp x hx; have := hp.2 x hx; omega
  refine Finset.card_bij'
    (fun p hp => ⟨up p.parts, fun {x} hx => up_pos p.parts (hC p (by simpa using hp)) x hx,
      (up_sum _ (hC p (by simpa using hp))).trans p.parts_sum⟩)
    (fun q hq => ⟨dn q.parts, fun {x} hx => dn_pos q.parts (fun _ h => q.parts_pos h)
      (by simp at hq; exact hq.2.2.2.1) (by simp at hq; exact hq.2.2.2.2) x hx,
      (dn_sum _ (fun _ h => q.parts_pos h) (by simp at hq; exact hq.2.2.2.1)
        (by simp at hq; exact hq.2.2.2.2)).trans q.parts_sum⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have H := hC p hp
    obtain ⟨hm, hl⟩ := hp
    have hgap : ∀ a c, a < c → c < Multiset.card p.parts →
        el p.parts c + (Multiset.card p.parts - 1) - 2 * c + 2 ≤
          el p.parts a + (Multiset.card p.parts - 1) - 2 * a :=
      fun a c h hc => up_gap p.parts H h hc
    obtain ⟨hnd, hcons⟩ := gap_props _ _ hgap
    have hge : ∀ x ∈ up p.parts, k + 2 - i ≤ x := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
      rw [Multiset.mem_range] at hj
      have := hl _ (el_mem _ hj); omega
    refine ⟨by rw [card_up, hm], fun x hx => by have := hge x hx; omega, ?_, hnd, hcons⟩
    rcases hi with rfl | rfl
    · rw [Multiset.count_eq_zero.2 fun h => by have := hge k h; omega]
    · exact Multiset.nodup_iff_count_le_one.1 hnd k
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    obtain ⟨hm, hl, hcnt, hnd, hcons⟩ := hq
    have hp : ∀ x ∈ q.parts, 0 < x := fun _ h => q.parts_pos h
    have hge : ∀ x ∈ q.parts, k + 2 - i ≤ x := by
      intro x hx
      have := hl x hx
      rcases hi with rfl | rfl
      · have : x ≠ k := by
          rintro rfl
          exact absurd (Multiset.count_pos.2 hx) (by omega)
        omega
      · omega
    refine ⟨by rw [card_dn, hm], fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
    rw [Multiset.mem_range] at hj
    have h1 := dn_gap q.parts hnd hcons (a := j) (c := Multiset.card q.parts - 1) (by omega)
      (by omega)
    have h2 := hge _ (el_mem q.parts (show Multiset.card q.parts - 1 < Multiset.card q.parts by
      omega))
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Nat.Partition.ext (dn_up p.parts (hC p hp))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact Nat.Partition.ext (up_dn q.parts (fun _ h => q.parts_pos h) hq.2.2.2.1 hq.2.2.2.2)

end OMA.Proof_arxiv_2006_09216

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_09216.main :=
  OMA.Proof_arxiv_2006_09216.main_proof
