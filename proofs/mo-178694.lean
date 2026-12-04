import OMAStatements.S_mo_178694
import Mathlib

open Multiset Filter
open scoped BigOperators Topology

namespace OMA.X_mo_178694

open OMA.S_mo_178694
open OMA.S_mo_178694.UrnMix

lemma configurations_iff {s : Multiset ℕ} {m C : ℕ} :
    s ∈ configurations m C ↔ s.card = m ∧ ∀ a ∈ s, a ≤ C := by
  induction m generalizing s with
  | zero => simp [configurations, Multiset.card_eq_zero]; rintro rfl; simp
  | succ m ih =>
    simp only [configurations, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨rfl, hb⟩ := ih.mp ht
      refine ⟨card_cons _ _, fun b hb' => ?_⟩
      rcases mem_cons.mp hb' with rfl | ht'
      · omega
      · exact hb b ht'
    · rintro ⟨hm, hb⟩
      obtain ⟨a, t, rfl⟩ : ∃ a t, s = a ::ₘ t := by
        obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
        exact ⟨a, s.erase a, (cons_erase ha).symm⟩
      refine ⟨a, Nat.lt_succ_of_le (hb a (mem_cons_self _ _)), t, ih.mpr ⟨?_, ?_⟩, rfl⟩
      · simpa only [card_cons, Nat.add_right_cancel_iff] using hm
      · exact fun b h => hb b (mem_cons_of_mem h)

lemma states_iff {s : Multiset ℕ} {N C B : ℕ} :
    s ∈ states N C B ↔ s.card = N + 1 ∧ (∀ a ∈ s, a ≤ C) ∧ s.sum = B := by
  simp only [states, Finset.mem_filter, configurations_iff, and_assoc]

lemma keep_data {N C B : ℕ} (s : State N C B) :
    s.val.card = N + 1 ∧ (∀ a ∈ s.val, a ≤ C) ∧ s.val.sum = B :=
  states_iff.mp s.property

lemma split_donors {N C B : ℕ} (s : State N C B) :
    (minimum s.val ::ₘ (donors s.val : Multiset ℕ)) = s.val := by
  have h := Multiset.sort_eq s.val (· ≤ ·)
  cases hs : s.val.sort (· ≤ ·) with
  | nil =>
    have hc := (keep_data s).1
    rw [hs] at h
    rw [← h] at hc
    simp at hc
  | cons a as_ => simpa [minimum, donors, hs] using h

lemma minimum_le {N C B : ℕ} (s : State N C B) : minimum s.val ≤ C :=
  (keep_data s).2.1 _ (by
    exact Eq.subst (motive := fun t : Multiset ℕ => minimum s.val ∈ t) (split_donors s)
      (mem_cons_self (minimum s.val) (donors s.val : Multiset ℕ)))

lemma minimum_le_mem {N C B : ℕ} (s : State N C B) {a : ℕ} (ha : a ∈ s.val) :
    minimum s.val ≤ a := by
  have hm := (mem_sort (· ≤ ·)).mpr ha
  have hp := pairwise_sort s.val (· ≤ ·)
  cases hs : s.val.sort (· ≤ ·) with
  | nil => simp [hs] at hm
  | cons x l =>
    rw [hs] at hm hp
    unfold minimum
    rw [hs, List.headD_cons]
    rcases List.mem_cons.mp hm with rfl | ht
    · exact le_rfl
    · exact (List.pairwise_cons.mp hp).1 a ht

lemma donors_length {N C B : ℕ} (s : State N C B) : (donors s.val).length = N := by
  have h := congrArg Multiset.card (split_donors s)
  simp only [card_cons, coe_card, (keep_data s).1] at h
  omega

lemma donors_sum {N C B : ℕ} (s : State N C B) :
    (donors s.val).sum = B - minimum s.val := by
  have h := congrArg Multiset.sum (split_donors s)
  simp only [sum_cons, (keep_data s).2.2] at h
  change minimum s.val + (donors s.val).sum = B at h
  omega

lemma donors_le {N C B : ℕ} (s : State N C B) {j : ℕ} (hj : j ∈ donors s.val) : j ≤ C := by
  apply (keep_data s).2.1 j
  rw [← split_donors s]
  exact mem_cons_of_mem (mem_coe.mpr hj)

lemma kernel_small (N C B : ℕ) (h : B < C) (s t : State N C B) : kernel s t = 0 := by
  unfold kernel weight
  have hc : C ∉ t.val := fun hm => by
    have hh := congrArg Multiset.sum (cons_erase hm)
    rw [sum_cons, (keep_data t).2.2] at hh
    omega
  rw [if_neg hc, Nat.cast_zero, zero_div]

def keep (m C w : ℕ) : Finset (Multiset ℕ) :=
  (configurations m C).filter (fun x => x.sum = w)

lemma mem_keep {s : Multiset ℕ} {m C w : ℕ} :
    s ∈ keep m C w ↔ s.card = m ∧ (∀ a ∈ s, a ≤ C) ∧ s.sum = w := by
  simp only [keep, Finset.mem_filter, configurations_iff, and_assoc]

lemma erase_data {s : Multiset ℕ} {j m C w : ℕ} (hs : s ∈ keep (m + 1) C w)
    (hj : j ∈ s) : j ≤ w ∧ s.erase j ∈ keep m C (w - j) := by
  obtain ⟨hc, hb, hsum⟩ := mem_keep.mp hs
  have h := congrArg Multiset.sum (cons_erase hj)
  rw [Multiset.sum_cons, hsum] at h
  refine ⟨by omega, mem_keep.mpr ⟨?_, ?_, by omega⟩⟩
  · have h' := card_erase_add_one hj
    omega
  · exact fun a ha => hb a (mem_of_mem_erase ha)

lemma cons_data {s : Multiset ℕ} {j m C w : ℕ} (hj : j ≤ C) (hjw : j ≤ w)
    (hs : s ∈ keep m C (w - j)) : j ::ₘ s ∈ keep (m + 1) C w := by
  obtain ⟨hc, hb, hsum⟩ := mem_keep.mp hs
  refine mem_keep.mpr ⟨by simp [hc], ?_, by rw [sum_cons, hsum]; omega⟩
  intro a ha
  rcases mem_cons.mp ha with rfl | hs'
  · exact hj
  · exact hb a hs'

lemma sum_erase (m C w j : ℕ) (hc : j ≤ C) (f : Multiset ℕ → ℕ) :
    (∑ s ∈ keep (m + 1) C w, if j ∈ s then f (s.erase j) else 0) =
      if j ≤ w then ∑ t ∈ keep m C (w - j), f t else 0 := by
  rw [← Finset.sum_filter]
  split_ifs with hw
  · refine Finset.sum_bij' (fun s _ => s.erase j) (fun t _ => j ::ₘ t) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      exact (erase_data (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2).2
    · intro t ht
      exact Finset.mem_filter.mpr ⟨cons_data hc hw ht, mem_cons_self _ _⟩
    · exact fun s hs => cons_erase (Finset.mem_filter.mp hs).2
    · exact fun t _ => erase_cons_head j t
    · exact fun _ _ => rfl
  · apply Finset.sum_eq_zero
    intro s hs
    have h := Finset.mem_filter.mp hs
    exact (hw (erase_data h.1 h.2).1).elim

lemma choose_truncation (a b w : ℕ) :
    (∑ j ∈ Finset.range (a + 1), if j ≤ w then a.choose j * b.choose (w - j) else 0) =
      (a + b).choose w := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)]
  by_cases h : a ≤ w
  · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) (fun j _ hj => ?_)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [if_pos (by have := Finset.mem_range.mp hj; omega)]
    · have hj' : a < j := by simp only [Finset.mem_range, not_lt] at hj; omega
      rw [Nat.choose_eq_zero_of_lt hj', zero_mul]
  · rw [← Finset.sum_filter]
    have heq : ((Finset.range (a + 1)).filter (· ≤ w)) = Finset.range (w + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [heq]

lemma sum_ways (l : List ℕ) (C w : ℕ) (hl : ∀ a ∈ l, a ≤ C) :
    (∑ s ∈ keep l.length C w, ways l s) = l.sum.choose w := by
  induction l generalizing w with
  | nil =>
    by_cases hw : w = 0
    · subst w; simp [keep, configurations, ways]
    · have hkeep : keep 0 C w = ∅ := by
        simp [keep, configurations, Ne.symm hw]
      rw [List.length_nil, hkeep, Finset.sum_empty, List.sum_nil, Nat.choose_eq_zero_of_lt (by omega)]
  | cons a l ih =>
    simp only [List.length_cons, List.sum_cons, ways]
    rw [Finset.sum_comm]
    have hadd (j : ℕ) (hj : j ∈ Finset.range (a + 1)) :
        (∑ s ∈ keep (l.length + 1) C w, if j ∈ s then a.choose j * ways l (s.erase j) else 0) =
          if j ≤ w then a.choose j * l.sum.choose (w - j) else 0 := by
      let M := a.choose j
      have hM : j ≤ C := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans
        (hl a (List.mem_cons_self ..))
      have heq : (∑ s ∈ keep (l.length + 1) C w,
        if j ∈ s then M * ways l (s.erase j) else 0) =
        M * (∑ s ∈ keep (l.length + 1) C w, if j ∈ s then ways l (s.erase j) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        split_ifs <;> simp
      change (∑ s ∈ keep (l.length + 1) C w,
        if j ∈ s then M * ways l (s.erase j) else 0) = _
      rw [heq, sum_erase l.length C w j hM (ways l)]
      split_ifs <;> simp [M, ih _ (fun a ha => hl a (List.mem_cons_of_mem _ ha))]
    rw [← choose_truncation]
    exact Finset.sum_congr rfl hadd

lemma total_choose {N C B : ℕ} (hBC : C ≤ B) (s : State N C B) :
    total s = (B - minimum s.val).choose (B - C) := by
  classical
  unfold total weight
  rw [Finset.sum_coe_sort _ (fun t : Multiset ℕ => if C ∈ t then ways (donors s.val) (t.erase C) else 0)]
  rw [← Finset.sum_filter]
  have hsum : (∑ t ∈ (states N C B).filter (fun t => C ∈ t), ways (donors s.val) (t.erase C)) =
      ∑ u ∈ keep N C (B - C), ways (donors s.val) u := by
    refine Finset.sum_bij' (fun t _ => t.erase C) (fun u _ => C ::ₘ u) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      have h := Finset.mem_filter.mp ht
      exact (erase_data (show t ∈ keep (N + 1) C B from h.1) h.2).2
    · intro u hu
      exact Finset.mem_filter.mpr ⟨(cons_data le_rfl hBC hu : C ::ₘ u ∈ keep (N + 1) C B),
        mem_cons_self _ _⟩
    · exact fun t ht => cons_erase (Finset.mem_filter.mp ht).2
    · exact fun u _ => erase_cons_head C u
    · exact fun _ _ => rfl
  rw [hsum]
  simpa only [donors_length s, donors_sum s] using
    sum_ways (donors s.val) C (B - C) (fun _ => donors_le s)

lemma total_pos {N C B : ℕ} (hBC : C ≤ B) (s : State N C B) :
    0 < total s := by
  rw [total_choose hBC s]
  exact Nat.choose_pos (by have := minimum_le s; omega)

lemma prob_kernel {N C B : ℕ} (hBC : C ≤ B) (s : State N C B) : prob (kernel s) := by
  refine ⟨fun t => by unfold kernel; positivity, ?_⟩
  simp_rw [kernel]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← total, div_self]
  exact_mod_cast (total_pos hBC s).ne'

lemma total_le_pow {N C B : ℕ} (hBC : C ≤ B) (s : State N C B) : total s ≤ 2 ^ B := by
  rw [total_choose hBC s]
  calc
    _ ≤ ∑ j ∈ Finset.range (B - minimum s.val + 1), (B - minimum s.val).choose j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr
        (by have := minimum_le s; omega))
    _ = 2 ^ (B - minimum s.val) := Nat.sum_range_choose _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

lemma kernel_lower {N C B : ℕ} (hBC : C ≤ B) (s t : State N C B) (hw : 0 < weight s t) :
    (1 : ℝ) / 2 ^ B ≤ kernel s t := by
  have hpos : 0 < (total s : ℝ) := by exact_mod_cast total_pos hBC s
  have hn : (total s : ℝ) ≤ 2 ^ B := by exact_mod_cast total_le_pow hBC s
  have hw' : (1 : ℝ) ≤ weight s t := by exact_mod_cast Nat.succ_le_of_lt hw
  exact (div_le_div_of_nonneg_left zero_le_one hpos hn).trans
    (div_le_div_of_nonneg_right hw' hpos.le)


lemma coe_list_cons (a : ℕ) (l : List ℕ) :
    ((a :: l : List ℕ) : Multiset ℕ) = a ::ₘ (l : Multiset ℕ) := rfl

abbrev Retains := List.Forall₂ (fun a j : ℕ => j ≤ a)

lemma retains_le {l ys : List ℕ} (h : Retains l ys) (C : ℕ) :
    (∀ a ∈ l, a ≤ C) → ∀ a ∈ ys, a ≤ C := by
  induction h with
  | nil => simp
  | @cons a j l ys hj _ ih =>
    intro hbound b hb
    rcases List.mem_cons.mp hb with rfl | htail
    · exact hj.trans (hbound a (List.mem_cons_self ..))
    · exact ih (fun x hx => hbound x (List.mem_cons_of_mem _ hx)) b htail

lemma ways_positive {l ys : List ℕ} (h : Retains l ys) :
    0 < ways l (ys : Multiset ℕ) := by
  induction h with
  | nil => simp [ways]
  | @cons a j l ys hj _ ih =>
    simp only [ways, coe_list_cons]
    have ht : j ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hsum := Finset.single_le_sum (f := fun i => if i ∈ j ::ₘ (ys : Multiset ℕ)
      then a.choose i * ways l ((j ::ₘ (ys : Multiset ℕ)).erase i) else 0)
      (fun _ _ => Nat.zero_le _) ht
    simp only [mem_cons_self, if_true, erase_cons_head] at hsum
    exact (Nat.mul_pos (Nat.choose_pos hj) ih).trans_le hsum

def remainderCapacity (C : ℕ) (l : List ℕ) : ℕ := (l.filter (· ≠ C)).sum

lemma sum_parts (C : ℕ) (l : List ℕ) :
    l.sum = l.count C * C + remainderCapacity C l := by
  induction l with
  | nil => simp [remainderCapacity]
  | cons a l ih =>
    by_cases ha : a = C
    · subst a
      simp [remainderCapacity, ih, Nat.add_mul, Nat.add_assoc, Nat.add_comm]
    · simp [remainderCapacity, ih, ha, Nat.add_left_comm]

lemma retain_full (C : ℕ) (l : List ℕ) (w : ℕ) (hl : ∀ a ∈ l, a ≤ C)
    (hw : w ≤ remainderCapacity C l) :
    ∃ ys : List ℕ, Retains l ys ∧ ys.count C = l.count C ∧ ys.sum = l.count C * C + w := by
  induction l generalizing w with
  | nil =>
    have hz : w = 0 := by simpa [remainderCapacity] using hw
    subst w
    exact ⟨[], List.Forall₂.nil, rfl, by simp⟩
  | cons a l ih =>
    have hl' : ∀ x ∈ l, x ≤ C := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases heq : a = C
    · subst a
      obtain ⟨ys, hr, hg, hs⟩ := ih w hl' (by simpa [remainderCapacity] using hw)
      refine ⟨C :: ys, List.Forall₂.cons le_rfl hr, ?_, ?_⟩
      · simp [hg]
      · simp [hs, Nat.add_mul, Nat.add_comm, Nat.add_left_comm]
    · let j := min a w
      have hj : j ≤ a := min_le_left _ _
      have hja : j ≠ C := (hj.trans_lt (lt_of_le_of_ne (hl a (List.mem_cons_self ..)) heq)).ne
      have hw' : w - j ≤ remainderCapacity C l := by
        have hh : w ≤ a + remainderCapacity C l := by simpa [remainderCapacity, heq] using hw
        dsimp [j]
        omega
      obtain ⟨ys, hr, hg, hs⟩ := ih (w - j) hl' hw'
      refine ⟨j :: ys, List.Forall₂.cons hj hr, ?_, ?_⟩
      · simp [hg, heq, hja]
      · simp only [List.sum_cons, hs, List.count_cons, beq_iff_eq, if_neg heq, Nat.add_zero]
        have : j ≤ w := min_le_right _ _
        omega

def eitherFull (C a : ℕ) : ℕ := if a = C then C else 0

lemma retain_either (C : ℕ) (l : List ℕ) : Retains l (l.map (eitherFull C)) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    apply List.Forall₂.cons _ ih
    by_cases h : a = C <;> simp [eitherFull, h]

lemma either_full_counts (C : ℕ) (l : List ℕ) :
    (l.map (eitherFull C) : Multiset ℕ) =
      replicate (l.count C) C + replicate (l.length - l.count C) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a = C
    · subst a
      simp [coe_list_cons, eitherFull, ih, replicate_succ, cons_add]
    · have hle := List.count_le_length (a := C) (l := l)
      have hidx : l.length + 1 - l.count C = l.length - l.count C + 1 := by omega
      simp only [List.map_cons, coe_list_cons, eitherFull, if_neg ha, ih, List.count_cons, beq_iff_eq,
        Nat.add_zero, List.length_cons, hidx, replicate_succ, add_cons]

lemma retain_partial (C r : ℕ) (hr : r ≤ C) (l : List ℕ) (hcount : 0 < l.count C) :
    ∃ ys : List ℕ, Retains l ys ∧ (ys : Multiset ℕ) =
      replicate (l.count C - 1) C + (r ::ₘ replicate (l.length - l.count C) 0) := by
  induction l with
  | nil => simp at hcount
  | cons a l ih =>
    by_cases ha : a = C
    · subst a
      refine ⟨r :: l.map (eitherFull C), List.Forall₂.cons hr (retain_either C l), ?_⟩
      simp [coe_list_cons, either_full_counts, add_cons]
    · have hc : 0 < l.count C := by simpa [List.count_cons, ha] using hcount
      obtain ⟨ys, hy, he⟩ := ih hc
      refine ⟨0 :: ys, List.Forall₂.cons (Nat.zero_le _) hy, ?_⟩
      have hle := List.count_le_length (a := C) (l := l)
      have hidx : l.length + 1 - l.count C = l.length - l.count C + 1 := by omega
      simp only [coe_list_cons, he, List.count_cons, beq_iff_eq, if_neg ha, Nat.add_zero, List.length_cons,
        hidx, replicate_succ, add_cons]
      exact cons_swap ..

lemma minimum_lt {N C B : ℕ} (hC : 0 < C) (hB : B ≤ N * C) (s : State N C B) :
    minimum s.val < C := by
  by_contra! h
  have heq : s.val = replicate (s.val.card) C := eq_replicate_of_mem fun a ha =>
    le_antisymm ((keep_data s).2.1 a ha) (h.trans (minimum_le_mem s ha))
  have hh := congrArg Multiset.sum heq
  rw [(keep_data s).2.2, (keep_data s).1, Multiset.sum_replicate, nsmul_eq_mul] at hh
  change B = (N + 1) * C at hh
  rw [Nat.add_mul, Nat.one_mul] at hh
  omega

lemma donors_count {N C B : ℕ} (hC : 0 < C) (hB : B ≤ N * C) (s : State N C B) :
    (donors s.val).count C = s.val.count C := by
  have h := congrArg (Multiset.count C) (split_donors s)
  rw [count_cons_of_ne (minimum_lt hC hB s).ne', coe_count] at h
  exact h

lemma full_count_le {N C B : ℕ} (hC : 0 < C) (hB : B ≤ N*C) (s : State N C B) :
    s.val.count C ≤ B / C := by
  apply (Nat.le_div_iff_mul_le hC).mpr
  have h := sum_parts C (donors s.val)
  rw [donors_count hC hB s, donors_sum s] at h
  omega

lemma packed_sum {N C B : ℕ} : (packed N C B).sum = B := by
  rw [packed, sum_add, sum_cons, Multiset.sum_replicate, Multiset.sum_replicate]
  simp only [nsmul_eq_mul, Nat.cast_id, Nat.mul_zero, Nat.add_zero]
  simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div B C

lemma packed_card {N C B : ℕ} (hB : B ≤ N * C) :
    (packed N C B).card = N + 1 := by
  have h : B / C ≤ N := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hB)
  simp only [packed, card_add, card_replicate, card_cons]
  omega

lemma packed_count {N C B : ℕ} (hC : 0 < C) :
    (packed N C B).count C = B / C := by
  rw [packed, count_add, count_cons_of_ne (Nat.mod_lt B hC).ne', count_replicate_self,
    count_replicate, if_neg hC.ne, Nat.add_zero]

def packedState (N C B : ℕ) (hC : 0 < C) (hB : B ≤ N * C) : State N C B :=
  ⟨packed N C B, states_iff.mpr ⟨packed_card hB, by
    intro a ha
    simp only [packed, mem_add, mem_cons, mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩
    · exact le_rfl
    · exact (Nat.mod_lt B hC).le
    · exact Nat.zero_le _, packed_sum⟩⟩

def afterRetention {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) (ys : List ℕ)
    (hys : Retains (donors s.val) ys) (hy : ys.sum = B - C) : State N C B :=
  ⟨C ::ₘ (ys : Multiset ℕ), states_iff.mpr ⟨by
    rw [card_cons, coe_card, ← hys.length_eq, donors_length s],
    by
      intro a ha
      rcases mem_cons.mp ha with rfl | hrest
      · exact le_rfl
      · exact retains_le hys C (fun _ => donors_le s) a (mem_coe.mp hrest),
    by rw [sum_cons]; change C + ys.sum = B; omega⟩⟩

lemma after_weight_pos {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) (ys : List ℕ)
    (hys : Retains (donors s.val) ys) (hy : ys.sum = B - C) :
    0 < weight s (afterRetention hCB s ys hys hy) := by
  simp only [weight, afterRetention, mem_cons_self, if_true, erase_cons_head]
  exact ways_positive hys

lemma step_add_full {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hB : B ≤ N*C) (s : State N C B)
    (hf : s.val.count C < B / C) :
    ∃ t : State N C B, t.val.count C = s.val.count C + 1 ∧ 0 < weight s t := by
  let l := donors s.val
  have hc : l.count C = s.val.count C := donors_count hC hB s
  have hm := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hf)
  rw [Nat.succ_mul] at hm
  have hmc : s.val.count C * C + C ≤ B := hm.trans (Nat.div_mul_le_self B C)
  have hsp := sum_parts C l
  have hsum : l.sum = B - minimum s.val := donors_sum s
  let w := B - C - s.val.count C * C
  have hwl : w ≤ remainderCapacity C l := by
    dsimp [w]
    have hmin := minimum_le s
    rw [hc, hsum] at hsp
    omega
  obtain ⟨ys, hys, hcount, htotal⟩ := retain_full C l w (fun _ => donors_le s) hwl
  have hy : ys.sum = B - C := by
    rw [hc] at htotal
    dsimp [w] at htotal
    omega
  refine ⟨afterRetention hCB s ys hys hy, ?_, after_weight_pos hCB s ys hys hy⟩
  simp [afterRetention, coe_count, hcount, hc]

lemma step_to_packed {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hB : B ≤ N*C) (s : State N C B)
    (hf : s.val.count C = B / C) :
    0 < weight s (packedState N C B hC hB) := by
  let l := donors s.val
  have hc : l.count C = B / C := (donors_count hC hB s).trans hf
  have hn : 0 < l.count C := by rw [hc]; exact Nat.div_pos hCB hC
  obtain ⟨ys, hys, hret⟩ := retain_partial C (B % C) (Nat.mod_lt B hC).le l hn
  have heq : C ::ₘ (ys : Multiset ℕ) = packed N C B := by
    rw [hret, hc, show l.length = N from donors_length s, ← cons_add, ← replicate_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ B / C)]
    rfl
  have hy : ys.sum = B - C := by
    have hh := congrArg Multiset.sum heq
    rw [sum_cons, packed_sum] at hh
    change C + ys.sum = B at hh
    omega
  have ht : afterRetention hCB s ys hys hy = packedState N C B hC hB := Subtype.ext heq
  rw [← ht]
  exact after_weight_pos hCB s ys hys hy

section FiniteKernel

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma power_succ_left (K : V → V → ℝ) (n : ℕ) (x y : V) :
    power K (n + 1) x y = ∑ z, K x z * power K n z y := by
  simp only [power, Function.iterate_succ_apply', step]

lemma power_one (K : V → V → ℝ) (x y : V) : power K 1 x y = K x y := by
  simp [power, step, mul_ite]

lemma iter_eval (K : V → V → ℝ) (n : ℕ) (f : V → ℝ) (x : V) :
    (step K)^[n] f x = ∑ y, power K n x y * f y := by
  induction n generalizing x with
  | zero => simp [power, ite_mul]
  | succ n ih =>
    simp only [Function.iterate_succ_apply', step, ih, power_succ_left, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

lemma power_nonneg {K : V → V → ℝ} (hK : ∀ x, prob (K x)) (n : ℕ) (x y : V) :
    0 ≤ power K n x y := by
  induction n generalizing x with
  | zero => unfold power; simp only [Function.iterate_zero, id_eq]; split_ifs <;> norm_num
  | succ n ih =>
    rw [power_succ_left]
    exact Finset.sum_nonneg fun z _ => mul_nonneg ((hK x).1 z) (ih z)

lemma const_step {K : V → V → ℝ} (hK : ∀ x, prob (K x)) (r : ℝ) :
    step K (fun _ => r) = fun _ => r := by
  funext x
  simp only [step, ← Finset.sum_mul, (hK x).2, one_mul]

lemma prob_power {K : V → V → ℝ} (hK : ∀ x, prob (K x)) (n : ℕ) (x : V) :
    prob (power K n x) := by
  refine ⟨power_nonneg hK n x, ?_⟩
  have h := iter_eval K n (fun _ => 1) x
  have hc : (step K)^[n] (fun _ => 1) = fun _ => 1 :=
    Function.iterate_fixed (const_step hK 1) n
  simpa only [hc, mul_one] using h.symm

lemma power_succ_right (K : V → V → ℝ) (n : ℕ) (x y : V) :
    power K (n + 1) x y = ∑ z, power K n x z * K z y := by
  simp only [power, Function.iterate_succ_apply]
  rw [iter_eval]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  exact power_one K z y

lemma power_step_lower {K : V → V → ℝ} (hK : ∀ x, prob (K x)) (n : ℕ) (x y z : V) :
    K x y * power K n y z ≤ power K (n + 1) x z := by
  rw [power_succ_left]
  exact Finset.single_le_sum (fun w _ => mul_nonneg ((hK x).1 w) (power_nonneg hK n w z))
    (Finset.mem_univ y)

lemma mean_bounds {p f : V → ℝ} {l u : ℝ} (h : prob p)
    (hf : ∀ x, l ≤ f x ∧ f x ≤ u) :
    l ≤ ∑ x, p x * f x ∧ (∑ x, p x * f x) ≤ u := by
  have hl := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun x _ => mul_le_mul_of_nonneg_left (hf x).1 (h.1 x))
  have hu := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun x _ => mul_le_mul_of_nonneg_left (hf x).2 (h.1 x))
  exact ⟨by simpa only [← Finset.sum_mul, h.2, one_mul] using hl,
    by simpa only [← Finset.sum_mul, h.2, one_mul] using hu⟩

lemma iter_bounds {K : V → V → ℝ} (hK : ∀ x, prob (K x)) (f : V → ℝ) {l u : ℝ}
    (hf : ∀ x, l ≤ f x ∧ f x ≤ u) (n : ℕ) (x : V) :
    l ≤ (step K)^[n] f x ∧ (step K)^[n] f x ≤ u := by
  rw [iter_eval]
  exact mean_bounds (prob_power hK n x) hf

lemma stationary_mean {K : V → V → ℝ} {p : V → ℝ} (hp : stationary K p)
    (f : V → ℝ) (n : ℕ) :
    (∑ x, p x * (step K)^[n] f x) = ∑ x, p x * f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', step, Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [← mul_assoc, ← Finset.sum_mul, hp.2] using ih

lemma block_bounds {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {a : V} {d : ℕ} {α : ℝ} (hm : ∀ x, α ≤ power K d x a)
    {f : V → ℝ} {l u : ℝ} (hf : ∀ x, l ≤ f x ∧ f x ≤ u) (x : V) :
    α * f a + (1 - α) * l ≤ (step K)^[d] f x ∧
      (step K)^[d] f x ≤ α * f a + (1 - α) * u := by
  let delta := fun w : V => if w = a then α else 0
  let q := fun w : V => power K d x w - delta w
  have hq (w : V) : 0 ≤ q w := by
    dsimp [q, delta]
    split_ifs with h
    · subst w; exact sub_nonneg.mpr (hm x)
    · simpa using power_nonneg hK d x w
  have hsum : ∑ w, q w = 1 - α := by
    simp [q, Finset.sum_sub_distrib, (prob_power hK d x).2, delta]
  have heq : (∑ w, q w * f w) = (step K)^[d] f x - α * f a := by
    rw [iter_eval]
    simp [q, sub_mul, Finset.sum_sub_distrib, delta, ite_mul]
  have hlo := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun w _ => mul_le_mul_of_nonneg_left (hf w).1 (hq w))
  have hup := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun w _ => mul_le_mul_of_nonneg_left (hf w).2 (hq w))
  rw [← Finset.sum_mul, hsum, heq] at hlo
  rw [← Finset.sum_mul, hsum, heq] at hup
  exact ⟨by linarith, by linarith⟩

end FiniteKernel

lemma packed_power_bound {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hB : B ≤ N*C)
    (s : State N C B) :
    blockMass C B ≤ power kernel (B / C + 1) s (packedState N C B hC hB) := by
  let a := packedState N C B hC hB
  let η : ℝ := 1 / 2 ^ B
  have hη : 0 < η := by dsimp [η]; positivity
  have hK (x : State N C B) : prob (kernel x) := prob_kernel hCB x
  have hpath (t : ℕ) (x : State N C B) (hx : B / C ≤ x.val.count C + t) :
      η ^ (t + 1) ≤ power kernel (t + 1) x a := by
    induction t generalizing x with
    | zero =>
      have hh := full_count_le hC hB x
      have he : x.val.count C = B / C := by omega
      rw [Nat.zero_add, pow_one, power_one]
      exact kernel_lower hCB x a (step_to_packed hC hCB hB x he)
    | succ t ih =>
      have hnext : ∃ y : State N C B, 0 < weight x y ∧ B / C ≤ y.val.count C + t := by
        rcases lt_or_eq_of_le (full_count_le hC hB x) with hlt | he
        · obtain ⟨y, hy, hw⟩ := step_add_full hC hCB hB x hlt
          exact ⟨y, hw, by omega⟩
        · exact ⟨a, step_to_packed hC hCB hB x he,
            by have hh := packed_count (N := N) (B := B) hC
               change B / C ≤ (packed N C B).count C + t
               omega⟩
      obtain ⟨y, hw, hy⟩ := hnext
      rw [pow_succ']
      calc
        _ ≤ kernel x y * power kernel (t + 1) y a :=
          mul_le_mul (kernel_lower hCB x y hw) (ih y hy) (pow_nonneg hη.le _) ((hK x).1 y)
        _ ≤ _ := power_step_lower hK _ x y a
  exact hpath (B / C) s (by omega)


section Mixing

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def low (a : V) (f : V → ℝ) : ℝ := by
  classical
  exact (Finset.univ.image f).min' ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩

noncomputable def high (a : V) (f : V → ℝ) : ℝ := by
  classical
  exact (Finset.univ.image f).max' ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩

noncomputable def spread (a : V) (f : V → ℝ) : ℝ := high a f - low a f

lemma value_bounds (a : V) (f : V → ℝ) (x : V) : low a f ≤ f x ∧ f x ≤ high a f := by
  classical
  have hx := Finset.mem_image_of_mem f (Finset.mem_univ x)
  exact ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩

lemma range_bounds (a : V) (f : V → ℝ) {l u : ℝ} (h : ∀ x, l ≤ f x ∧ f x ≤ u) :
    l ≤ low a f ∧ high a f ≤ u := by
  classical
  refine ⟨(Finset.le_min' _ _ _ ?_), (Finset.max'_le _ _ _ ?_)⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact (h y).1
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact (h y).2

lemma spread_block {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {a : V} {d : ℕ} {α : ℝ} (hm : ∀ x, α ≤ power K d x a)
    (f : V → ℝ) :
    spread a ((step K)^[d] f) ≤ (1 - α) * spread a f := by
  have hb := range_bounds a ((step K)^[d] f) (block_bounds hK hm (value_bounds a f))
  unfold spread
  nlinarith only [hb.1, hb.2]

lemma spread_blocks {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {a : V} {d : ℕ} {α : ℝ} (hα1 : α ≤ 1)
    (hm : ∀ x, α ≤ power K d x a) (f : V → ℝ) (t : ℕ) :
    spread a ((step K)^[d * t] f) ≤ (1 - α) ^ t * spread a f := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, add_comm (d * t) d, Function.iterate_add_apply, pow_succ']
    exact (spread_block hK hm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα1))

lemma later_bounds {K : V → V → ℝ} (hK : ∀ x, prob (K x)) (a : V) (f : V → ℝ)
    {m n : ℕ} (hmn : m ≤ n) (x : V) :
    low a ((step K)^[m] f) ≤ (step K)^[n] f x ∧
      (step K)^[n] f x ≤ high a ((step K)^[m] f) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm m r, Function.iterate_add_apply]
  exact iter_bounds hK _ (value_bounds a _) r x

lemma tail_distance {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {a : V} {d : ℕ} {α : ℝ} (hα1 : α ≤ 1) (hm : ∀ x, α ≤ power K d x a)
    (f : V → ℝ) {t m n : ℕ} (hm' : d * t ≤ m) (hn' : d * t ≤ n) (x y : V) :
    dist ((step K)^[m] f x) ((step K)^[n] f y) ≤ (1 - α) ^ t * spread a f := by
  have hx := later_bounds hK a f hm' x
  have hy := later_bounds hK a f hn' y
  rw [Real.dist_eq]
  refine le_trans ?_ (spread_blocks hK hα1 hm f t)
  exact abs_le.mpr ⟨by unfold spread; linarith [hx.1, hy.2],
    by unfold spread; linarith [hx.2, hy.1]⟩

lemma common_limit {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {a : V} {d : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hm : ∀ x, α ≤ power K d x a)
    (f : V → ℝ) : ∃ l : ℝ, ∀ x, Tendsto (fun n : ℕ => (step K)^[n] f x) atTop (𝓝 l) := by
  have hlim : Tendsto (fun t : ℕ => (1 - α) ^ t * spread a f) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hα1) (by linarith : 1 - α < 1)).mul_const
        (spread a f)
  have hsmall {ε : ℝ} (he : 0 < ε) : ∃ t : ℕ, (1 - α) ^ t * spread a f < ε :=
    (hlim.eventually (gt_mem_nhds he)).exists
  have hc : CauchySeq (fun n : ℕ => (step K)^[n] f a) := by
    refine Metric.cauchySeq_iff.mpr (fun ε he => ?_)
    obtain ⟨t, ht⟩ := hsmall he
    exact ⟨d * t, fun m hmt n hnt =>
      (tail_distance hK hα1 hm f hmt hnt a a).trans_lt ht⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, fun x => Metric.tendsto_atTop.mpr (fun ε he => ?_)⟩
  obtain ⟨t, ht⟩ := hsmall (half_pos he)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl (ε / 2) (half_pos he)
  refine ⟨max (d * t) N, fun n hn => ?_⟩
  have hnt : d * t ≤ n := (le_max_left _ _).trans hn
  have hnx := (tail_distance hK hα1 hm f hnt hnt x a).trans_lt ht
  have hna := hN n ((le_max_right _ _).trans hn)
  have htri := dist_triangle ((step K)^[n] f x) ((step K)^[n] f a) l
  linarith

lemma iter_limit_of_rows {K : V → V → ℝ} {p : V → ℝ}
    (hp : ∀ x y, Tendsto (fun n : ℕ => power K n x y) atTop (𝓝 (p y)))
    (f : V → ℝ) (x : V) :
    Tendsto (fun n : ℕ => (step K)^[n] f x) atTop (𝓝 (∑ y, p y * f y)) := by
  simp_rw [iter_eval]
  exact tendsto_finsetSum Finset.univ (fun y _ => (hp x y).mul_const (f y))

lemma stationary_of_rows {K : V → V → ℝ} {p : V → ℝ} (a : V)
    (hK : ∀ x, prob (K x))
    (hp : ∀ x y, Tendsto (fun n : ℕ => power K n x y) atTop (𝓝 (p y))) :
    stationary K p := by
  refine ⟨⟨fun y => ge_of_tendsto' (hp a y) (fun n => power_nonneg hK n a y), ?_⟩, ?_⟩
  · have ht := tendsto_finsetSum Finset.univ (fun y _ => hp a y)
    have h : (fun n : ℕ => ∑ y, power K n a y) = fun _ => 1 :=
      funext fun n => (prob_power hK n a).2
    rw [h] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht |>.symm
  · intro y
    have ht := tendsto_finsetSum Finset.univ (fun z _ => (hp a z).mul_const (K z y))
    have hu := (hp a y).comp (tendsto_add_atTop_nat 1)
    have hv : Tendsto (fun n : ℕ => power K (n + 1) a y) atTop (𝓝 (p y)) := hu
    simp only [power_succ_right] at hv
    exact tendsto_nhds_unique ht hv

lemma stationary_unique {K : V → V → ℝ} {p : V → ℝ}
    (hp : ∀ x y, Tendsto (fun n : ℕ => power K n x y) atTop (𝓝 (p y)))
    {q : V → ℝ} (hq : stationary K q) : q = p := by
  funext y
  let f := fun z : V => if z = y then (1 : ℝ) else 0
  have ht := tendsto_finsetSum Finset.univ (fun x _ => (hp x y).const_mul (q x))
  change Tendsto (fun n : ℕ => ∑ x, q x * (step K)^[n] f x) atTop (𝓝 (∑ x, q x * p y)) at ht
  have h : (fun n : ℕ => ∑ x, q x * (step K)^[n] f x) = fun _ => ∑ x, q x * f x :=
    funext (stationary_mean hq f)
  rw [h, ← Finset.sum_mul, hq.1.2, one_mul] at ht
  have he := tendsto_nhds_unique tendsto_const_nhds ht
  simpa [f, mul_ite] using he

lemma stationary_error {K : V → V → ℝ} {p : V → ℝ} (hK : ∀ x, prob (K x))
    {a : V} {d : ℕ} {α C : ℝ} (hα1 : α ≤ 1) (hm : ∀ x, α ≤ power K d x a)
    (hp : stationary K p) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ C) (x : V) (t r : ℕ) :
    |(step K)^[(d * t) + r] f x - ∑ z, p z * f z| ≤ (1 - α) ^ t * C := by
  have hx := later_bounds hK a f (Nat.le_add_right (d * t) r) x
  have hy := mean_bounds hp.1 (value_bounds a ((step K)^[d * t] f))
  rw [stationary_mean hp f] at hy
  have hspread : spread a f ≤ C := by
    have h := range_bounds a f hf
    unfold spread
    linarith [h.1, h.2]
  calc
    _ ≤ spread a ((step K)^[d * t] f) :=
      abs_le.mpr ⟨by unfold spread; linarith [hx.1, hy.2],
        by unfold spread; linarith [hx.2, hy.1]⟩
    _ ≤ (1 - α) ^ t * spread a f := spread_blocks hK hα1 hm f t
    _ ≤ _ := mul_le_mul_of_nonneg_left hspread (pow_nonneg (sub_nonneg.mpr hα1) _)

end Mixing

lemma stationary_urn {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hB : B ≤ N*C) :
    ∃ p : State N C B → ℝ, stationary kernel p ∧
      (∀ q, stationary kernel q → q=p) ∧
      (∀ (s : State N C B) (t r : ℕ),
        |(step kernel)^[(B/C+1)*t+r] (fun z => (minimum z.val : ℝ)) s -
          ∑ z, p z * minimum z.val| ≤ (1-blockMass C B)^t*C) ∧
      (∀ s : State N C B, Tendsto
        (fun j : ℕ => (step kernel)^[j] (fun z => (minimum z.val : ℝ)) s)
        atTop (𝓝 (∑ z, p z * minimum z.val))) ∧
      (∀ (h : ℕ) (L U : ℝ),
        (∀ s : State N C B, C ∈ s.val →
          L ≤ (step kernel)^[h] (fun z => (minimum z.val : ℝ)) s ∧
          (step kernel)^[h] (fun z => (minimum z.val : ℝ)) s ≤ U) →
        L ≤ ∑ z, p z * minimum z.val ∧ (∑ z, p z * minimum z.val) ≤ U) := by
  let a := packedState N C B hC hB
  let W := State N C B
  let f : W → ℝ := fun z => minimum z.val
  have hK (x : W) : prob (kernel x) := prob_kernel hCB x
  have hα : 0 < blockMass C B := by unfold blockMass; positivity
  have hα1 : blockMass C B ≤ 1 := by
    unfold blockMass
    have h2 : (1 : ℝ) ≤ 2 ^ B := one_le_pow₀ (by norm_num)
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ h2 (by positivity))
  have hm : ∀ x : W, blockMass C B ≤ power kernel (B / C + 1) x a := packed_power_bound hC hCB hB
  have lims (y : W) :
      ∃ p : ℝ, ∀ x : W, Tendsto (fun n : ℕ => power kernel n x y) atTop (𝓝 p) :=
    common_limit hK hα hα1 hm (fun z => if z = y then 1 else 0)
  choose p hp using lims
  have hs := stationary_of_rows a hK (fun x y => hp y x)
  refine ⟨p, hs, fun q hq => stationary_unique (fun x y => hp y x) hq, ?_, ?_, ?_⟩
  · intro s t r
    apply stationary_error hK hα1 hm hs
    exact fun z => ⟨by positivity, by exact_mod_cast minimum_le z⟩
  · intro s
    exact iter_limit_of_rows (fun x y => hp y x) f s
  · intro h L U hLU
    have hzero (s : W) (hC' : C ∉ s.val) : p s = 0 := by
      rw [← hs.2 s]
      simp [kernel, weight, hC']
    let g := (step kernel)^[h] f
    have hl (x : W) : p x * L ≤ p x * g x := by
      by_cases hx : C ∈ x.val
      · exact mul_le_mul_of_nonneg_left (hLU x hx).1 (hs.1.1 x)
      · simp [hzero x hx]
    have hu (x : W) : p x * g x ≤ p x * U := by
      by_cases hx : C ∈ x.val
      · exact mul_le_mul_of_nonneg_left (hLU x hx).2 (hs.1.1 x)
      · simp [hzero x hx]
    have hh₁ := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hl x)
    have hh₂ := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hu x)
    dsimp [g] at hh₁ hh₂
    rw [← Finset.sum_mul, hs.1.2, one_mul, stationary_mean hs f] at hh₁ hh₂
    exact ⟨hh₁, hh₂⟩

end OMA.X_mo_178694

theorem OMA.solution : type_of% @OMA.S_mo_178694.main := by
  open OMA.X_mo_178694 OMA.S_mo_178694 in
  refine ⟨kernel_small, fun N C B hC hCB hB => ?_⟩
  exact ⟨fun s => ⟨total_choose hCB s, prob_kernel hCB s⟩,
    ⟨packedState N C B hC hB, rfl, packed_power_bound hC hCB hB⟩, stationary_urn hC hCB hB⟩
