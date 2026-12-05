import OMAStatements.S_arxiv_2211_01586
import Mathlib

open OMA.S_arxiv_2211_01586

namespace OMA.P_arxiv_2211_01586

/-- column height -/
def col {n : ℕ} (la : Nat.Partition n) (x : ℕ) : ℕ :=
  Multiset.card (la.parts.filter (fun k => x < k))

lemma mem_diagram {n : ℕ} (la : Nat.Partition n) (s : ℕ × ℕ) :
    s ∈ diagram la ↔ s.2 < col la s.1 := Iff.rfl

lemma col_anti {n : ℕ} (la : Nat.Partition n) {x x' : ℕ} (h : x ≤ x') :
    col la x' ≤ col la x := by
  unfold col
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro k hk
  omega

lemma card_filter_le (s : Multiset ℕ) (x : ℕ) :
    Multiset.card (s.filter (fun k => x ≤ k)) =
      Multiset.card (s.filter (fun k => x < k)) + s.count x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons, Multiset.count_cons]
    by_cases h1 : x = a
    · subst h1; simp [ih]; omega
    · by_cases h2 : x < a
      · simp [h2, le_of_lt h2, ih, h1]; omega
      · have h3 : ¬ x ≤ a := by omega
        simp [h2, h3, ih, h1]

lemma col_lt_iff {n : ℕ} (la : Nat.Partition n) (x : ℕ) :
    col la (x + 1) < col la x ↔ x + 1 ∈ la.parts := by
  have h := card_filter_le la.parts (x + 1)
  have e : la.parts.filter (fun k => x + 1 ≤ k) = la.parts.filter (fun k => x < k) := by
    apply Multiset.filter_congr; intro k _; omega
  rw [e] at h
  unfold col
  rw [h, ← Multiset.count_pos]
  omega

lemma diagram_lower {n : ℕ} (la : Nat.Partition n) : IsLowerSet (diagram la) := by
  intro a b hba ha
  rw [mem_diagram] at *
  exact lt_of_le_of_lt hba.2 (lt_of_lt_of_le ha (col_anti la hba.1))

lemma mem_addable {n : ℕ} (la : Nat.Partition n) (x y : ℕ) :
    (x, y) ∈ addable la ↔ y = col la x ∧ (x = 0 ∨ x ∈ la.parts) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [mem_diagram] at h1
    simp only at h1
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos y with hy | hy
      · omega
      · have := h2 (a := (x, y)) (b := (x, y - 1)) ⟨le_rfl, Nat.sub_le _ _⟩ (Set.mem_insert _ _)
        rcases this with h | h
        · simp at h; omega
        · rw [mem_diagram] at h; simp only at h; omega
    · rcases Nat.eq_zero_or_pos x with hx | hx
      · left; exact hx
      · right
        have := h2 (a := (x, y)) (b := (x - 1, y)) ⟨Nat.sub_le _ _, le_rfl⟩ (Set.mem_insert _ _)
        rcases this with h | h
        · simp at h; omega
        · rw [mem_diagram] at h; simp only at h
          obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
          rw [← col_lt_iff]
          simp at h
          omega
  · rintro ⟨hy, hx⟩
    refine ⟨?_, ?_⟩
    · rw [mem_diagram]; simp only; omega
    · intro a b hba ha
      rcases ha with ha | ha
      · subst ha
        obtain ⟨b1, b2⟩ := b
        obtain ⟨h1, h2⟩ := hba
        simp only at h1 h2
        by_cases hb : (b1, b2) = (x, y)
        · rw [hb]; exact Set.mem_insert _ _
        · right
          rw [mem_diagram]; simp only
          rcases Nat.lt_or_ge b2 y with h3 | h3
          · exact lt_of_lt_of_le (hy ▸ h3) (col_anti la h1)
          · have hb2 : b2 = y := le_antisymm h2 h3
            have hb1 : b1 < x := by
              rcases Nat.lt_or_ge b1 x with h | h
              · exact h
              · exfalso; apply hb; rw [le_antisymm h1 h, hb2]
            rcases hx with hx | hx
            · omega
            · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
              have := (col_lt_iff la x').2 hx
              have := col_anti la (show b1 ≤ x' by omega)
              omega
      · right; exact diagram_lower la hba ha


lemma mem_removable {n : ℕ} (la : Nat.Partition n) (x y : ℕ) :
    (x, y) ∈ removable la ↔ x + 1 ∈ la.parts ∧ y + 1 = col la x := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [mem_diagram] at h1
    simp only at h1
    have hA : (x, y + 1) ∉ diagram la := by
      intro h
      have := h2 (a := (x, y + 1)) (b := (x, y)) ⟨le_rfl, Nat.le_succ _⟩ ⟨h, by simp⟩
      simp at this
    have hB : (x + 1, y) ∉ diagram la := by
      intro h
      have := h2 (a := (x + 1, y)) (b := (x, y)) ⟨Nat.le_succ _, le_rfl⟩ ⟨h, by simp⟩
      simp at this
    rw [mem_diagram] at hA hB
    simp only at hA hB
    refine ⟨(col_lt_iff la x).1 (by omega), by omega⟩
  · rintro ⟨hx, hy⟩
    have hc := (col_lt_iff la x).2 hx
    refine ⟨?_, ?_⟩
    · rw [mem_diagram]; simp only; omega
    · intro a b hba ha
      obtain ⟨ha1, ha2⟩ := ha
      refine ⟨diagram_lower la hba ha1, ?_⟩
      intro hb
      simp only [Set.mem_singleton_iff] at hb ha2
      subst hb
      obtain ⟨a1, a2⟩ := a
      obtain ⟨h1, h2⟩ := hba
      simp only at h1 h2
      rw [mem_diagram] at ha1
      simp only at ha1
      rcases Nat.lt_or_ge y a2 with h3 | h3
      · have := col_anti la h1
        omega
      · have ha2' : a2 = y := le_antisymm h3 h2
        have ha1' : x < a1 := by
          rcases Nat.lt_or_ge x a1 with h | h
          · exact h
          · exfalso; apply ha2; rw [le_antisymm h h1, ha2']
        have := col_anti la (show x + 1 ≤ a1 by omega)
        omega

lemma addable_eq {n : ℕ} (la : Nat.Partition n) :
    addable la = ↑((insert 0 la.parts.toFinset).image (fun x => (x, col la x))) := by
  ext ⟨x, y⟩
  rw [mem_addable]
  simp only [Finset.coe_image, Finset.mem_coe, Set.mem_image, Finset.mem_insert,
    Multiset.mem_toFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hx⟩
    exact ⟨x, hx, rfl, hy.symm⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    exact ⟨rfl, hk⟩

lemma ncard_addable {n : ℕ} (la : Nat.Partition n) :
    (addable la).ncard = la.parts.toFinset.card + 1 := by
  rw [addable_eq, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · rw [Finset.card_insert_of_notMem]
    intro h
    rw [Multiset.mem_toFinset] at h
    exact (lt_irrefl 0) (la.parts_pos h)
  · intro a b h
    simp only [Prod.mk.injEq] at h
    exact h.1

lemma removable_eq {n : ℕ} (la : Nat.Partition n) :
    removable la = ↑(la.parts.toFinset.image (fun k => (k - 1, col la (k - 1) - 1))) := by
  ext ⟨x, y⟩
  rw [mem_removable]
  simp only [Finset.coe_image, Finset.mem_coe, Set.mem_image, Multiset.mem_toFinset,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨x + 1, hx, by omega, ?_⟩
    simp only [Nat.add_sub_cancel]
    omega
  · rintro ⟨k, hk, h1, h2⟩
    have hk' : k ∈ la.parts := hk
    have hpos := la.parts_pos hk'
    obtain ⟨x', rfl⟩ : ∃ x', k = x' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1 h2
    subst h1
    have hc := (col_lt_iff la x').2 hk'
    exact ⟨hk', by omega⟩

lemma ncard_removable {n : ℕ} (la : Nat.Partition n) :
    (removable la).ncard = la.parts.toFinset.card := by
  rw [removable_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro a ha b hb h
  simp only [Finset.mem_coe, Multiset.mem_toFinset] at ha hb
  have := la.parts_pos ha
  have := la.parts_pos hb
  simp only [Prod.mk.injEq] at h
  omega

lemma card_with_part (n k : ℕ) :
    (Finset.univ.filter (fun la : Nat.Partition n => k ∈ la.parts)).card =
      if k = 0 ∨ n < k then 0 else Fintype.card (Nat.Partition (n - k)) := by
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro la _ hk
    rcases h with h | h
    · subst h; exact (lt_irrefl 0) (la.parts_pos hk)
    · have := la.le_of_mem_parts hk; omega
  · push Not at h
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Nat.Partition.partitionWithPartEquiv (by omega) h.2)

lemma sum_distinct (n : ℕ) :
    ∑ la : Nat.Partition n, la.parts.toFinset.card =
      ∑ l ∈ Finset.range n, Fintype.card (Nat.Partition l) := by
  have h1 : ∀ la : Nat.Partition n, la.parts.toFinset.card =
      ∑ k ∈ Finset.range (n + 1), if k ∈ la.parts then 1 else 0 := by
    intro la
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext k
    simp only [Multiset.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hk; exact ⟨Nat.lt_succ_of_le (la.le_of_mem_parts hk), hk⟩
    · intro hk; exact hk.2
  rw [Finset.sum_congr rfl (fun la _ => h1 la), Finset.sum_comm]
  have h2 : ∀ k ∈ Finset.range (n + 1),
      (∑ la : Nat.Partition n, if k ∈ la.parts then 1 else 0) =
        if k = 0 ∨ n < k then 0 else Fintype.card (Nat.Partition (n - k)) := by
    intro k _
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    exact card_with_part n k
  rw [Finset.sum_congr rfl h2, Finset.sum_range_succ']
  simp only [true_or, if_true, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [if_neg (by omega), show n - (n - 1 - j + 1) = j by omega]

end OMA.P_arxiv_2211_01586

open OMA.P_arxiv_2211_01586 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_01586.main := by
  intro n
  have hA : ∑ la : Nat.Partition n, (addable la).ncard =
      ∑ l ∈ Finset.range (n + 1), Fintype.card (Nat.Partition l) := by
    simp only [ncard_addable]
    rw [Finset.sum_add_distrib, sum_distinct, Finset.sum_range_succ]
    simp
  have hR : ∑ nu : Nat.Partition (n + 1), (removable nu).ncard =
      ∑ l ∈ Finset.range (n + 1), Fintype.card (Nat.Partition l) := by
    simp only [ncard_removable]
    exact sum_distinct (n + 1)
  exact ⟨hA.symm, hA.trans hR.symm⟩

