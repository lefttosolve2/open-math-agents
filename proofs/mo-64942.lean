import OMAStatements.S_mo_64942
import Mathlib

open OMA.S_mo_64942

lemma OMA.rank_lt {n : ℕ} (a : Axis n → ℝ) (i j : Axis n) :
    (Finset.univ.filter fun k => a k < a i).card < (Finset.univ.filter fun k => a k < a j).card
      ↔ a i < a j := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hs : (Finset.univ.filter fun k => a k < a j) ⊆ (Finset.univ.filter fun k => a k < a i) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk hc
    exact absurd (Finset.card_le_card hs) (not_le.mpr h)
  · intro h
    apply Finset.card_lt_card
    have hs : (Finset.univ.filter fun k => a k < a i) ⊆ (Finset.univ.filter fun k => a k < a j) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_trans hk h
    rw [Finset.ssubset_iff_of_subset hs]
    exact ⟨i, by simp [h], by simp⟩

lemma OMA.rank_model {n : ℕ} (a : Axis n → ℝ) : ∃ b : Axis n → Axis n, table b = table a := by
  refine ⟨fun i => ⟨(Finset.univ.filter fun k => a k < a i).card, ?_⟩, ?_⟩
  · have h : (Finset.univ.filter fun k => a k < a i) ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ _, lt_irrefl _⟩
    exact lt_of_lt_of_eq (Finset.card_lt_card h) (by simp)
  · funext i j
    simp only [table]
    rw [decide_eq_decide, Fin.lt_def]
    exact OMA.rank_lt a i j

lemma OMA.real_model {n : ℕ} (b : Axis n → Axis n) (h : b low < b high) :
    ∃ a : Axis n → ℝ, a low = 0 ∧ a high = 1 ∧ table a = table b := by
  have hpos : (0:ℝ) < ((b high).val : ℝ) - ((b low).val : ℝ) := by
    have : ((b low).val : ℝ) < ((b high).val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp h)
    linarith
  refine ⟨fun i => (((b i).val : ℝ) - ((b low).val : ℝ)) / (((b high).val : ℝ) - ((b low).val : ℝ)),
    by simp, div_self hpos.ne', ?_⟩
  funext i j
  simp only [table]
  rw [decide_eq_decide, div_lt_div_iff_of_pos_right hpos, sub_lt_sub_iff_right, Nat.cast_lt,
    Fin.lt_def]

theorem OMA.solution : type_of% @OMA.S_mo_64942.main := by
  intro n g
  constructor
  · intro p hv hm
    obtain ⟨b1, hb1⟩ := OMA.rank_model p.1
    obtain ⟨b2, hb2⟩ := OMA.rank_model p.2.1
    refine ⟨(b1, b2, p.2.2), ?_, hb1, hb2, rfl⟩
    have hh : Valid (table b1) (table b2) p.2.2 ∧ (matchesGraph g (table b1) (table b2) = true) := by
      rw [hb1, hb2]; exact ⟨hv, hm⟩
    unfold enumerate
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
  · intro q hq
    unfold enumerate at hq
    obtain ⟨hv, hm⟩ := (Finset.mem_filter.mp hq).2
    have h1 : q.1 low < q.1 high := of_decide_eq_true hv.1
    have h2 : q.2.1 low < q.2.1 high := of_decide_eq_true hv.2.1
    obtain ⟨a1, ha1, ha1', ht1⟩ := OMA.real_model q.1 h1
    obtain ⟨a2, ha2, ha2', ht2⟩ := OMA.real_model q.2.1 h2
    refine ⟨(a1, a2, q.2.2), ha1, ha1', ha2, ha2', ?_, ?_, ht1, ht2, rfl⟩
    · show Valid (table a1) (table a2) q.2.2
      rw [ht1, ht2]; exact hv
    · show matchesGraph g (table a1) (table a2) = true
      rw [ht1, ht2]; exact hm
