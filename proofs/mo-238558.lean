import OMAStatements.S_mo_238558
import Mathlib

/-!
Proof of MathOverflow 238558: every element of `sums l` is the sum of some sublist of `l`
and vice versa, and the number of distinct sublist sums is at most `l.sum + 1`.
-/

open OMA.S_mo_238558

private lemma sublist_sum_le {t l : List ℕ} (h : t.Sublist l) : t.sum ≤ l.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

private lemma mem_sums_iff :
    ∀ (l : List ℕ) (n : ℕ), n ∈ sums l ↔ ∃ t : List ℕ, t.Sublist l ∧ t.sum = n
  | [], n => by
    simp only [sums, Finset.mem_singleton, List.sublist_nil]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨t, rfl, rfl⟩
      rfl
  | a :: l, n => by
    simp only [sums, Finset.mem_union, Finset.mem_image, mem_sums_iff l]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨m, ⟨t, ht, rfl⟩, rfl⟩)
      · exact ⟨t, ht.cons a, rfl⟩
      · exact ⟨a :: t, ht.cons_cons a, by simp⟩
    · rintro ⟨t, ht, rfl⟩
      cases ht with
      | cons _ ht' => exact Or.inl ⟨t, ht', rfl⟩
      | cons_cons _ ht' => exact Or.inr ⟨_, ⟨_, ht', rfl⟩, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_238558.main := by
  intro l
  refine ⟨mem_sums_iff l, ?_⟩
  have hsub : sums l ⊆ Finset.range (l.sum + 1) := by
    intro n hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    obtain ⟨t, ht, rfl⟩ := (mem_sums_iff l n).mp hn
    exact sublist_sum_le ht
  calc
    (sums l).card ≤ (Finset.range (l.sum + 1)).card := Finset.card_le_card hsub
    _ = l.sum + 1 := Finset.card_range _
