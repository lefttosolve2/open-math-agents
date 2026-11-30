-- Adapted from lefttosolve2/open-math-agents#71410 (Apache-2.0); modified.
import OMAStatements.S_mo_238558
import Mathlib

open OMA.S_mo_238558

private theorem table_spec (l : List ℕ) (n : ℕ) :
    n ∈ sums l ↔ ∃ t : List ℕ, t.Sublist l ∧ t.sum = n := by
  induction l generalizing n with
  | nil => simp [sums, eq_comm]
  | cons a l ih =>
    simp only [sums, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hn | ⟨b, hb, rfl⟩)
      · obtain ⟨t, ht, hs⟩ := (ih n).mp hn
        exact ⟨t, ht.cons a, hs⟩
      · obtain ⟨t, ht, rfl⟩ := (ih b).mp hb
        exact ⟨a :: t, ht.cons_cons a, by simp⟩
    · rintro ⟨t, ht, rfl⟩
      rcases List.sublist_cons_iff.mp ht with h | ⟨r, rfl, hr⟩
      · exact Or.inl ((ih _).mpr ⟨_, h, rfl⟩)
      · exact Or.inr ⟨r.sum, (ih _).mpr ⟨r, hr, rfl⟩, by simp⟩

private theorem sublist_sum_le {s l : List ℕ} (h : s.Sublist l) :
    s.sum ≤ l.sum := by
  induction h with
  | slnil => rfl
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simpa using ih

theorem OMA.solution : type_of% @OMA.S_mo_238558.main := by
  intro l
  refine ⟨table_spec l, ?_⟩
  rw [← Finset.card_range (l.sum + 1)]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨s, hs, rfl⟩ := (table_spec l n).mp hn
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (sublist_sum_le hs))
