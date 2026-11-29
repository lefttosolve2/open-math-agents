import OMAStatements.S_mo_238558
import Mathlib

namespace OMA.S_mo_238558

theorem mem_aux : ∀ l : List ℕ, ∀ n : ℕ, n ∈ sums l ↔ ∃ t : List ℕ, t.Sublist l ∧ t.sum = n := by
  intro l
  induction l with
  | nil =>
    intro n
    simp only [sums, Finset.mem_singleton]
    constructor
    · intro h; exact ⟨[], List.Sublist.slnil, by simp [h]⟩
    · rintro ⟨t, ht, h⟩
      rw [List.sublist_nil.1 ht] at h
      simpa using h.symm
  | cons a l ih =>
    intro n
    simp only [sums, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨t, ht, h⟩ | ⟨m, ⟨t, ht, h⟩, rfl⟩)
      · exact ⟨t, ht.cons a, h⟩
      · exact ⟨a :: t, ht.cons_cons a, by simp [h]⟩
    · rintro ⟨t, ht, h⟩
      rcases List.sublist_cons_iff.1 ht with h1 | ⟨r, rfl, h2⟩
      · exact Or.inl ⟨t, h1, h⟩
      · exact Or.inr ⟨r.sum, ⟨r, h2, rfl⟩, by simpa using h⟩

end OMA.S_mo_238558

theorem OMA.solution : type_of% @OMA.S_mo_238558.main := by
  intro l
  refine ⟨OMA.S_mo_238558.mem_aux l, ?_⟩
  have hsub : OMA.S_mo_238558.sums l ⊆ Finset.range (l.sum + 1) := by
    intro n hn
    obtain ⟨t, ht, h⟩ := (OMA.S_mo_238558.mem_aux l n).1 hn
    rw [Finset.mem_range]
    have := ht.sum_le_sum (fun _ _ => Nat.zero_le _)
    omega
  simpa using Finset.card_le_card hsub
