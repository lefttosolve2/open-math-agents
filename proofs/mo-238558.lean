import OMAStatements.S_mo_238558
import Mathlib

open OMA.S_mo_238558

theorem OMA.solution : type_of% @OMA.S_mo_238558.main := by
  intro l
  induction l with
  | nil =>
    constructor
    · intro n
      simpa [sums] using (eq_comm : n = 0 ↔ 0 = n)
    · simp [sums]
  | cons a l ih =>
    obtain ⟨ihmem, ihcard⟩ := ih
    have hmem (n : ℕ) :
        n ∈ sums (a :: l) ↔
        ∃ t : List ℕ, t.Sublist (a :: l) ∧ t.sum = n := by
      constructor
      · intro hn
        change n ∈ sums l ∪ (sums l).image (a + ·) at hn
        rcases Finset.mem_union.mp hn with hleft | hright
        · obtain ⟨t, ht, hsum⟩ := (ihmem n).mp hleft
          exact ⟨t, ht.cons a, hsum⟩
        · obtain ⟨u, hu, hsum⟩ := Finset.mem_image.mp hright
          obtain ⟨t, ht, hu'⟩ := (ihmem u).mp hu
          refine ⟨a :: t, ht.cons_cons a, ?_⟩
          simp only [List.sum_cons, hu', hsum]
      · rintro ⟨t, ht, rfl⟩
        rcases List.sublist_cons_iff.mp ht with ht | ⟨r, rfl, hr⟩
        · exact Finset.mem_union.mpr (Or.inl ((ihmem _).mpr ⟨t, ht, rfl⟩))
        · apply Finset.mem_union.mpr
          right
          apply Finset.mem_image.mpr
          exact ⟨r.sum, (ihmem _).mpr ⟨r, hr, rfl⟩, by simp⟩
    constructor
    · exact hmem
    · have hsub : sums (a :: l) ⊆ Finset.Icc 0 (a :: l).sum := by
        intro n hn
        obtain ⟨t, ht, rfl⟩ := (hmem n).mp hn
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht.sum_le_sum (by simp)⟩
      exact (Finset.card_le_card hsub).trans (by simp)
