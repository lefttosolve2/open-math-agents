import OMAStatements.S_mo_238558
import Mathlib

namespace OMA.Mo238558

private lemma mem_sums (l : List ℕ) (n : ℕ) :
    n ∈ OMA.S_mo_238558.sums l ↔
      ∃ t : List ℕ, t.Sublist l ∧ t.sum = n := by
  induction l generalizing n with
  | nil =>
      simp [OMA.S_mo_238558.sums, eq_comm]
  | cons a l ih =>
      change n ∈ OMA.S_mo_238558.sums l ∪
        (OMA.S_mo_238558.sums l).image (a + ·) ↔ _
      rw [Finset.mem_union]
      constructor
      · intro h
        rcases h with h | h
        · rcases (ih n).mp h with ⟨t, ht, he⟩
          exact ⟨t, List.Sublist.cons a ht, he⟩
        · rcases Finset.mem_image.mp h with ⟨k, hk, hkn⟩
          rcases (ih k).mp hk with ⟨t, ht, he⟩
          refine ⟨a :: t, List.Sublist.cons₂ a ht, ?_⟩
          simp only [List.sum_cons, he]
          exact hkn
      · rintro ⟨t, ht, he⟩
        rcases List.sublist_cons_iff.mp ht with ht | ⟨r, rfl, hr⟩
        · left
          exact (ih n).mpr ⟨t, ht, he⟩
        · right
          apply Finset.mem_image.mpr
          refine ⟨r.sum, (ih r.sum).mpr ⟨r, hr, rfl⟩, ?_⟩
          simpa only [List.sum_cons] using he

private lemma mem_le_sum (l : List ℕ) :
    ∀ n ∈ OMA.S_mo_238558.sums l, n ≤ l.sum := by
  induction l with
  | nil =>
      intro n hn
      simp [OMA.S_mo_238558.sums] at hn
      simp [hn]
  | cons a l ih =>
      intro n hn
      change n ∈ OMA.S_mo_238558.sums l ∪
        (OMA.S_mo_238558.sums l).image (a + ·) at hn
      rcases Finset.mem_union.mp hn with hn | hn
      · have h := ih n hn
        simpa only [List.sum_cons] using (Nat.le_add_left_of_le h)
      · rcases Finset.mem_image.mp hn with ⟨k, hk, hkn⟩
        have h := ih k hk
        rw [← hkn, List.sum_cons]
        omega

end OMA.Mo238558

theorem OMA.solution : type_of% @OMA.S_mo_238558.main := by
  intro l
  constructor
  · intro n
    exact OMA.Mo238558.mem_sums l n
  · have hsub : OMA.S_mo_238558.sums l ⊆ Finset.range (l.sum + 1) := by
      intro n hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (OMA.Mo238558.mem_le_sum l n hn))
    simpa using Finset.card_le_card hsub
