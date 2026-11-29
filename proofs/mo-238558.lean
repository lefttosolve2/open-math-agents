import OMAStatements.S_mo_238558
import Mathlib

open OMA.S_mo_238558

private lemma OMA.mem_sums_iff (l : List ℕ) (n : ℕ) :
    n ∈ sums l ↔ ∃ t : List ℕ, t.Sublist l ∧ t.sum = n := by
  induction l generalizing n with
  | nil =>
      simp [sums, eq_comm]
  | cons a l ih =>
      change (n ∈ sums l ∪ (sums l).image (a + ·)) ↔ _
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · intro hn
        rcases hn with hn | ⟨m, hm, heq⟩
        · obtain ⟨t, ht, hsum⟩ := (ih n).mp hn
          exact ⟨t, List.sublist_cons_of_sublist a ht, hsum⟩
        · obtain ⟨t, ht, hsum⟩ := (ih m).mp hm
          refine ⟨a :: t, ht.cons_cons a, ?_⟩
          simpa [hsum] using heq
      · rintro ⟨t, ht, hsum⟩
        cases ht with
        | cons _ ht =>
            exact Or.inl ((ih n).mpr ⟨t, ht, hsum⟩)
        | cons_cons _ ht =>
            have hsum' : a + n - a = n := by omega
            refine Or.inr ⟨n - a, (ih (n - a)).mpr ⟨_, ht, ?_⟩, ?_⟩
            · simp only [List.sum_cons] at hsum
              omega
            · simp only [List.sum_cons] at hsum
              omega

private lemma OMA.mem_sums_le_sum (l : List ℕ) (n : ℕ) (hn : n ∈ sums l) :
    n ≤ l.sum := by
  induction l generalizing n with
  | nil =>
      simp [sums] at hn
      subst n
      simp
  | cons a l ih =>
      change n ∈ sums l ∪ (sums l).image (a + ·) at hn
      rcases Finset.mem_union.mp hn with hleft | hright
      · have hle := ih n hleft
        simp [List.sum_cons]
        omega
      · obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hright
        have hle := ih m hm
        simp [List.sum_cons]
        omega

theorem OMA.solution : type_of% @OMA.S_mo_238558.main := by
  intro l
  constructor
  · exact OMA.mem_sums_iff l
  · have hs : sums l ⊆ Finset.range (l.sum + 1) := by
      intro n hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (OMA.mem_sums_le_sum l n hn))
    have hc := Finset.card_le_card hs
    simpa using hc
