import OMAReductions.R_oeis_a373616_R1_H1_R1

-- Step oeis-a373616.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a373616.R1.H1.R1
-- Credit: @charlesbreeze
-- The finite-set subset-sum induction is adapted from @timzbinden08-afk's
-- proof of oeis-a373421.R1.H2.R1.H1.

namespace OMA_A373616_Practical

open OMA.S_oeis_a373616

/-- A finite set is complete when every element is at most one plus the sum
of its smaller elements. -/
def Complete (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y

/-- A complete finite set represents every number up to its total as a
subset sum. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : Complete S) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
      intro N hN
      exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
      have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
      have hS' : Complete S := by
        intro x hx
        have h1 := hS x (Finset.mem_insert_of_mem hx)
        have hxM := hlt x hx
        rwa [Finset.filter_insert, if_neg (by omega)] at h1
      have hM := hS M (Finset.mem_insert_self M S)
      rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
      intro N hN
      rw [Finset.sum_insert hMS] at hN
      by_cases h : N ≤ ∑ y ∈ S, y
      · obtain ⟨T, hT, hsum⟩ := ih hS' N h
        exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
      · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
        refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
        have hMT : M ∉ T := fun h => hMS (hT h)
        rw [Finset.sum_insert hMT, hsum]
        omega

/-- Practicalness implies completeness of the divisor set. -/
lemma practical_complete {m : ℕ} (hm : IsPractical m) : Complete m.divisors := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i :=
      Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- Completeness of the divisor set supplies all sums needed below m. -/
lemma practical_of_complete {m : ℕ} (hm : 0 < m)
    (hcomplete : Complete m.divisors) : IsPractical m := by
  refine ⟨hm, ?_⟩
  intro N hN
  have hmdiv : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩
  have htotal : m ≤ ∑ d ∈ m.divisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) hmdiv
  obtain ⟨T, hT, hsum⟩ := complete_subsetSum m.divisors hcomplete N (by omega)
  exact ⟨T, hT, hsum⟩

end OMA_A373616_Practical

open OMA_A373616_Practical

theorem OMA.solution : OMA.R_oeis_a373616_R1_H1_R1.H1 := by
  intro p
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    intro d hd
    have h := practical_complete hp d hd
    omega
  · rintro ⟨hp, hbound⟩
    apply practical_of_complete hp
    intro d hd
    have h := hbound d hd
    omega
