import OMAStatements.S_oeis_a140955
import Mathlib

/-!
Proof of the conditional claim in A140955.

If A056636(3) = 128 then every even n > 128 has at least 4 representations n = p + q with
primes p <= q; at most one of them has p = q, so n has at least 3 partitions into distinct
primes and is not a term. The even numbers up to 128 are checked directly: the terms there are
0, 2, ..., 14 and 38.
-/

namespace OMA.A140955Proof

open OMA.S_oeis_a140955

lemma reps_le (n : ℕ) : twoPrimeReps n ≤ distinctReps n + 1 := by
  unfold twoPrimeReps distinctReps
  have hsub : (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p ≤ n - p) ⊆
      (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p < n - p) ∪
        (Finset.range (n + 1)).filter (fun p => p = n - p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hp
    rcases Nat.lt_or_eq_of_le h4 with h | h
    · exact Or.inl ⟨h1, h2, h3, h⟩
    · exact Or.inr ⟨h1, h⟩
  have hone : ((Finset.range (n + 1)).filter (fun p => p = n - p)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by omega

lemma small : ∀ n < 129, n % 2 = 0 → distinctReps n < 2 → n ≤ 38 := by
  decide +kernel

lemma t38 : distinctReps 38 < 2 := by
  decide +kernel

end OMA.A140955Proof

open OMA.S_oeis_a140955 OMA.A140955Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a140955.main := by
  intro h
  have hb : BddAbove {n : ℕ | Even n ∧ twoPrimeReps n ≤ 3} := by
    by_contra hnb
    unfold A056636 at h
    rw [csSup_of_not_bddAbove hnb, csSup_empty] at h
    exact absurd h (by decide)
  refine ⟨⟨by decide, t38⟩, ?_⟩
  rintro n ⟨hev, hd⟩
  by_contra hn
  push Not at hn
  by_cases hbig : 128 < n
  · have hnot : ¬ (Even n ∧ twoPrimeReps n ≤ 3) := by
      intro hmem
      have := le_csSup hb hmem
      unfold A056636 at h
      omega
    have := reps_le n
    exact hnot ⟨hev, by omega⟩
  · have := small n (by omega) (Nat.even_iff.1 hev) hd
    omega
