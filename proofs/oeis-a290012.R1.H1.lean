import OMAReductions.R_oeis_a290012_R1

-- Step oeis-a290012.R1.H1
-- Credit: @shingokmg
-- Method: the defining set is nonempty (a prime above the sum of squares works), so a n is a
-- prime by Nat.sInf_mem; the sums of squares increase, so the set for n + 1 is contained in the
-- set for n, and the infimum can only grow.

namespace OMA.P_oeis_a290012_R1_H1

open OMA.S_oeis_a290012

lemma nonempty (n : ℕ) : {p : ℕ | p.Prime ∧ sumSq n ≤ p ^ 2}.Nonempty := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (sumSq n)
  exact ⟨p, hp2, le_trans hp1 (Nat.le_self_pow (by norm_num) p)⟩

lemma sumSq_mono (n : ℕ) : sumSq n ≤ sumSq (n + 1) := by
  unfold sumSq
  rw [Finset.sum_range_succ]
  exact Nat.le_add_right _ _

end OMA.P_oeis_a290012_R1_H1

open OMA.S_oeis_a290012 OMA.P_oeis_a290012_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a290012_R1.H1 := by
  intro n _
  refine ⟨(Nat.sInf_mem (nonempty n)).1, ?_⟩
  unfold a
  obtain ⟨hp, hle⟩ := Nat.sInf_mem (nonempty (n + 1))
  exact Nat.sInf_le ⟨hp, le_trans (sumSq_mono n) hle⟩
