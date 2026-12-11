import FormalConjectures.Wikipedia.RowlandSequence

/-!
Rowland, "A natural prime-generating recurrence", J. Integer Seq. 11 (2008), Article 08.2.8,
Theorem 1 and Lemma 2, https://arxiv.org/abs/0710.3217.

The existing formalization in upstream PR #335 tracks both the last reset and the time
since the reset. Here the induction records only the reset coordinate `b`. The fixed
offset is `M = 2*b+1`. The next candidate increment is `R = 2*(k+3-b)+1`.
-/

open Nat RowlandSequence

theorem OMA.solution : type_of% @RowlandSequence.rowland_diff_eq_one_or_prime := by
  intro n hn
  rcases n with _ | _ | _ | k <;> try omega
  · decide
  suffices ∀ k, let d := rowlandDiff (k + 2 + 1);
      (∃ b ≤ k + 2, rowlandSeq (k + 3) = 2 * b + 1 + (k + 4) ∧
        2 * (k + 2 - b) + 1 < (2 * b + 1).minFac) ∧
      (d = 1 ∨ d.Prime) from (this k).2
  intro k
  induction k with
  | zero => exact ⟨⟨2, by norm_num [rowlandSeq]⟩, by decide⟩
  | succ k ih =>
    obtain ⟨⟨b, hb, ha, hlt⟩, -⟩ := ih
    let M := 2 * b + 1
    let R := 2 * (k + 3 - b) + 1
    have hp := minFac_prime (n := 2 * b + 1) fun h => by simp [h] at hlt
    obtain ⟨c, hc⟩ := Odd.of_dvd_nat (⟨b, rfl⟩ : Odd M) (minFac_dvd M)
    have hs : rowlandSeq (k + 4) = rowlandSeq (k + 3) + M.gcd R := by
      rw [Nat.gcd_comm M, ← gcd_add_self_left, show R + M = 2 * (k + 4) by omega,
        Coprime.gcd_mul_left_cancel _ (by simp [M]), ← gcd_add_self_right, ← ha] <;> rfl
    rw [rowlandDiff, Nat.add_sub_cancel, hs, Nat.add_sub_cancel_left]
    by_cases h : M.minFac = R
    · rw [← h, Nat.gcd_eq_right (minFac_dvd M)]
      exact ⟨⟨k + 3, le_rfl, by omega,
        by simpa using (minFac_prime (by omega : 2 * (k + 3) + 1 ≠ 1)).one_lt⟩, .inr hp⟩
    · dsimp [M] at h hc ⊢
      rw [gcd_eq_one_of_lt_minFac (by omega) (by omega)]
      exact ⟨⟨b, by omega, by omega, by omega⟩, .inl rfl⟩
