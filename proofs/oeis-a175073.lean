import OMAStatements.S_oeis_a175073

/- Harvey P. Dale's conjecture, OEIS A175073.
   Shorter proof based on the Bertrand argument in
   https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a175073.lean
   The remainder is precisely the distance to the preceding prime. -/

open OMA.S_oeis_a175073

theorem OMA.solution : type_of% @OMA.S_oeis_a175073.main := by
  suffices ∀ n : ℕ, 0 < n → ∃ k : ℕ, step^[k] n = 1 ∨ step^[k] n = 2 from
    fun q hq => this q hq.pos
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases small : n < 3
    · exact ⟨0, show n = 1 ∨ n = 2 by omega⟩
    obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
    have lt : p ≤ n-1 := by
      by_contra! h
      have := hp.even_iff.mp (Nat.even_iff.mpr (by omega))
      omega
    have L : n/2 < prevPrime n := lo.trans_le (Nat.le_findGreatest lt hp)
    have U : prevPrime n ≤ n-1 := Nat.findGreatest_le (P := Nat.Prime) _
    have e : step n = n - prevPrime n := by
      rw [step, if_pos (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨k,hk⟩ := ih (step n) (by omega) (by omega)
    exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩
