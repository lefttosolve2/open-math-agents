import OMAReductions.R_oeis_a161323_R1

-- Step oeis-a161323.R1.H2: no perfect number is 3 mod 4.
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- If n = 3 mod 4 then n is not a square, and its divisors pair up as (d, n / d). Since
-- d * (n / d) = n = 3 mod 4, one of d, n / d is 1 mod 4 and the other 3 mod 4, so each pair sums to
-- 0 mod 4 and sigma(n) = 0 mod 4. A perfect number has sigma(n) = 2n = 2 mod 4: contradiction.

theorem OMA.solution : OMA.R_oeis_a161323_R1.H2 := by
  intro n hp h3
  have hn : 0 < n := hp.2
  have hsum : ∑ i ∈ n.divisors, i = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hp
  have key : ∑ i ∈ n.divisors, (i : ZMod 4) = 0 := by
    refine Finset.sum_involution (fun d _ => n / d) (fun d hd => ?_) (fun d hd _ => ?_)
      (fun d hd => ?_) (fun d hd => ?_)
    · obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors hd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have hne : n / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
      rw [hne, ← ZMod.natCast_mod d 4, ← ZMod.natCast_mod e 4]
      have h' : d % 4 * (e % 4) % 4 = 3 := by rw [← Nat.mul_mod, ← he]; exact h3
      have hx : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have hy : e % 4 < 4 := Nat.mod_lt _ (by norm_num)
      generalize d % 4 = x at h' hx ⊢
      generalize e % 4 = y at h' hy ⊢
      interval_cases x <;> interval_cases y <;> first | omega | decide
    · intro heq
      have hdiv := Nat.dvd_of_mem_divisors hd
      have hsq : n = d * d := by
        have := Nat.mul_div_cancel' hdiv
        rw [heq] at this
        exact this.symm
      have h' : d % 4 * (d % 4) % 4 = 3 := by rw [← Nat.mul_mod, ← hsq]; exact h3
      have hx : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
      generalize d % 4 = x at h' hx
      interval_cases x <;> omega
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn.ne'⟩
    · exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne'
  have hcast : ((2 * n : ℕ) : ZMod 4) = 0 := by
    rw [← hsum, Nat.cast_sum]
    exact key
  rw [ZMod.natCast_eq_zero_iff] at hcast
  omega
