import OMAReductions.R_mo_476578_R1
-- Step mo-476578.R1.H1: hypothesis H1 of reduction mo-476578.R1
-- Credit: @ehsanmok
-- sigma(n) >= n (n is one of its divisors) and phi(n) <= n with phi(n) > 0, so sigma(n)/phi(n) >= 1.
-- The reduction file proves the same inclusion in-file as h1_proof (by MarkClaf); same argument.

theorem OMA.solution : OMA.R_mo_476578_R1.H1 := by
  rintro r ⟨n, hn, rfl⟩
  show (1 : ℚ) ≤ _
  have ht : 0 < n.totient := Nat.totient_pos.mpr hn
  have h1 : n.totient ≤ n := Nat.totient_le n
  have h2 : n ≤ ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self n hn.ne')
  rw [le_div_iff₀ (by exact_mod_cast ht), one_mul]
  exact_mod_cast h1.trans h2
