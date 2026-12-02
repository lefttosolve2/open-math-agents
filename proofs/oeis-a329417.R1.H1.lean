import OMAReductions.R_oeis_a329417_R1

-- Step H1 of reduction oeis-a329417.R1 (reductions/oeis-a329417.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_oeis_a329417_R1.H1 := by
  intro n hn he hnp hrem
  have hn₂ : 2 < n := by
    by_contra! h
    have heq : n = 2 := by omega
    exact hnp (heq ▸ Nat.prime_two)
  have hodd : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k - 1, by omega⟩
  let S : ZMod n := ∑ i ∈ Finset.Ico 1 n, (i : ZMod n) ^ (n - 1)
  have hneg : S = -S := by
    dsimp [S]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun i : ℕ => n - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ico] at hi ⊢
      omega
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_Ico] at hi hj
      dsimp at hij
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨n - j, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico]
        omega
      · dsimp
        omega
    · intro i hi
      have hin := (Finset.mem_Ico.mp hi).2
      have hreflect : ((n - i : ℕ) : ZMod n) = -(i : ZMod n) := by
        rw [Nat.cast_sub hin.le, ZMod.natCast_self, zero_sub]
      rw [hreflect, hodd.neg_pow, neg_neg]
  have hcast : S = ((n - 1 : ℕ) : ZMod n) := by
    simpa only [S, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_pow] using
      congrArg (fun k : ℕ => (k : ZMod n)) hrem
  have hS : S = -1 := by
    rw [hcast, Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have htwo : (2 : ZMod n) = 0 := by
    rw [hS, neg_neg] at hneg
    calc
      (2 : ZMod n) = 1 + 1 := by norm_num
      _ = -1 + 1 := congrArg (fun x : ZMod n => x + 1) hneg.symm
      _ = 0 := neg_add_cancel 1
  have hdvd : n ∣ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    exact_mod_cast htwo
  exact (not_le_of_gt hn₂) (Nat.le_of_dvd (by omega) hdvd)
