import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1_H3_R1

/-! Small-prime carries on a factorial progression. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R1_H3_R1.H1 := by
  intro k
  let t := (k + 1) * (k + 1)
  refine ⟨t, ?_⟩
  intro n hn hprog p hp hsmall
  have hd (j : ℕ) (hj : j ≤ t) : p ^ j ∣ n + 1 :=
    (pow_dvd_pow p hj).trans ((pow_dvd_pow_of_dvd
      (Nat.dvd_factorial hp.pos hsmall) t).trans hprog)
  have hkt : k + 1 ≤ t := by dsimp [t]; nlinarith
  have term (i : ℕ) (hi : i ≤ k) : (n - i).factorization p ≤ k + 1 := by
    by_contra! h
    have hdiv := (hp.pow_dvd_iff_le_factorization (by omega : n - i ≠ 0)).2
      (show k + 1 ≤ (n - i).factorization p by omega)
    have hdiff := Nat.dvd_sub (hd (k + 1) hkt) hdiv
    rw [show n + 1 - (n - i) = i + 1 by omega] at hdiff
    have := Nat.le_of_dvd (by omega : 0 < i + 1) hdiff
    have := Nat.lt_pow_self (n := k + 1) hp.one_lt
    omega
  have bound (m : ℕ) (hm : m ≤ k + 1) :
      (n.descFactorial m).factorization p ≤ m * (k + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega)
        (by simp [Nat.descFactorial_eq_zero_iff_lt]; omega), Finsupp.add_apply, Nat.succ_mul]
      have := ih (by omega)
      have := term m (by omega)
      omega
  apply (bound (k + 1) le_rfl).trans
  have hcard : (Finset.Icc 1 t).card = t := by simp
  change t ≤ _
  rw [← hcard]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
  have hpow : j < p ^ j := Nat.lt_pow_self hp.one_lt
  have hsize := Nat.le_of_dvd (by omega : 0 < n + 1) (hd j hjt)
  have hq : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
  have hr := Nat.mod_lt n (by omega : 0 < p ^ j)
  have hz := Nat.mod_eq_zero_of_dvd (hd j hjt)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hq] at hz
  have hcarry : p ^ j ≤ 2 * (n % p ^ j) := by
    by_contra! h
    rw [Nat.mod_eq_of_lt (by omega)] at hz
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hcarry⟩
