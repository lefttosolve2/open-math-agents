import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R4.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R4.H3.R1
-- Credit: @al3j4ndr079
-- H1 := ∀ L n : ℕ, 0 < L → L ≤ n → (2 * L).factorial ^ 2 ∣ n + 1 → ∀ p : ℕ, p.Prime → p ≤ 2 * L → (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p
--
-- Proof: let v = v_p((2L)!), at least 1. Then p ^ (2v) divides n + 1, so n % p ^ j = p ^ j - 1 for j ≤ 2v
-- and n + n carries at positions 1 .. 2v; by Kummer, v_p(C(2n, n)) ≥ 2v. For i < L, n - i ≡ -(i + 1)
-- modulo p ^ (2v) and v_p(i + 1) ≤ v < 2v, so v_p(n - i) ≤ v_p(i + 1); summing over i,
-- v_p(n (n - 1) ... (n - L + 1)) ≤ v_p(L!) ≤ v_p((2L)!) = v ≤ 2v.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1.H1 := by
  intro L n hL hLn hdvd p hp hp2L
  -- v = v_p((2L)!), at least 1 since p ≤ 2L.
  set v := ((2 * L).factorial).factorization p with hv
  have hv1 : 1 ≤ v :=
    (hp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero _)).mp
      (Nat.dvd_factorial hp.pos hp2L)
  -- p ^ (2v) divides ((2L)!)^2, hence n + 1.
  have hpe : p ^ (2 * v) ∣ n + 1 := by
    have h1 : p ^ v ∣ (2 * L).factorial := Nat.ordProj_dvd _ _
    have h2 : p ^ (2 * v) ∣ ((2 * L).factorial) ^ 2 := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd h1 2
    exact h2.trans hdvd
  -- If P ≥ 2 divides n + 1 then n % P = P - 1, so P ≤ 2 * (n % P).
  have key : ∀ P : ℕ, 2 ≤ P → P ∣ n + 1 → P ≤ 2 * (n % P) := by
    intro P hP hPd
    have hr : n % P < P := Nat.mod_lt _ (by omega)
    have h1 : (n % P + 1) % P = 0 := by
      rw [← Nat.mod_eq_zero_of_dvd hPd, Nat.add_mod n 1 P, Nat.mod_eq_of_lt (show 1 < P by omega)]
    have hge : P ≤ n % P + 1 := by
      by_contra h
      rw [Nat.mod_eq_of_lt (by omega : n % P + 1 < P)] at h1
      omega
    omega
  -- Right side: n + n carries at every position j = 1, ..., 2v (Kummer), so v_p(C(2n,n)) ≥ 2v.
  have hR : 2 * v ≤ n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul n,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    have hle : p ^ (2 * v) ≤ n + n := (Nat.le_of_dvd (by omega) hpe).trans (by omega)
    have hlog : 2 * v ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
    calc 2 * v = (Finset.Icc 1 (2 * v)).card := by simp
      _ ≤ _ := by
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨hj.1, by omega⟩, ?_⟩
        have := key (p ^ j) (Nat.one_lt_pow (by omega) hp.one_lt) ((pow_dvd_pow p hj.2).trans hpe)
        simpa [two_mul] using this
  -- Each factor: v_p(n - i) ≤ v_p(i + 1), because n - i ≡ -(i + 1) modulo p ^ (2v).
  have hfac : ∀ i ∈ Finset.range L,
      (n - i).factorization p ≤ (i + 1).factorization p := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi1 : (i + 1).factorization p ≤ v :=
      (Nat.factorization_le_iff_dvd (by omega) (Nat.factorial_ne_zero _)).mpr
        (Nat.dvd_factorial (by omega) (by omega)) p
    by_contra hcon
    push Not at hcon
    set a := (i + 1).factorization p + 1 with ha
    have h1 : p ^ a ∣ n - i := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have h2 : p ^ a ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hpe
    have h3 : p ^ a ∣ i + 1 := by
      have := Nat.dvd_sub h2 h1
      rwa [show n + 1 - (n - i) = i + 1 by omega] at this
    have := (hp.pow_dvd_iff_le_factorization (by omega)).mp h3
    omega
  -- Left side: v_p(n (n-1) ... (n-L+1)) ≤ v_p(L!) ≤ v ≤ 2v.
  have hLHS : (n.descFactorial L).factorization p ≤ v := by
    rw [Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by rw [Finset.mem_range] at hi; omega)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    calc ∑ i ∈ Finset.range L, (n - i).factorization p
        ≤ ∑ i ∈ Finset.range L, (i + 1).factorization p := Finset.sum_le_sum hfac
      _ = (L.factorial).factorization p := by
        rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod (fun i _ => by omega)]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      _ ≤ v := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
          (Nat.factorial_ne_zero _)).mpr (Nat.factorial_dvd_factorial (by omega)) p
  omega
