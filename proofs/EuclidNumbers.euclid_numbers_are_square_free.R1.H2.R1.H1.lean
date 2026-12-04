import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1

/-!
Proof of `OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1.H1`.
-/

private lemma nth_prime_eq (n p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = n) :
    Nat.nth Nat.Prime n = p := by
  rw [← hc]
  exact Nat.nth_count hp

private lemma not_sq_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : ¬ q ^ 2 ∣ p := by
  intro hdvd
  have hq_dvd_p : q ∣ p := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
  rcases hp.eq_one_or_self_of_dvd q hq_dvd_p with h1 | rfl
  · exact hq.ne_one h1
  · have hle : q ^ 2 ≤ q := Nat.le_of_dvd hp.pos hdvd
    have h2 : 2 ≤ q := hq.two_le
    nlinarith

private lemma euclid_prime_of_lt_six {n : ℕ} (hn : n < 6) : (EuclidNumbers.Euclid n).Prime := by
  have hp0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_eq 0 2 (by norm_num) (by decide)
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq 1 3 (by norm_num) (by decide)
  have hp2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_eq 2 5 (by norm_num) (by decide)
  have hp3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_eq 3 7 (by norm_num) (by decide)
  have hp4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_eq 4 11 (by norm_num) (by decide)
  unfold EuclidNumbers.Euclid
  interval_cases n <;> simp [Finset.prod_range_succ, hp0, hp1, hp2, hp3, hp4] <;> norm_num

theorem OMA.solution : OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1.H1 := by
  intro h n q hq hnq hdvd
  by_cases hn : 6 ≤ n
  · unfold EuclidNumbers.Euclid at hdvd
    have hle : q ^ 2 ≤ 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
      Nat.le_of_dvd (by positivity) hdvd
    have hne := h n q hn hq hnq hle
    have hzero : ((1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i : ℕ) : ZMod (q ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hzero
    exact hne (eq_neg_of_add_eq_zero_right hzero)
  · exact not_sq_dvd_prime (euclid_prime_of_lt_six (by omega)) hq hdvd
