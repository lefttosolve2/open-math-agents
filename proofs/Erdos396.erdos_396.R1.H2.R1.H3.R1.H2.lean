import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1

private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) :
    n.descFactorial m ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
  omega

private lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

private lemma factorization_factorial_eq_sum (m p : ℕ) :
    (m.factorial).factorization p = ∑ i ∈ Finset.range m, (i + 1).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih, add_comm]

private lemma factorization_eq_of_not_pow_dvd {a b p M : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hnot_b : ¬ p ^ M ∣ b) (hdvd : p ^ M ∣ a + b) :
    a.factorization p = b.factorization p := by
  have hnot_a : ¬ p ^ M ∣ a := fun h => hnot_b ((Nat.dvd_add_right h).mp hdvd)
  have hiff : ∀ r : ℕ, r ≤ a.factorization p ↔ r ≤ b.factorization p := by
    intro r
    rw [← hp.pow_dvd_iff_le_factorization ha, ← hp.pow_dvd_iff_le_factorization hb]
    by_cases hrM : r ≤ M
    · have hr : p ^ r ∣ a + b := (Nat.pow_dvd_pow p hrM).trans hdvd
      exact ⟨fun h => (Nat.dvd_add_right h).mp hr, fun h => (Nat.dvd_add_left h).mp hr⟩
    · have hMr : M ≤ r := by omega
      exact ⟨fun h => False.elim (hnot_a ((Nat.pow_dvd_pow p hMr).trans h)),
             fun h => False.elim (hnot_b ((Nat.pow_dvd_pow p hMr).trans h))⟩
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H2 := by
  intro n L hLn hdvd
  rw [Nat.coprime_comm]
  by_contra bad
  obtain ⟨p, hp, hpf, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  let v := (L.factorial).factorization p
  have hv_pos : 1 ≤ v := hp.factorization_pos_of_dvd (Nat.factorial_ne_zero L) hpf
  have hpv_dvd : p ^ v ∣ L.factorial := Nat.ordProj_dvd L.factorial p
  have hp2v_dvd : p ^ (2 * v) ∣ n + 1 := by
    have hsq : (p ^ v) ^ 2 ∣ L.factorial ^ 2 := pow_dvd_pow_of_dvd hpv_dvd 2
    rw [← pow_mul, mul_comm v 2] at hsq
    exact hsq.trans hdvd
  have hsum_eq : (n.descFactorial L).factorization p = (L.factorial).factorization p := by
    rw [factorization_descFactorial_eq_sum hLn p, factorization_factorial_eq_sum L p]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiL : i < L := Finset.mem_range.mp hi
    have hb_dvd : i + 1 ∣ L.factorial := Nat.dvd_factorial (by omega) (by omega)
    have hb_le : (i + 1).factorization p ≤ v :=
      (Nat.factorization_le_iff_dvd (by omega) (Nat.factorial_ne_zero L)).mpr hb_dvd p
    have hnot_b : ¬ p ^ (2 * v) ∣ i + 1 := fun h =>
      ((hp.pow_dvd_iff_le_factorization (by omega)).mp h).not_gt (by omega)
    have hadd : (n - i) + (i + 1) = n + 1 := by omega
    exact factorization_eq_of_not_pow_dvd hp (by omega) (by omega) hnot_b (hadd.symm ▸ hp2v_dvd)
  have hmul : (n.descFactorial L).factorization p =
      (L.factorial).factorization p + (n.choose L).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero L) (Nat.choose_pos hLn).ne',
      Finsupp.coe_add, Pi.add_apply]
  have hc_pos : 1 ≤ (n.choose L).factorization p :=
    hp.factorization_pos_of_dvd (Nat.choose_pos hLn).ne' hpc
  omega
