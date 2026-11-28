import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2

/-!
# Coprimality of binomial quotient under half-window prime alignment

We prove `Erdos396.erdos_396.R1.H2.R1.H3.R2.H2`: if `L ≤ n` and
`L! * ∏_{L/2 < p ≤ L, p prime} p ∣ n + 1`, then `Nat.Coprime (n.choose L) L!`.
For primes `L/2 < p ≤ L`, `p ^ (v_p(L!) + 1) ∣ n + 1`, while for primes `p ≤ L/2`,
both `p` and `2 * p` lie in `[1, L]`, forcing `v_p(i + 1) < v_p(L!)` for every `i < L`.
-/

section Proof42312

open scoped BigOperators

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

end Proof42312

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2.H2 := by
  intro n L hLn hdvd
  rw [Nat.coprime_comm]
  by_contra bad
  obtain ⟨p, hp, hpf, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have hpL : p ≤ L := hp.dvd_factorial.mp hpf
  let v := (L.factorial).factorization p
  have hpv_fac : p ^ v ∣ L.factorial := Nat.ordProj_dvd L.factorial p
  have hsum_eq : (n.descFactorial L).factorization p = (L.factorial).factorization p := by
    rw [factorization_descFactorial_eq_sum hLn p, factorization_factorial_eq_sum L p]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiL : i < L := Finset.mem_range.mp hi
    have hadd : (n - i) + (i + 1) = n + 1 := by omega
    by_cases hhalf : L / 2 < p
    · have hp_mem : p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hhalf, hpL⟩, hp⟩
      have hp_prod : p ∣ ∏ q ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, q :=
        Finset.dvd_prod_of_mem _ hp_mem
      have hpv1 : p ^ (v + 1) ∣ n + 1 := by
        rw [pow_succ]
        exact (Nat.mul_dvd_mul hpv_fac hp_prod).trans hdvd
      have hb_dvd : i + 1 ∣ L.factorial := Nat.dvd_factorial (by omega) (by omega)
      have hb_le : (i + 1).factorization p ≤ v :=
        (Nat.factorization_le_iff_dvd (by omega) (Nat.factorial_ne_zero L)).mpr hb_dvd p
      have hnot_b : ¬ p ^ (v + 1) ∣ i + 1 := fun h =>
        ((hp.pow_dvd_iff_le_factorization (by omega)).mp h).not_gt (by omega)
      exact factorization_eq_of_not_pow_dvd hp (by omega) (by omega) hnot_b (hadd.symm ▸ hpv1)
    · have h2p : 2 * p ≤ L := by omega
      have hpv_n1 : p ^ v ∣ n + 1 := hpv_fac.trans ((dvd_mul_right _ _).trans hdvd)
      let k : ℕ := if i + 1 = p then 2 * p else p
      have hk1 : 1 ≤ k := by dsimp [k]; split_ifs <;> have := hp.two_le <;> omega
      have hkL : k ≤ L := by dsimp [k]; split_ifs <;> omega
      have hjk : i ≠ k - 1 := by dsimp [k]; split_ifs with h <;> have := hp.two_le <;> omega
      have hpk : p ∣ k := by dsimp [k]; split_ifs <;> simp
      have hk_pos : 1 ≤ k.factorization p := hp.factorization_pos_of_dvd (by omega) hpk
      have hpair_sub : ({i, k - 1} : Finset ℕ) ⊆ Finset.range L := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hjk_le : (i + 1).factorization p + k.factorization p ≤ v := by
        dsimp [v]
        rw [factorization_factorial_eq_sum L p]
        have hsum_pair : ∑ x ∈ ({i, k - 1} : Finset ℕ), (x + 1).factorization p =
            (i + 1).factorization p + k.factorization p := by
          rw [Finset.sum_pair hjk, Nat.sub_add_cancel hk1]
        rw [← hsum_pair]
        exact Finset.sum_le_sum_of_subset hpair_sub
      have hnot_b : ¬ p ^ v ∣ i + 1 := fun h =>
        ((hp.pow_dvd_iff_le_factorization (by omega)).mp h).not_gt (by omega)
      exact factorization_eq_of_not_pow_dvd hp (by omega) (by omega) hnot_b (hadd.symm ▸ hpv_n1)
  have hmul : (n.descFactorial L).factorization p =
      (L.factorial).factorization p + (n.choose L).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero L) (Nat.choose_pos hLn).ne',
      Finsupp.coe_add, Pi.add_apply]
  have hc_pos : 1 ≤ (n.choose L).factorization p :=
    hp.factorization_pos_of_dvd (Nat.choose_pos hLn).ne' hpc
  omega
