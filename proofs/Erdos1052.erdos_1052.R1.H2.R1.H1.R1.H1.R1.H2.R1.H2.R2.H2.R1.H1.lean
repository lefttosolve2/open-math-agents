import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

/-! Forced prime cascade for the exponent-13 unitary perfect reduction when 23 divides n
and 11 does not divide n. Cancelling the nine forced odd primes yields the residual balance
equation, the 2-adic lower bound 17 <= v_2(n), and the 3-adic budget at most 8. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro n hn unique he h23 h11
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, bal⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let forced : Finset ℕ := {5, 7, 13, 17, 19, 23, 103, 617, 398581}
  have sub : forced ⊆ P := by
    obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := 13) Nat.prime_three)
        bal
    have p398581 : 398581 ∈ P := seed 398581 (by norm_num) (by decide) (by decide) (by decide)
    have p17 : 17 ∈ P := child 17 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
    have p19 : 19 ∈ P := child 19 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
    have p617 : 617 ∈ P := child 617 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
    have p103 : 103 ∈ P := child 103 (by norm_num) (by decide) (by decide) _ p617 (by decide)
    have p13 : 13 ∈ P := child 13 (by norm_num) (by decide) (by decide) _ p103 (by decide)
    have p7 : 7 ∈ P := child 7 (by norm_num) (by decide) (by decide) _ p13 (by decide)
    have p5 : 5 ∈ P := child 5 (by norm_num) (by decide) (by decide) _ p19 (by decide)
    have p23 : 23 ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h23, hn0⟩⟩,
        by decide⟩
    simp [forced, Finset.insert_subset_iff, p5, p7, p13, p17, p19, p23, p103, p617, p398581]
  let Q := P \ forced
  have hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧
      p ∉ ({3, 5, 7, 11, 13, 17, 19, 23, 103, 617, 398581} : Finset ℕ) := by
    intro p hp
    obtain ⟨mem, rem⟩ := Finset.mem_sdiff.mp hp
    refine ⟨(hP p mem).1, (hP p mem).2, ?_⟩
    have hp3 : p ≠ 3 := fun h => (Finset.mem_filter.mp mem).2 (Finset.mem_singleton.mpr h)
    have hp11 : p ≠ 11 := fun h => by
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1)
      exact h11 (h ▸ hdvd)
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [forced, Finset.mem_insert, Finset.mem_singleton, not_or] at rem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp3 rfl
    · exact rem.1 rfl
    · exact rem.2.1 rfl
    · exact hp11 rfl
    · exact rem.2.2.1 rfl
    · exact rem.2.2.2.1 rfl
    · exact rem.2.2.2.2.1 rfl
    · exact rem.2.2.2.2.2.1 rfl
    · exact rem.2.2.2.2.2.2.1 rfl
    · exact rem.2.2.2.2.2.2.2.1 rfl
    · exact rem.2.2.2.2.2.2.2.2 rfl
  have hbal : (2 ^ padicValNat 2 n + 1) * 2 ^ 18 * ∏ p ∈ Q, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 3 ^ 8 * 23 * ∏ p ∈ Q, p := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) sub,
        ← Finset.prod_sdiff (f := fun p : ℕ => p) sub] at bal
    have hnum : (∏ p ∈ forced, (p + 1)) = 148738196750008320 := by
      norm_num [forced]
    have hden : (∏ p ∈ forced, p) = 85621086815900545 := by
      norm_num [forced]
    rw [hnum, hden] at bal
    apply Nat.mul_right_cancel (by norm_num : 0 < 904605395489731845)
    calc
      ((2 ^ padicValNat 2 n + 1) * 2 ^ 18 * ∏ p ∈ Q, (p + 1)) * 904605395489731845
          = (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 13) * ((∏ p ∈ Q, (p + 1)) * 148738196750008320) := by
            ring
      _ = 2 ^ (padicValNat 2 n + 1) * 3 ^ 13 * ((∏ p ∈ Q, p) * 85621086815900545) := bal
      _ = (2 ^ (padicValNat 2 n + 1) * 3 ^ 8 * 23 * ∏ p ∈ Q, p) * 904605395489731845 := by
            ring
  have hnq : ∀ q ∈ Q, q ≠ 0 := fun q hq => (hQ q hq).1.ne_zero
  have hnp : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnq
  have ha : 17 ≤ padicValNat 2 n := by
    have hd2 : 2 ^ 18 ∣ 2 ^ (padicValNat 2 n + 1) * 3 ^ 8 * 23 * ∏ q ∈ Q, q := by
      rw [← hbal]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have v := (Nat.factorization_le_iff_dvd (by norm_num : 2 ^ 18 ≠ 0) (by positivity)).mpr hd2 2
    have hq2 : ∑ q ∈ Q, q.factorization 2 = 0 := Finset.sum_eq_zero fun q hq =>
      Nat.factorization_eq_zero_of_not_dvd (fun hd => (hQ q hq).2.1
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ q hq).1).mp hd).symm)
    have h32 : (3 ^ 8).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have h232 : (23 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [Nat.factorization_pow_self Nat.prime_two,
        Nat.factorization_mul (by positivity) hnp,
        Nat.factorization_mul (by positivity) (by norm_num),
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_prod_apply hnq,
        Nat.factorization_pow_self Nat.prime_two, hq2, h32, h232] at v
    omega
  have hbud : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 8 := by
    have hd3 : (∏ p ∈ Q, (p + 1)) ∣ 2 ^ (padicValNat 2 n + 1) * 3 ^ 8 * 23 * ∏ p ∈ Q, p :=
      hbal ▸ dvd_mul_left _ _
    have hsucc : ∀ p ∈ Q, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
    have v := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hsucc) (by positivity)).mpr hd3 3
    have hq3 : ∑ q ∈ Q, q.factorization 3 = 0 := Finset.sum_eq_zero fun q hq =>
      Nat.factorization_eq_zero_of_not_dvd (fun hd => (hQ q hq).2.2
        (by
          have heq : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp hd).symm
          simp [heq]))
    have h23' : (2 ^ (padicValNat 2 n + 1)).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd
        (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
    have h233 : (23 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [Nat.factorization_prod_apply hsucc,
        Nat.factorization_mul (by positivity) hnp,
        Nat.factorization_mul (by positivity) (by norm_num),
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_prod_apply hnq,
        Nat.factorization_pow_self Nat.prime_three, hq3, h23', h233] at v
    omega
  exact ⟨Q, hQ, ha, hbal, hbud⟩
