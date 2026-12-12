import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1

-- Step Erdos1052.erdos_1052.R6.H2.R3.H2.R1.H3.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R6.H2.R3.H2.R1.H3.R2.H1.R1
-- Credit: @NathanNT
-- H2 := ∀ M : ℕ, ∃ K : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ Odd p) →     (∀ p ∈ S, (p + 1) / 2 ∉ S → p ≤ M) → S.card ≤ K  -- Fixed-rank finiteness for the unitary divisor-sum equation.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1.H2 := by
  intro M
  refine ⟨2 ^ M * M + 2, ?_⟩
  intro S hs starts
  -- Follow the smaller predecessors, retaining the entire prime prefix.
  have descend (p : ℕ) (hp : p ∈ S) :
      ∃ r ∈ S, r ≤ M ∧ ∃ n : ℕ, p = 2 ^ n * (r - 1) + 1 ∧
        ∀ i ≤ n, 2 ^ i * (r - 1) + 1 ∈ S := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      have htwo := (hs p hp).1.two_le
      by_cases h : (p + 1) / 2 ∈ S
      · obtain ⟨r, hr, hrM, n, hn, hall⟩ := ih ((p + 1) / 2) (by omega) h
        have he : p = 2 ^ (n + 1) * (r - 1) + 1 := by
          obtain ⟨t, ht⟩ := (hs p hp).2
          rw [pow_succ, mul_comm (2 ^ n), mul_assoc]
          omega
        refine ⟨r, hr, hrM, n + 1, he, ?_⟩
        intro i hi
        by_cases hit : i = n + 1
        · rw [hit, ← he]
          exact hp
        · exact hall i (by omega)
      · refine ⟨p, hp, starts p hp h, 0, ?_, ?_⟩
        · rw [pow_zero, one_mul]; omega
        · intro i hi
          rw [show i = 0 by omega, pow_zero, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
          exact hp
  have sub : S ⊆ Finset.range (2 ^ M * M + 2) := by
    intro p hp
    obtain ⟨r, hr, hrM, n, hn, hall⟩ := descend p hp
    obtain ⟨prime, odd⟩ := hs r hr
    have htwo := prime.two_le
    have hr3 : 2 < r := by obtain ⟨t, ht⟩ := odd; omega
    -- Fermat's obstruction at index r-1 (cf. LTS wiki lemma 897247).
    have hlen : n < r - 1 := by
      by_contra! h
      have ht := (hs _ (hall (r - 1) h)).1
      have hcop : Nat.Coprime 2 r :=
        (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hr3)).symm
      have hmod := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime prime] at hmod
      have hd : r ∣ 2 ^ (r - 1) * (r - 1) + 1 := by
        apply (((hmod.mul_right (r - 1)).add_right 1).dvd_iff (dvd_refl r)).mpr
        rw [one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have he := (Nat.prime_dvd_prime_iff_eq prime ht).mp hd
      have hb : 2 ^ 1 * (r - 1) ≤ 2 ^ (r - 1) * (r - 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pow_one] at hb
      omega
    have hb : 2 ^ n * (r - 1) ≤ 2 ^ M * M :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)
    rw [Finset.mem_range]
    omega
  simpa only [Finset.card_range] using Finset.card_le_card sub
