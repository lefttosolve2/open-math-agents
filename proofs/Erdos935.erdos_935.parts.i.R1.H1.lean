import OMAReductions.R_Erdos935_erdos_935_parts_i_R1

-- Step Erdos935.erdos_935.parts.i.R1.H1: hypothesis H1 of reduction Erdos935.erdos_935.parts.i.R1
-- Credit: @xor2k

open Filter
open scoped Classical

private lemma B2_pos (n : ℕ) : 0 < Erdos367.B 2 n := by
  unfold Erdos367.B
  apply Finset.prod_pos
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).1
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp'
  exact pow_pos hprime.pos _

private lemma B2_factorization (n p : ℕ) :
    (Erdos367.B 2 n).factorization p = if 2 ≤ n.factorization p then n.factorization p else 0 := by
  unfold Erdos367.B
  rw [Nat.factorization_prod]
  · simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ n.factorization.support.filter (fun i => 2 ≤ n.factorization i)
    · rw [Finset.sum_eq_single p]
      · have hp1 := Finset.mem_filter.mp hp
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp1.1
        rw [hprime.factorization_self, mul_one, if_pos hp1.2]
      · intro q hq hqp
        have hprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        simp [hprime.factorization, Finsupp.single_apply, hqp]
      · intro hnp
        exact absurd hp hnp
    · rw [Finset.sum_eq_zero]
      · by_cases h2 : 2 ≤ n.factorization p
        · exfalso
          apply hp
          refine Finset.mem_filter.mpr ⟨?_, h2⟩
          exact Finsupp.mem_support_iff.mpr (by omega)
        · rw [if_neg h2]
      · intro q hq
        have hqp : q ≠ p := fun h => hp (h ▸ hq)
        have hprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        simp [hprime.factorization, Finsupp.single_apply, hqp]
  · intro q hq
    have hprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact pow_ne_zero _ hprime.ne_zero

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R1.H1 := by
  intro h ε hε ℓ hℓ
  let C : ℕ := (∏ p ∈ (Finset.range (ℓ + 1)).filter Nat.Prime, p) ^ (ℓ + 1)
  have hC_pos : 0 < C := by
    apply pow_pos
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  have hC_fact : ∀ p : ℕ, p.Prime → p ≤ ℓ → ℓ + 1 ≤ C.factorization p := by
    intro p hp hpl
    have hp_mem : p ∈ (Finset.range (ℓ + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    have hdvd : p ^ (ℓ + 1) ∣ C :=
      pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hp_mem) (ℓ + 1)
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hC_pos.ne').mpr hdvd p
    simpa [hp.factorization_pow] using hle
  have hbound : ∀ n : ℕ, 1 ≤ n →
      Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ≤
        C * ∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m := by
    intro n hn
    set P := ∏ m ∈ Finset.Icc n (n + ℓ), m
    set Q := ∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m
    have hP_ne : P ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro m hm
      have := (Finset.mem_Icc.mp hm).1
      omega
    have hQ_pos : 0 < Q := Finset.prod_pos fun m _ => B2_pos m
    have hCQ_ne : C * Q ≠ 0 := (mul_pos hC_pos hQ_pos).ne'
    have hdvd : Erdos367.B 2 P ∣ C * Q := by
      rw [← Nat.factorization_le_iff_dvd (B2_pos P).ne' hCQ_ne]
      intro p
      rw [B2_factorization, Nat.factorization_mul hC_pos.ne' hQ_pos.ne', Finsupp.add_apply]
      rw [Nat.factorization_prod (fun m _ => (B2_pos m).ne'), Finsupp.finsetSum_apply]
      have hP_fact : P.factorization p = ∑ m ∈ Finset.Icc n (n + ℓ), m.factorization p := by
        rw [Nat.factorization_prod]
        · simp [Finsupp.finsetSum_apply]
        · intro m hm
          have := (Finset.mem_Icc.mp hm).1
          omega
      by_cases hp : p.Prime
      · by_cases hpl : p ≤ ℓ
        · have hstep : ∀ m ∈ Finset.Icc n (n + ℓ),
              m.factorization p ≤ (Erdos367.B 2 m).factorization p + 1 := by
            intro m _
            rw [B2_factorization]
            split_ifs <;> omega
          have hsum : ∑ m ∈ Finset.Icc n (n + ℓ), m.factorization p ≤
              (∑ m ∈ Finset.Icc n (n + ℓ), (Erdos367.B 2 m).factorization p) + (ℓ + 1) := by
            calc ∑ m ∈ Finset.Icc n (n + ℓ), m.factorization p
                ≤ ∑ m ∈ Finset.Icc n (n + ℓ), ((Erdos367.B 2 m).factorization p + 1) :=
                  Finset.sum_le_sum hstep
              _ = (∑ m ∈ Finset.Icc n (n + ℓ), (Erdos367.B 2 m).factorization p) +
                    (Finset.Icc n (n + ℓ)).card := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
              _ = (∑ m ∈ Finset.Icc n (n + ℓ), (Erdos367.B 2 m).factorization p) + (ℓ + 1) := by
                  rw [Nat.card_Icc]
                  omega
          have hC_p := hC_fact p hp hpl
          split_ifs
          · rw [hP_fact]; omega
          · omega
        · have huniq : ∀ m₁ ∈ Finset.Icc n (n + ℓ), ∀ m₂ ∈ Finset.Icc n (n + ℓ),
              0 < m₁.factorization p → 0 < m₂.factorization p → m₁ = m₂ := by
            intro m₁ hm₁ m₂ hm₂ h1 h2
            have hd1 : p ∣ m₁ := Nat.dvd_of_factorization_pos h1.ne'
            have hd2 : p ∣ m₂ := Nat.dvd_of_factorization_pos h2.ne'
            obtain ⟨h1l, h1r⟩ := Finset.mem_Icc.mp hm₁
            obtain ⟨h2l, h2r⟩ := Finset.mem_Icc.mp hm₂
            rcases le_total m₁ m₂ with hle | hle
            · have hsub : p ∣ m₂ - m₁ := Nat.dvd_sub hd2 hd1
              have hlt : m₂ - m₁ < p := by omega
              have hz : m₂ - m₁ = 0 := Nat.eq_zero_of_dvd_of_lt hsub hlt
              omega
            · have hsub : p ∣ m₁ - m₂ := Nat.dvd_sub hd1 hd2
              have hlt : m₁ - m₂ < p := by omega
              have hz : m₁ - m₂ = 0 := Nat.eq_zero_of_dvd_of_lt hsub hlt
              omega
          split_ifs with h2P
          · have hposP : 0 < ∑ m ∈ Finset.Icc n (n + ℓ), m.factorization p := by
              rw [← hP_fact]; omega
            obtain ⟨m0, hm0_mem, hm0_pos⟩ :
                ∃ m0 ∈ Finset.Icc n (n + ℓ), 0 < m0.factorization p := by
              by_contra hall
              push_neg at hall
              have hz : ∑ m ∈ Finset.Icc n (n + ℓ), m.factorization p = 0 :=
                Finset.sum_eq_zero fun m hm => Nat.eq_zero_of_le_zero (hall m hm)
              omega
            have hP_eq : P.factorization p = m0.factorization p := by
              rw [hP_fact]
              refine Finset.sum_eq_single m0 (fun m hm hne => ?_) (fun h => absurd hm0_mem h)
              by_contra hnz
              exact hne (huniq m hm m0 hm0_mem (Nat.pos_of_ne_zero hnz) hm0_pos)
            have hm0_ge2 : 2 ≤ m0.factorization p := by omega
            have hle_sum : (Erdos367.B 2 m0).factorization p ≤
                ∑ m ∈ Finset.Icc n (n + ℓ), (Erdos367.B 2 m).factorization p :=
              Finset.single_le_sum (f := fun m => (Erdos367.B 2 m).factorization p)
                (fun _ _ => Nat.zero_le _) hm0_mem
            rw [B2_factorization, if_pos hm0_ge2] at hle_sum
            omega
          · omega
      · rw [Nat.factorization_eq_zero_of_not_prime P hp]
        simp
    exact Nat.le_of_dvd (mul_pos hC_pos hQ_pos) hdvd
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  have hC_ev : ∀ᶠ n : ℕ in atTop, (C : ℝ) ≤ (n : ℝ) ^ (ε / 2) :=
    htend.eventually_ge_atTop (C : ℝ)
  filter_upwards [h (ε / 2) (half_pos hε) ℓ hℓ, hC_ev, eventually_ge_atTop 1] with n hn hCn hn1
  have hbn : (Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℝ) ≤
      (C : ℝ) * ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) := by
    exact_mod_cast hbound n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hC_posR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  calc ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ)
      ≤ (C : ℝ) * ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) := hbn
    _ < (C : ℝ) * (n : ℝ) ^ (2 + ε / 2) := mul_lt_mul_of_pos_left hn hC_posR
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (2 + ε / 2) :=
        mul_le_mul_of_nonneg_right hCn (by positivity)
    _ = (n : ℝ) ^ (ε / 2 + (2 + ε / 2)) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ (2 + ε) := by ring_nf
