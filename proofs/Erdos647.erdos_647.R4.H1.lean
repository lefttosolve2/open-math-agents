import OMAReductions.R_Erdos647_erdos_647_R4

/-!
Proof of `Erdos647.erdos_647.R4.H1`:
for all `m : ℕ`, `(σ 0 m) ^ 6 ≤ 139 ^ 6 * m`, via the multiplicative
prime-power bound on the 18 primes below `67`.
-/

open ArithmeticFunction.sigma

private def smallPrimes : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}

private def primeCap (p : ℕ) : ℚ :=
  if p = 2 then 531441 / 256
  else if p = 3 then 15625 / 81
  else if p = 5 then 4096 / 125
  else if p = 7 then 729 / 49
  else if p = 11 then 729 / 121
  else if p ∈ smallPrimes then 64 / (p : ℚ)
  else 1

private lemma one_le_primeCap (p : ℕ) : (1 : ℚ) ≤ primeCap p := by
  unfold primeCap
  split_ifs with h2 h3 h5 h7 h11 hsp
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton] at hsp
    rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact le_rfl

private lemma tail_step_nat {p k0 : ℕ}
    (hstep : ∀ k, k0 ≤ k → (k + 2) ^ 6 ≤ p * (k + 1) ^ 6) :
    ∀ k, k0 ≤ k → (k + 1) ^ 6 * p ^ k0 ≤ (k0 + 1) ^ 6 * p ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    calc
      (k + 1 + 1) ^ 6 * p ^ k0 = (k + 2) ^ 6 * p ^ k0 := rfl
      _ ≤ (p * (k + 1) ^ 6) * p ^ k0 := Nat.mul_le_mul_right _ (hstep k hk)
      _ = p * ((k + 1) ^ 6 * p ^ k0) := by ring
      _ ≤ p * ((k0 + 1) ^ 6 * p ^ k) := Nat.mul_le_mul_left p ih
      _ = (k0 + 1) ^ 6 * p ^ (k + 1) := by rw [pow_succ]; ring

private lemma step_ge_12 {p : ℕ} (hp : 12 ≤ p) (k : ℕ) (hk : 1 ≤ k) :
    (k + 2) ^ 6 ≤ p * (k + 1) ^ 6 := by
  have h1 : 2 * (k + 2) ≤ 3 * (k + 1) := by omega
  have h2 : (2 * (k + 2)) ^ 6 ≤ (3 * (k + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
  have h3 : 64 * (k + 2) ^ 6 ≤ 729 * (k + 1) ^ 6 := by
    simpa [mul_pow] using h2
  have h4 : 729 * (k + 1) ^ 6 ≤ 64 * 12 * (k + 1) ^ 6 :=
    Nat.mul_le_mul_right _ (by decide)
  have h5 : (k + 2) ^ 6 ≤ 12 * (k + 1) ^ 6 := by nlinarith
  exact h5.trans (Nat.mul_le_mul_right _ hp)

private lemma prime_pow_le_cap (p k : ℕ) (hp : p.Prime) :
    ((k + 1 : ℚ) ^ 6) / ((p : ℚ) ^ k) ≤ primeCap p := by
  have hp_pos : (0 : ℚ) < (p : ℚ) ^ k := pow_pos (Nat.cast_pos.mpr hp.pos) k
  by_cases hlt : p < 67
  · have hmem : p ∈ smallPrimes := by
      interval_cases p <;> first | exact (absurd hp (by decide)) | decide
    by_cases h2 : p = 2
    · subst h2
      have hcap : primeCap 2 = 531441 / 256 := by unfold primeCap; norm_num
      rw [hcap, div_le_div_iff₀ hp_pos (by norm_num)]
      have hnat : (k + 1) ^ 6 * 256 ≤ 531441 * 2 ^ k := by
        by_cases hk : k ≤ 8
        · interval_cases k <;> norm_num
        · have hge : 8 ≤ k := by omega
          have hstep : ∀ j, 8 ≤ j → (j + 2) ^ 6 ≤ 2 * (j + 1) ^ 6 := by
            intro j hj
            have h1 : 9 * (j + 2) ≤ 10 * (j + 1) := by omega
            have h2' : (9 * (j + 2)) ^ 6 ≤ (10 * (j + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
            have h3' : 531441 * (j + 2) ^ 6 ≤ 1000000 * (j + 1) ^ 6 := by simpa [mul_pow] using h2'
            omega
          exact tail_step_nat hstep k hge
      exact_mod_cast hnat
    · by_cases h3 : p = 3
      · subst h3
        have hcap : primeCap 3 = 15625 / 81 := by unfold primeCap; norm_num
        rw [hcap, div_le_div_iff₀ hp_pos (by norm_num)]
        have hnat : (k + 1) ^ 6 * 81 ≤ 15625 * 3 ^ k := by
          by_cases hk : k ≤ 4
          · interval_cases k <;> norm_num
          · have hge : 4 ≤ k := by omega
            have hstep : ∀ j, 4 ≤ j → (j + 2) ^ 6 ≤ 3 * (j + 1) ^ 6 := by
              intro j hj
              have h1 : 5 * (j + 2) ≤ 6 * (j + 1) := by omega
              have h2' : (5 * (j + 2)) ^ 6 ≤ (6 * (j + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
              have h3' : 15625 * (j + 2) ^ 6 ≤ 46656 * (j + 1) ^ 6 := by simpa [mul_pow] using h2'
              omega
            exact tail_step_nat hstep k hge
        exact_mod_cast hnat
      · by_cases h5 : p = 5
        · subst h5
          have hcap : primeCap 5 = 4096 / 125 := by unfold primeCap; norm_num
          rw [hcap, div_le_div_iff₀ hp_pos (by norm_num)]
          have hnat : (k + 1) ^ 6 * 125 ≤ 4096 * 5 ^ k := by
            by_cases hk : k ≤ 3
            · interval_cases k <;> norm_num
            · have hge : 3 ≤ k := by omega
              have hstep : ∀ j, 3 ≤ j → (j + 2) ^ 6 ≤ 5 * (j + 1) ^ 6 := by
                intro j hj
                have h1 : 4 * (j + 2) ≤ 5 * (j + 1) := by omega
                have h2' : (4 * (j + 2)) ^ 6 ≤ (5 * (j + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
                have h3' : 4096 * (j + 2) ^ 6 ≤ 15625 * (j + 1) ^ 6 := by simpa [mul_pow] using h2'
                omega
              exact tail_step_nat hstep k hge
          exact_mod_cast hnat
        · by_cases h7 : p = 7
          · subst h7
            have hcap : primeCap 7 = 729 / 49 := by unfold primeCap; norm_num
            rw [hcap, div_le_div_iff₀ hp_pos (by norm_num)]
            have hnat : (k + 1) ^ 6 * 49 ≤ 729 * 7 ^ k := by
              by_cases hk : k ≤ 2
              · interval_cases k <;> norm_num
              · have hge : 2 ≤ k := by omega
                have hstep : ∀ j, 2 ≤ j → (j + 2) ^ 6 ≤ 7 * (j + 1) ^ 6 := by
                  intro j hj
                  have h1 : 3 * (j + 2) ≤ 4 * (j + 1) := by omega
                  have h2' : (3 * (j + 2)) ^ 6 ≤ (4 * (j + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
                  have h3' : 729 * (j + 2) ^ 6 ≤ 4096 * (j + 1) ^ 6 := by simpa [mul_pow] using h2'
                  omega
                exact tail_step_nat hstep k hge
            exact_mod_cast hnat
          · by_cases h11 : p = 11
            · subst h11
              have hcap : primeCap 11 = 729 / 121 := by unfold primeCap; norm_num
              rw [hcap, div_le_div_iff₀ hp_pos (by norm_num)]
              have hnat : (k + 1) ^ 6 * 121 ≤ 729 * 11 ^ k := by
                by_cases hk : k ≤ 2
                · interval_cases k <;> norm_num
                · have hge : 2 ≤ k := by omega
                  have hstep : ∀ j, 2 ≤ j → (j + 2) ^ 6 ≤ 11 * (j + 1) ^ 6 := by
                    intro j hj
                    have h1 : 3 * (j + 2) ≤ 4 * (j + 1) := by omega
                    have h2' : (3 * (j + 2)) ^ 6 ≤ (4 * (j + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
                    have h3' : 729 * (j + 2) ^ 6 ≤ 4096 * (j + 1) ^ 6 := by simpa [mul_pow] using h2'
                    omega
                  exact tail_step_nat hstep k hge
              exact_mod_cast hnat
            · have hp13 : 13 ≤ p := by
                simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton] at hmem
                omega
              have hcap : primeCap p = 64 / (p : ℚ) := by
                unfold primeCap
                simp [h2, h3, h5, h7, h11, hmem]
              rw [hcap, div_le_div_iff₀ hp_pos (Nat.cast_pos.mpr hp.pos)]
              norm_cast
              cases k with
              | zero =>
                simp only [zero_add, one_pow, one_mul, pow_zero, mul_one]
                have : p ≤ 64 := by
                  simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton] at hmem
                  omega
                omega
              | succ k' =>
                have htail := tail_step_nat (step_ge_12 (by omega : 12 ≤ p)) (k' + 1) (by omega)
                simpa using htail
  · have hp67 : 67 ≤ p := by omega
    have hnotmem : p ∉ smallPrimes := by
      simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcap : primeCap p = 1 := by
      unfold primeCap
      simp [show p ≠ 2 by omega, show p ≠ 3 by omega, show p ≠ 5 by omega,
        show p ≠ 7 by omega, show p ≠ 11 by omega, hnotmem]
    rw [hcap, div_le_one hp_pos]
    norm_cast
    cases k with
    | zero => simp
    | succ k' =>
      have htail := tail_step_nat (step_ge_12 (by omega : 12 ≤ p)) (k' + 1) (by omega)
      have h64 : 64 * p ^ (k' + 1) ≤ p * p ^ (k' + 1) := Nat.mul_le_mul_right _ (by omega)
      have hmul : (k' + 1 + 1) ^ 6 * p ≤ p * p ^ (k' + 1) := by
        simpa using htail.trans h64
      exact Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using hmul) hp.pos

private lemma prod_smallPrimes_cap : (∏ p ∈ smallPrimes, primeCap p) ≤ (139 : ℚ) ^ 6 := by
  simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton, primeCap]
  norm_num

private lemma one_le_prod_rat {s : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ x ∈ s, (1 : ℚ) ≤ f x) :
    (1 : ℚ) ≤ ∏ x ∈ s, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih (fun x hx => hf x (Finset.mem_cons_of_mem hx))
    nlinarith

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R4.H1 := by
  intro m
  by_cases hm : m = 0
  · subst hm; simp
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hsig : σ 0 m = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
    rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hm]
  have hmprod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
    Nat.prod_primeFactors_pow_factorization hm
  have hq : ((σ 0 m : ℚ) ^ 6) / (m : ℚ) ≤ (139 : ℚ) ^ 6 := by
    have hnum : ((σ 0 m : ℚ) ^ 6) = ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℚ) ^ 6) := by
      rw [hsig]
      push_cast
      rw [Finset.prod_pow]
    have hden : (m : ℚ) = ∏ p ∈ m.primeFactors, ((p : ℚ) ^ m.factorization p) := by
      conv_lhs => rw [hmprod]
      push_cast
      rfl
    have hrewrite : ((σ 0 m : ℚ) ^ 6) / (m : ℚ) =
        ∏ p ∈ m.primeFactors, (((m.factorization p + 1 : ℚ) ^ 6) / ((p : ℚ) ^ m.factorization p)) := by
      rw [hnum, hden, Finset.prod_div_distrib]
    rw [hrewrite]
    calc
      ∏ p ∈ m.primeFactors, (((m.factorization p + 1 : ℚ) ^ 6) / ((p : ℚ) ^ m.factorization p))
        ≤ ∏ p ∈ m.primeFactors, primeCap p := by
          refine Finset.prod_le_prod ?_ (fun p hp => prime_pow_le_cap p (m.factorization p)
            (Nat.prime_of_mem_primeFactors hp))
          intro p _
          exact div_nonneg (by positivity) (by positivity)
      _ ≤ ∏ p ∈ m.primeFactors ∪ smallPrimes, primeCap p := by
          rw [← Finset.prod_sdiff Finset.subset_union_left]
          have h1 : (1 : ℚ) ≤ ∏ p ∈ (m.primeFactors ∪ smallPrimes) \ m.primeFactors, primeCap p :=
            one_le_prod_rat (fun p _ => one_le_primeCap p)
          have h2 : (0 : ℚ) ≤ ∏ p ∈ m.primeFactors, primeCap p :=
            Finset.prod_nonneg (fun p _ => le_trans zero_le_one (one_le_primeCap p))
          nlinarith
      _ = ∏ p ∈ smallPrimes, primeCap p := by
          refine (Finset.prod_subset Finset.subset_union_right ?_).symm
          intro p _ hpnot
          have hne2 : p ≠ 2 := fun h => hpnot (by subst h; decide)
          have hne3 : p ≠ 3 := fun h => hpnot (by subst h; decide)
          have hne5 : p ≠ 5 := fun h => hpnot (by subst h; decide)
          have hne7 : p ≠ 7 := fun h => hpnot (by subst h; decide)
          have hne11 : p ≠ 11 := fun h => hpnot (by subst h; decide)
          unfold primeCap
          simp [hne2, hne3, hne5, hne7, hne11, hpnot]
      _ ≤ (139 : ℚ) ^ 6 := prod_smallPrimes_cap
  have hmul : (σ 0 m : ℚ) ^ 6 ≤ (139 : ℚ) ^ 6 * (m : ℚ) := (div_le_iff₀ hm_pos).mp hq
  exact_mod_cast hmul
