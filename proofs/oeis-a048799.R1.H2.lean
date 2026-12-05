import OMAReductions.R_oeis_a048799_R1

-- Step oeis-a048799.R1.H2: hypothesis H2 of reduction oeis-a048799.R1
-- Credit: @anuragbhatnagar

open Finset

private lemma cube_le_eight_mul_two_pow (a : ℕ) : (a + 1) ^ 3 ≤ 8 * 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rcases lt_or_ge a 3 with h | h
    · interval_cases a <;> norm_num
    · have hstep : (a + 2) ^ 3 ≤ 2 * (a + 1) ^ 3 := by
        have h1 : 3 ≤ a := h
        nlinarith [sq_nonneg a]
      calc (a + 1 + 1) ^ 3 = (a + 2) ^ 3 := by ring
        _ ≤ 2 * (a + 1) ^ 3 := hstep
        _ ≤ 2 * (8 * 2 ^ a) := Nat.mul_le_mul_left 2 ih
        _ = 8 * 2 ^ (a + 1) := by ring

private lemma cube_le_eight_pow (a : ℕ) : (a + 1) ^ 3 ≤ 8 ^ a := by
  have h : a + 1 ≤ 2 ^ a := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      omega
  calc (a + 1) ^ 3 ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left h 3
    _ = (2 ^ 3) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 8 ^ a := by norm_num

private lemma divisors_card_cube_le (n : ℕ) (hn : 0 < n) :
    n.divisors.card ^ 3 ≤ 4096 * n := by
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hne
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hne
  rw [hcard, ← Finset.prod_pow]
  have hle :
      ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ 3 ≤
      ∏ p ∈ n.primeFactors, (if p ∈ ({2, 3, 5, 7} : Finset ℕ) then 8 else 1) * p ^ n.factorization p := by
    apply Finset.prod_le_prod'
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hsmall : p ∈ ({2, 3, 5, 7} : Finset ℕ)
    · simp only [hsmall, ↓reduceIte]
      calc (n.factorization p + 1) ^ 3 ≤ 8 * 2 ^ n.factorization p :=
            cube_le_eight_mul_two_pow _
        _ ≤ 8 * p ^ n.factorization p :=
            Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hp_prime.two_le _)
    · simp only [hsmall, ↓reduceIte, one_mul]
      have hp8 : 8 ≤ p := by
        by_contra hlt
        push Not at hlt
        have hp2 : 2 ≤ p := hp_prime.two_le
        interval_cases p
        · exact hsmall (by decide)
        · exact hsmall (by decide)
        · exact absurd hp_prime (by decide)
        · exact hsmall (by decide)
        · exact absurd hp_prime (by decide)
        · exact hsmall (by decide)
      calc (n.factorization p + 1) ^ 3 ≤ 8 ^ n.factorization p := cube_le_eight_pow _
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp8 _
  have hsplit :
      ∏ p ∈ n.primeFactors, (if p ∈ ({2, 3, 5, 7} : Finset ℕ) then 8 else 1) * p ^ n.factorization p =
      (∏ p ∈ n.primeFactors, if p ∈ ({2, 3, 5, 7} : Finset ℕ) then 8 else 1) *
      ∏ p ∈ n.primeFactors, p ^ n.factorization p := Finset.prod_mul_distrib
  have hconst : (∏ p ∈ n.primeFactors, if p ∈ ({2, 3, 5, 7} : Finset ℕ) then 8 else 1) ≤ 4096 := by
    calc ∏ p ∈ n.primeFactors, (if p ∈ ({2, 3, 5, 7} : Finset ℕ) then 8 else 1)
        = ∏ p ∈ n.primeFactors ∩ ({2, 3, 5, 7} : Finset ℕ), 8 := by
          rw [← Finset.prod_filter, Finset.filter_mem_eq_inter]
      _ ≤ ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), 8 := by
          apply Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
          intro x _ _
          decide
      _ = 4096 := by decide
  calc ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ 3
      ≤ (∏ p ∈ n.primeFactors, if p ∈ ({2, 3, 5, 7} : Finset ℕ) then 8 else 1) *
          ∏ p ∈ n.primeFactors, p ^ n.factorization p := by rw [← hsplit]; exact hle
    _ ≤ 4096 * n := by rw [hfac]; exact Nat.mul_le_mul_right n hconst

private lemma factorial_step_ineq (k : ℕ) (hk : 12 ≤ k) :
    (k + 1) ^ 3 * ((2 * k + 1) * (2 * k + 2)) ^ 3 ≤
    k ^ 3 * ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) ^ 2 := by
  have h1 : (k + 1) * (2 * k + 2) ≤ 3 * k * (k + 1) := by nlinarith
  have h2 : (2 * k + 1) ^ 3 ≤ (3 * k + 1) * (3 * k + 2) * (3 * k + 3) := by nlinarith
  have h3 : (k + 1) ^ 3 * (2 * k + 2) ^ 3 ≤ k ^ 3 * ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) := by
    have ha : (k + 1) ^ 3 * (2 * k + 2) ^ 3 = 8 * (k + 1) ^ 6 := by ring
    rw [ha]
    have hb : 8 * (k + 1) ^ 6 ≤ 27 * k ^ 6 := by
      have hc : 2 * (k + 1) ^ 2 ≤ 3 * k ^ 2 := by nlinarith
      calc 8 * (k + 1) ^ 6 = (2 * (k + 1) ^ 2) ^ 3 := by ring
        _ ≤ (3 * k ^ 2) ^ 3 := Nat.pow_le_pow_left hc 3
        _ = 27 * k ^ 6 := by ring
    have hd : 27 * k ^ 6 ≤ k ^ 3 * ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) := by
      have he : 27 * k ^ 3 ≤ (3 * k + 1) * (3 * k + 2) * (3 * k + 3) := by nlinarith
      calc 27 * k ^ 6 = k ^ 3 * (27 * k ^ 3) := by ring
        _ ≤ k ^ 3 * ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) := Nat.mul_le_mul_left _ he
    exact hb.trans hd
  calc (k + 1) ^ 3 * ((2 * k + 1) * (2 * k + 2)) ^ 3
      = ((k + 1) ^ 3 * (2 * k + 2) ^ 3) * (2 * k + 1) ^ 3 := by ring
    _ ≤ (k ^ 3 * ((3 * k + 1) * (3 * k + 2) * (3 * k + 3))) *
          ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) := Nat.mul_le_mul h3 h2
    _ = k ^ 3 * ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) ^ 2 := by ring

private lemma factorial_main_ineq (k : ℕ) (hk : 12 ≤ k) :
    (40 * k * (2 * k).factorial) ^ 3 * 4096 ≤ (3 * k).factorial ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have h2 : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    have h3 : (3 * (k + 1)).factorial =
        (3 * k + 3) * ((3 * k + 2) * ((3 * k + 1) * (3 * k).factorial)) := by
      have h1 : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have hstep := factorial_step_ineq k hk
    have hk3 : 0 < k ^ 3 := by positivity
    have hmul :
        k ^ 3 * ((40 * (k + 1) * (2 * (k + 1)).factorial) ^ 3 * 4096) ≤
        k ^ 3 * (3 * (k + 1)).factorial ^ 2 := by
      calc k ^ 3 * ((40 * (k + 1) * (2 * (k + 1)).factorial) ^ 3 * 4096)
          = ((40 * k * (2 * k).factorial) ^ 3 * 4096) *
              ((k + 1) ^ 3 * ((2 * k + 1) * (2 * k + 2)) ^ 3) := by rw [h2]; ring
        _ ≤ (3 * k).factorial ^ 2 *
              (k ^ 3 * ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) ^ 2) :=
            Nat.mul_le_mul ih hstep
        _ = k ^ 3 * (3 * (k + 1)).factorial ^ 2 := by rw [h3]; ring
    exact Nat.le_of_mul_le_mul_left hmul hk3

theorem OMA.solution : OMA.R_oeis_a048799_R1.H2 := by
  refine ⟨12, fun k hk => ?_⟩
  intro f
  have hk_pos : (0 : ℝ) < k := by positivity
  have hterm : ∀ j ∈ Ico (3 * k) (8 * k), ((2 * k).factorial : ℝ) * f j ≤ 1 / (40 * (k : ℝ)) := by
    intro j hj
    have hj_ge : 3 * k ≤ j := (Finset.mem_Ico.mp hj).1
    set m := (j + 1).factorial
    have hm_pos : 0 < m := Nat.factorial_pos (j + 1)
    have hm_ge : (3 * k).factorial ≤ m := Nat.factorial_le (by omega)
    have hcube : (40 * k * (2 * k).factorial * m.divisors.card) ^ 3 ≤ m ^ 3 := by
      calc (40 * k * (2 * k).factorial * m.divisors.card) ^ 3
          = (40 * k * (2 * k).factorial) ^ 3 * m.divisors.card ^ 3 := by ring
        _ ≤ (40 * k * (2 * k).factorial) ^ 3 * (4096 * m) :=
            Nat.mul_le_mul_left _ (divisors_card_cube_le m hm_pos)
        _ = ((40 * k * (2 * k).factorial) ^ 3 * 4096) * m := by ring
        _ ≤ (3 * k).factorial ^ 2 * m := Nat.mul_le_mul_right m (factorial_main_ineq k hk)
        _ ≤ m ^ 2 * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hm_ge 2)
        _ = m ^ 3 := by ring
    have hnat : 40 * k * (2 * k).factorial * m.divisors.card ≤ m := by
      by_contra hgt
      push Not at hgt
      have : m ^ 3 < (40 * k * (2 * k).factorial * m.divisors.card) ^ 3 :=
        Nat.pow_lt_pow_left hgt (by decide)
      omega
    have hdiff : (m.divisors.card - j.factorial.divisors.card : ℕ) ≤ m.divisors.card :=
      Nat.sub_le _ _
    have hnat' : 40 * k * (2 * k).factorial * (m.divisors.card - j.factorial.divisors.card) ≤ m :=
      (Nat.mul_le_mul_left _ hdiff).trans hnat
    have hreal : ((40 * k * (2 * k).factorial * (m.divisors.card - j.factorial.divisors.card) : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hnat'
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have h40k_pos : (0 : ℝ) < 40 * (k : ℝ) := by positivity
    dsimp only [f]
    rw [← mul_div_assoc, div_le_div_iff₀ hm_rpos h40k_pos]
    push_cast at hreal
    linarith
  calc ((2 * k).factorial : ℝ) * ∑ j ∈ Ico (3 * k) (8 * k), f j
      = ∑ j ∈ Ico (3 * k) (8 * k), ((2 * k).factorial : ℝ) * f j := Finset.mul_sum _ _ _
    _ ≤ ∑ _j ∈ Ico (3 * k) (8 * k), (1 / (40 * (k : ℝ))) := Finset.sum_le_sum hterm
    _ = ((Ico (3 * k) (8 * k)).card : ℝ) * (1 / (40 * (k : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((5 * k : ℕ) : ℝ) * (1 / (40 * (k : ℝ))) := by
        rw [Nat.card_Ico]
        have hsub : 8 * k - 3 * k = 5 * k := by omega
        rw [hsub]
    _ = 1 / 8 := by
        push_cast
        field_simp
        ring
