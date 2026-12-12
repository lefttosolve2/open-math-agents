import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1
-- Credit: @NathanNT

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17eb7c7b9c1d9d06639a175676aaad3653a6e905/proofs/Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R1.H1.lean#L9-L390
-- Robert Leshner (@rleshner), with AI assistance, through band_recip_lb.
open Finset

private lemma pow_le_three_pow_mul_fact (n : ℕ) :
    (n : ℝ) ^ n ≤ (3 : ℝ) ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · norm_num
    · have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hratio : ((m + 2 : ℝ) / (m + 1 : ℝ)) ^ (m + 1) ≤ (3 : ℝ) := by
        have h1 : (m + 2 : ℝ) / (m + 1 : ℝ) = 1 + 1 / (m + 1 : ℝ) := by field_simp; ring
        rw [h1]
        have h2 : (1 + 1 / (m + 1 : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
          calc (1 + 1 / (m + 1 : ℝ)) ^ (m + 1)
              ≤ (Real.exp (1 / (m + 1 : ℝ))) ^ (m + 1) := by
                gcongr
                linarith [Real.add_one_le_exp (1 / (m + 1 : ℝ))]
            _ = Real.exp (((m + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℝ))) := by
                rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by
                congr 1; push_cast; field_simp
        linarith [Real.exp_one_lt_d9]
      have hstep : ((m + 2 : ℝ)) ^ (m + 1) ≤ 3 * ((m + 1 : ℝ)) ^ (m + 1) := by
        have hpos : (0 : ℝ) < ((m + 1 : ℝ)) ^ (m + 1) := by positivity
        rw [div_pow, div_le_iff₀ hpos] at hratio
        exact hratio
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (m + 2 : ℝ) := by push_cast; ring
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; ring
      rw [hcast, pow_succ, Nat.factorial_succ]
      push_cast
      rw [hcast1] at ih
      calc (m + 2 : ℝ) ^ (m + 1) * (m + 2 : ℝ)
          ≤ (3 * (m + 1 : ℝ) ^ (m + 1)) * (m + 2 : ℝ) := by gcongr
        _ ≤ (3 * ((3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))) * (m + 2 : ℝ) := by gcongr
        _ = (3 : ℝ) ^ (m + 1 + 1) * ((m + 1 + 1 : ℝ) * ((m + 1).factorial : ℝ)) := by
            ring

private lemma fact_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma log_fact_eq_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, (padicValNat p n.factorial : ℝ) * Real.log p := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ n.factorial.primeFactors, (p : ℝ) ^ (n.factorial.factorization p) := by
    have h := Nat.factorization_prod_pow_eq_self hne
    rw [Finsupp.prod] at h
    have h' : (n.factorial : ℝ) =
        ((∏ p ∈ n.factorial.factorization.support, p ^ n.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    rw [h', Nat.support_factorization, Nat.cast_prod]
    exact prod_congr rfl (fun p _ => by push_cast; rfl)
  rw [hprod, Real.log_prod]
  · have hpf : n.factorial.primeFactors = (Icc 1 n).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primeFactors, mem_filter, mem_Icc, ne_eq, hne, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hp, hdvd⟩
        exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hdvd⟩, hp⟩
      · rintro ⟨⟨_, hpn⟩, hp⟩
        exact ⟨hp, (hp.dvd_factorial).mpr hpn⟩
    rw [hpf]
    refine sum_congr rfl (fun p hp => ?_)
    have hprime : p.Prime := (mem_filter.mp hp).2
    rw [Real.log_pow, Nat.factorization_def n.factorial hprime]
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hprime.ne_zero)

private lemma sum_geom_linear_le (K : ℕ) :
    ∑ j ∈ range K, ((j + 1 : ℝ) / (2 : ℝ) ^ j) ≤ 4 := by
  have h : ∀ k : ℕ, ∑ j ∈ range k, ((j + 1 : ℝ) / (2 : ℝ) ^ j) =
      4 - (k + 2 : ℝ) / (2 : ℝ) ^ (k - 1) ∨ k = 0 := by
    intro k
    induction k with
    | zero => exact Or.inr rfl
    | succ m ih =>
      left
      rcases m with _ | r
      · simp; norm_num
      · rcases ih with hih | h0
        · rw [sum_range_succ, hih]
          have hpow : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
          simp only [Nat.add_sub_cancel]
          rw [hpow]
          push_cast
          field_simp
          ring
        · omega
  rcases h K with hK | rfl
  · rw [hK]
    have hnn : (0 : ℝ) ≤ (K + 2 : ℝ) / (2 : ℝ) ^ (K - 1) := by positivity
    linarith
  · simp

private lemma sum_log_div_p_mul_pred_le (n : ℕ) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 * Real.log 2 := by
  let K := Nat.log 2 n + 1
  have hmaps : ∀ p ∈ (Icc 1 n).filter Nat.Prime, Nat.log 2 p ∈ range K := by
    intro p hp
    rw [mem_range]
    have hpn : p ≤ n := (mem_Icc.mp (mem_filter.mp hp).1).2
    exact Nat.lt_succ_of_le (Nat.log_mono_right hpn)
  have hsplit := sum_fiberwise_of_maps_to (g := fun p => Nat.log 2 p)
    (f := fun p => Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) hmaps
  rw [← hsplit]
  have hblock : ∀ j ∈ range K,
      ∑ p ∈ ((Icc 1 n).filter Nat.Prime).filter (fun p => Nat.log 2 p = j),
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      2 * Real.log 2 * ((j + 1 : ℝ) / (2 : ℝ) ^ j) := by
    intro j _
    let S := ((Icc 1 n).filter Nat.Prime).filter (fun p => Nat.log 2 p = j)
    by_cases h0 : j = 0
    · subst h0
      have hSe : S = ∅ := by
        ext p
        simp only [S, mem_filter, mem_Icc, notMem_empty, iff_false, not_and]
        intro ⟨_, hp⟩ hlog
        have : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp.two_le)
        omega
      change ∑ p ∈ S, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ _
      rw [hSe, sum_empty]
      positivity
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero h0
      have hSsub : S ⊆ Ico (2 ^ j) (2 ^ (j + 1)) := by
        intro p hp
        have hprime : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
        have hlog : Nat.log 2 p = j := (mem_filter.mp hp).2
        rw [mem_Ico]
        exact ⟨hlog ▸ Nat.pow_log_le_self 2 hprime.ne_zero,
               hlog ▸ Nat.lt_pow_succ_log_self (by decide) p⟩
      have hScard : S.card ≤ 2 ^ j := by
        calc S.card ≤ (Ico (2 ^ j) (2 ^ (j + 1))).card := card_le_card hSsub
          _ = 2 ^ (j + 1) - 2 ^ j := Nat.card_Ico _ _
          _ = 2 ^ j := by rw [pow_succ]; omega
      have hterm : ∀ p ∈ S,
          Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
            ((j + 1 : ℝ) * Real.log 2) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1)) := by
        intro p hp
        have hmem := mem_Ico.mp (hSsub hp)
        have hp2 : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hmem.1
        have hp_lt : (p : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hmem.2
        have hppos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp2
        have hlog_le : Real.log (p : ℝ) ≤ (j + 1 : ℝ) * Real.log 2 := by
          have h1 : Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
            Real.log_le_log hppos hp_lt.le
          rw [Real.log_pow] at h1
          simpa [Nat.cast_add, Nat.cast_one] using h1
        have hpred : (2 : ℝ) ^ (j - 1) ≤ (p : ℝ) - 1 := by
          have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
          have h2pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by decide)
          have : 2 ^ (j - 1) + 1 ≤ p := by omega
          have hR : ((2 ^ (j - 1) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
          push_cast at hR
          linarith
        have hden : (2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1) ≤ (p : ℝ) * ((p : ℝ) - 1) :=
          mul_le_mul hp2 hpred (by positivity) (by positivity)
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1) := by positivity
        exact div_le_div₀ (by positivity) hlog_le hden_pos hden
      calc ∑ p ∈ S, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ _p ∈ S, ((j + 1 : ℝ) * Real.log 2) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1)) :=
            sum_le_sum hterm
        _ = (S.card : ℝ) * (((j + 1 : ℝ) * Real.log 2) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1))) := by
            simp
        _ ≤ (2 : ℝ) ^ j * (((j + 1 : ℝ) * Real.log 2) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1))) := by
            have hSc : (S.card : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hScard
            gcongr
        _ = 2 * Real.log 2 * ((j + 1 : ℝ) / (2 : ℝ) ^ j) := by
            have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
            have hne1 : (2 : ℝ) ^ j ≠ 0 := by positivity
            have hne2 : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
            field_simp
            rw [h2j]
            ring
  calc ∑ j ∈ range K, ∑ p ∈ ((Icc 1 n).filter Nat.Prime).filter (fun p => Nat.log 2 p = j),
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ j ∈ range K, 2 * Real.log 2 * ((j + 1 : ℝ) / (2 : ℝ) ^ j) := sum_le_sum hblock
    _ = 2 * Real.log 2 * ∑ j ∈ range K, ((j + 1 : ℝ) / (2 : ℝ) ^ j) := (mul_sum ..).symm
    _ ≤ 2 * Real.log 2 * 4 := by
        have := sum_geom_linear_le K
        have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
    _ = 8 * Real.log 2 := by ring

private lemma mertens_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - Real.log 3 - 8 * Real.log 2 ≤
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_lb : (n : ℝ) * Real.log n - (n : ℝ) * Real.log 3 ≤ Real.log (n.factorial : ℝ) := by
    have h1 := pow_le_three_pow_mul_fact n
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    linarith
  have hpadic_ub : ∀ p ∈ (Icc 1 n).filter Nat.Prime,
      (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    haveI : Fact p.Prime := ⟨hprime⟩
    have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega : n ≠ 0)
    have hltR : ((p - 1 : ℕ) : ℝ) * (padicValNat p n.factorial : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.one_le
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    rw [Nat.cast_sub hprime.one_le, Nat.cast_one] at hltR
    have hle1 : (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    have heq : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hsum_ub : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) +
      (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_fact_eq_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun p hp => ?_)
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hlogp : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have h := hpadic_ub p hp
    have hmul := mul_le_mul_of_nonneg_right h hlogp
    linarith [show (n : ℝ) * (Real.log p / (p : ℝ)) + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) =
      ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p by ring]
  have herr := sum_log_div_p_mul_pred_le n
  have hcomb : (n : ℝ) * (Real.log n - Real.log 3 - 8 * Real.log 2) ≤
      (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) := by
    nlinarith
  exact le_of_mul_le_mul_left hcomb hnR

private lemma mertens_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ) ≤ Real.log n + Real.log 4 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ub : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast fact_le_pow n
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hterm : ∀ p ∈ (Icc 1 n).filter Nat.Prime,
      (n : ℝ) * (Real.log p / (p : ℝ)) - Real.log p ≤ (padicValNat p n.factorial : ℝ) * Real.log p := by
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hpn : p ≤ n := (mem_Icc.mp (mem_filter.mp hp).1).2
    haveI : Fact p.Prime := ⟨hprime⟩
    have hlogp : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hdiv_le : n / p ≤ padicValNat p n.factorial := by
      rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
      have h1mem : 1 ∈ Ico 1 (Nat.log p n + 1) := by
        rw [mem_Ico]
        exact ⟨le_rfl, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hprime.one_lt (by simpa using hpn))⟩
      have hle := single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
      simpa using hle
    have hfloor : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt : n < p * (n / p + 1) := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hprime.pos
        nlinarith
      have hltR : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
      have h1 : (n : ℝ) / (p : ℝ) < ((n / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hppos).mpr (by linarith)
      linarith
    have hleR : ((n / p : ℕ) : ℝ) ≤ (padicValNat p n.factorial : ℝ) := by exact_mod_cast hdiv_le
    have hdiff : (n : ℝ) / (p : ℝ) - 1 ≤ (padicValNat p n.factorial : ℝ) := hfloor.trans hleR
    have hmul := mul_le_mul_of_nonneg_right hdiff hlogp
    linarith [show ((n : ℝ) / (p : ℝ) - 1) * Real.log p = (n : ℝ) * (Real.log p / (p : ℝ)) - Real.log p by ring]
  have hsum_lb : (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) -
      (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p) ≤ Real.log (n.factorial : ℝ) := by
    rw [log_fact_eq_sum, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum hterm
  have htheta : ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p ≤ (n : ℝ) * Real.log 4 := by
    have hprim_eq : ((primorial n : ℕ) : ℝ) = ∏ p ∈ (Icc 1 n).filter Nat.Prime, (p : ℝ) := by
      rw [primorial, Nat.cast_prod]
      refine prod_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨Nat.lt_succ_iff.mpr hle, hp⟩
    have hlog_prim : ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p = Real.log (primorial n : ℝ) := by
      rw [hprim_eq, Real.log_prod]
      intro p hp
      exact Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.ne_zero
    rw [hlog_prim]
    have h4 : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
    have hpos : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
    calc Real.log (primorial n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos h4
      _ = (n : ℝ) * Real.log 4 := by rw [Real.log_pow]
  have hcomb : (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) ≤
      (n : ℝ) * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hnR


private lemma band_recip_lb {Q r k : ℕ} (hr : 2 ^ 300 ≤ r) (hQr : Q ≤ 16 * r ^ 4)
    (hQpos : 1 ≤ Q) (hk : 1 ≤ k) :
    (24 : ℝ) / (25 * (4 + (k : ℝ)) + 1) ≤
      ∑ p ∈ (Ioc (Q * r ^ (k - 1)) (Q * r ^ k)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hr2 : 2 ≤ r := le_trans (by decide) hr
  have hrpos : 1 ≤ r := by omega
  let A := Q * r ^ (k - 1)
  let B := Q * r ^ k
  have hA1 : 1 ≤ A := Nat.mul_pos hQpos (pow_pos (by omega) _)
  have hB1 : 1 ≤ B := Nat.mul_pos hQpos (pow_pos (by omega) _)
  have hAB : A ≤ B := Nat.mul_le_mul_left Q (Nat.pow_le_pow_right (by omega) (by omega))
  have hlow := mertens_lower B hB1
  have hhigh := mertens_upper A hA1
  have hsplit : ∑ p ∈ (Icc 1 B).filter Nat.Prime, Real.log p / (p : ℝ) =
      (∑ p ∈ (Icc 1 A).filter Nat.Prime, Real.log p / (p : ℝ)) +
      (∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log p / (p : ℝ)) := by
    have hdisj : Disjoint ((Icc 1 A).filter Nat.Prime) ((Ioc A B).filter Nat.Prime) := by
      rw [disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_Icc.mp (mem_filter.mp hp1).1).2
      have h2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
      omega
    have hunion : (Icc 1 A).filter Nat.Prime ∪ (Ioc A B).filter Nat.Prime =
        (Icc 1 B).filter Nat.Prime := by
      ext p
      simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hAB⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h : p ≤ A
        · exact Or.inl ⟨⟨h1, h⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    rw [← sum_union hdisj, hunion]
  have hBeq : B = A * r := by
    dsimp [A, B]
    rw [mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega]
  have hlog_diff : Real.log (B : ℝ) - Real.log (A : ℝ) = Real.log (r : ℝ) := by
    rw [hBeq, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h1 : Real.log 3 ≤ Real.log ((2 : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1; simpa using h1
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h1 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.log_pow]; norm_num
  have hlogr : 300 * Real.log 2 ≤ Real.log (r : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ 300) ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hr)
    rw [Real.log_pow] at h1; simpa using h1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogr_pos : (0 : ℝ) < Real.log (r : ℝ) := by linarith
  have hband_log : (24 / 25 : ℝ) * Real.log (r : ℝ) ≤
      ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log p / (p : ℝ) := by
    linarith
  have hlogQ : Real.log (Q : ℝ) ≤ (4 + 1 / 25 : ℝ) * Real.log (r : ℝ) := by
    have h1 : Real.log (Q : ℝ) ≤ Real.log ((16 : ℝ) * (r : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hQr)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [this, Real.log_pow]; norm_num
    push_cast at h1
    linarith
  have hlogB : Real.log (B : ℝ) ≤ (4 + (k : ℝ) + 1 / 25 : ℝ) * Real.log (r : ℝ) := by
    have : (B : ℝ) = (Q : ℝ) * (r : ℝ) ^ k := by dsimp [B]; push_cast; rfl
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith
  have hband_ub : ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log p / (p : ℝ) ≤
      ((4 + (k : ℝ) + 1 / 25 : ℝ) * Real.log (r : ℝ)) *
        (∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum (fun p hp => ?_)
    have hple : (p : ℝ) ≤ (B : ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hlogp : Real.log (p : ℝ) ≤ (4 + (k : ℝ) + 1 / 25 : ℝ) * Real.log (r : ℝ) :=
      (Real.log_le_log hppos hple).trans hlogB
    have hdiv := div_le_div_of_nonneg_right hlogp hppos.le
    simpa [div_eq_mul_inv, mul_assoc] using hdiv
  have hden_pos : (0 : ℝ) < 25 * (4 + (k : ℝ)) + 1 := by positivity
  rw [div_le_iff₀ hden_pos]
  nlinarith

namespace RoughMass

open Finset
open scoped Classical

private def tuples (P : Finset ℕ) (u : ℕ) :=
  Fintype.piFinset (fun _ : Fin u => P)

private def val {u : ℕ} (f : Fin u → ℕ) : ℕ := ∏ i, f i

-- Fix any one representation. Primality forces each entry in every
-- representation of the same product to occur in this chosen tuple.
private lemma fibers (P : Finset ℕ) (u d : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ((tuples P u).filter fun f => val f = d).card ≤ u^u := by
  let W := (tuples P u).filter fun f => val f = d
  change W.card ≤ u ^ u
  rcases W.eq_empty_or_nonempty with h|⟨f, hf⟩
  · simp [h]
  obtain ⟨hf, feq⟩ := mem_filter.mp hf
  let S := univ.image f
  have sub : W ⊆ tuples S u := by
    intro g hg
    obtain ⟨hg, geq⟩ := mem_filter.mp hg
    apply Fintype.mem_piFinset.mpr
    intro i
    have pr := hp (g i) (Fintype.mem_piFinset.mp hg i)
    have hd : g i ∣ ∏ j, f j := by
      change g i ∣ val f
      rw [feq, ←geq]
      exact dvd_prod_of_mem g (mem_univ i)
    obtain ⟨j, _, hj⟩ := (pr.prime.dvd_finsetProd_iff f).mp hd
    exact mem_image.mpr ⟨j, mem_univ j, ((Nat.prime_dvd_prime_iff_eq pr
      (hp (f j) (Fintype.mem_piFinset.mp hf j))).mp hj).symm⟩
  refine (card_le_card sub).trans ?_
  have hS : S.card ≤ u := by
    simpa using (card_image_le (s := (univ : Finset (Fin u))) (f := f))
  unfold tuples
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left hS u

private lemma mass (P D : Finset ℕ) (u : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (maps : ∀ f ∈ tuples P u, val f ∈ D) :
    (∑ p ∈ P, (1:ℝ) / p)^u ≤ (u:ℝ)^u * ∑ d ∈ D, (1:ℝ) / d := by
  calc
    _ = ∑ f ∈ tuples P u, (1:ℝ) / val f := by
      have h := Finset.sum_prod_piFinset P (fun (_ : Fin u) (p : ℕ) => (1:ℝ)/p)
      simpa only [tuples, val, prod_const, card_univ, Fintype.card_fin,
        prod_div_distrib, one_pow, Nat.cast_prod] using h.symm
    _ = ∑ d ∈ D, ∑ _f ∈ (tuples P u).filter (fun f => val f = d), (1:ℝ) / d :=
      (Finset.sum_fiberwise_of_maps_to' maps (fun d => (1:ℝ)/d)).symm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro d _
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibers P u d hp) (by positivity)

private lemma product_in {u x T M : ℕ} (hu : 0 < u) (hx : 2 ≤ x) (hm : 0 < M) (hM : M ≤ x)
    (low : x ^ ((u+3)*u + 1) ≤ T) (high : T < x ^ ((u+2)*(u+1)))
    (f : Fin u → ℕ)
    (hf : ∀ i, x^(u+2) < f i ∧ f i ≤ x^(u+3) ∧ Nat.Prime (f i)) :
    val f < T ∧ 0 < val f ∧ 2 * val f ≤ T ∧ (val f).Coprime M ∧
    (T / val f)^u ≤ T ∧ ∀ p : ℕ, p.Prime → p ∣ val f → p^u ≤ T ∧ T < p^(u+1) := by
  have xpos : 0 < x := by omega
  have hsmall : x ^ ((u+2)*u) ≤ val f := by
    rw [pow_mul]
    simpa only [val, prod_const, card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod' (s := (univ : Finset (Fin u))) (f := fun _ => x^(u+2))
        (g := f) fun i _ => (hf i).1.le)
  have hlarge : val f ≤ x ^ ((u+3)*u) := by
    rw [pow_mul]
    simpa only [val, prod_const, card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod' (s := (univ : Finset (Fin u))) (f := f)
        (g := fun _ => x^(u+3)) fun i _ => (hf i).2.1)
  have pos := lt_of_lt_of_le (Nat.pow_pos xpos (n := (u+2)*u)) hsmall
  have twice : 2 * val f ≤ T := by
    rw [pow_succ, Nat.mul_comm] at low
    exact (Nat.mul_le_mul hx hlarge).trans low
  refine ⟨by omega, pos, twice, Nat.coprime_prod_left_iff.mpr ?_, ?_, ?_⟩
  · intro i _
    have hlt : M < f i := lt_of_le_of_lt (hM.trans (Nat.le_self_pow (by omega) x)) (hf i).1
    exact (hf i).2.2.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd hm h))
  · have hd : T / val f ≤ x^(u+2) := by
      apply le_of_mul_le_mul_right _ pos
      calc
        T / val f * val f ≤ T := Nat.div_mul_le_self _ _
        _ ≤ x^((u+2)*(u+1)) := high.le
        _ = x^(u+2) * x^((u+2)*u) := by rw [←pow_add]; congr 1; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hsmall
    have smallExp : (u+2)*u ≤ (u+3)*u+1 := by nlinarith
    refine (Nat.pow_le_pow_left hd u).trans ?_
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right xpos smallExp).trans low
  · intro p hp hpd
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff f).mp hpd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (hf i).2.2).mp hi
    constructor
    · refine (Nat.pow_le_pow_left (hf i).2.1 u).trans ?_
      rw [←pow_mul]
      exact (Nat.pow_le_pow_right xpos (Nat.le_succ _)).trans low
    · rw [pow_mul] at high
      exact high.trans_le (Nat.pow_le_pow_left (hf i).1.le _)

end RoughMass

open Finset
open scoped Classical

-- Choose x close to T^(1/h). The gap between the two powers defining
-- the prime interval leaves both a factor two and a small cofactor.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2_H1_R1.H1 := by
  intro M u hm hu
  let h := (u+3)*u+1
  let B := max (2^300) (max M (2^h))
  let C := (24:ℝ) / (25 * (4 + ((u+3 : ℕ) : ℝ)) + 1)
  have hc : 0 < C := by unfold C; positivity
  have up : (0:ℝ) < u := by exact_mod_cast hu
  refine ⟨C^u / (u:ℝ)^u, by positivity, B^h, ?_⟩
  intro T hT
  let x := Nat.nthRoot h T
  have hn : h ≠ 0 := by unfold h; omega
  have hx : B ≤ x := (Nat.le_nthRoot_iff hn).mpr hT
  have h300 : 2^300 ≤ x := (le_max_left _ _).trans hx
  have h2 : 2 ≤ x := le_trans (Nat.le_self_pow (by decide) 2) h300
  have hM : M ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hbig : 2^h ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have low : x^h ≤ T := Nat.pow_nthRoot_le_iff.mpr (Or.inl hn)
  have high : T < x ^ ((u+2)*(u+1)) := by
    calc
      T < (x+1)^h := Nat.lt_pow_nthRoot_add_one hn T
      _ ≤ (2*x)^h := Nat.pow_le_pow_left (by omega) _
      _ = 2^h * x^h := mul_pow _ _ _
      _ ≤ x * x^h := Nat.mul_le_mul_right _ hbig
      _ = x ^ ((u+2)*(u+1)) := by rw [mul_comm, ←pow_succ]; congr 1; unfold h; ring
  let P := (Ioc (x^(u+2)) (x^(u+3))).filter Nat.Prime
  have hpr : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have band : C ≤ ∑ p ∈ P, (1:ℝ)/p := by
    have hq : 1 ≤ 16*x^4 := by
      have : 0 < x := by omega
      exact Nat.mul_pos (by decide) (Nat.pow_pos this)
    simpa only [one_mul, C, P, show u+3-1 = u+2 by omega] using
      (band_recip_lb (Q := 1) (r := x) (k := u+3) h300 hq (by decide) (by omega))
  let D := (range T).filter fun d => 0 < d ∧ 2*d ≤ T ∧ d.Coprime M ∧
    (T/d)^u ≤ T ∧ ∀ p : ℕ, p.Prime → p ∣ d → p^u ≤ T ∧ T < p^(u+1)
  have maps : ∀ f ∈ RoughMass.tuples P u, RoughMass.val f ∈ D := by
    intro f hf
    have good : ∀ i, x^(u+2) < f i ∧ f i ≤ x^(u+3) ∧ Nat.Prime (f i) := by
      intro i
      obtain ⟨hi, hprime⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hf i)
      exact ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2, hprime⟩
    have hd := RoughMass.product_in hu h2 hm hM low high f good
    exact mem_filter.mpr ⟨mem_range.mpr hd.1, hd.2⟩
  apply (div_le_iff₀ (pow_pos up u)).mpr
  rw [mul_comm]
  exact (pow_le_pow_left₀ hc.le band u).trans (RoughMass.mass P D u hpr maps)
