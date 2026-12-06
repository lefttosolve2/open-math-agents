import OMAReductions.R_Erdos961_erdos_961_variants_erdos_upper_bound_R1

/-!
# Proof of `Erdos961.erdos_961.variants.erdos_upper_bound.R1.H1`

Chebyshev's upper bound `π(k) ≤ 1.4 * k / log k` for all sufficiently large `k`,
proved via `ϑ(m) ≤ m * log 4` (using `choose (2n) n ≤ 4^n` and `choose (2n+1) n ≤ 4^n`)
and splitting primes at `k ^ (199 / 200)`.
-/

namespace OMA.Erdos961Chebyshev

open Finset Real Filter

private def theta (m : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE m, Real.log p

private lemma choose_two_mul_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := by
  have h1 : Nat.choose (2 * n) n ≤ ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose, show 2 ^ (2 * n) = 4 ^ n by rw [pow_mul]; norm_num] at h1
  exact h1

private lemma choose_two_mul_succ_le_four_pow (n : ℕ) : Nat.choose (2 * n + 1) n ≤ 4 ^ n := by
  have hsymm : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
    rw [Nat.choose_symm_eq (by omega)]
    congr 1; omega
  have h2 : 2 * Nat.choose (2 * n + 1) n =
      Nat.choose (2 * n + 1) n + Nat.choose (2 * n + 1) (n + 1) := by omega
  have hsum : Nat.choose (2 * n + 1) n + Nat.choose (2 * n + 1) (n + 1) ≤
      ∑ k ∈ Finset.range (2 * n + 2), Nat.choose (2 * n + 1) k := by
    have hsub : ({n, n + 1} : Finset ℕ) ⊆ Finset.range (2 * n + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega)] at hle
    exact hle
  rw [Nat.sum_range_choose, show 2 ^ (2 * n + 1) = 2 * 4 ^ n by
    rw [pow_succ', pow_mul]; norm_num] at hsum
  omega

private lemma prod_primes_Ioc_dvd_choose {a b : ℕ} (ha : a ≤ b) (hb : b ≤ 2 * a) :
    ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, p ∣ Nat.choose b a := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_Ioc := Finset.mem_Ioc.mp hp_mem.1
    have hp_prime := hp_mem.2
    have hdvd_fact : p ∣ b.factorial := hp_prime.dvd_factorial.mpr hp_Ioc.2
    have hndvd_a : ¬ p ∣ a.factorial := by
      rw [hp_prime.dvd_factorial]; omega
    have hndvd_ba : ¬ p ∣ (b - a).factorial := by
      rw [hp_prime.dvd_factorial]; omega
    have hmul : a.factorial * (b - a).factorial * Nat.choose b a = b.factorial := by
      rw [mul_assoc, Nat.choose_symm_add, add_tsub_cancel_of_le ha]
      exact Nat.choose_mul_factorial_mul_factorial ha
    rw [← hmul] at hdvd_fact
    rcases hp_prime.dvd_mul.mp hdvd_fact with h1 | h2
    · rcases hp_prime.dvd_mul.mp h1 with h1a | h1b
      · exact (hndvd_a h1a).elim
      · exact (hndvd_ba h1b).elim
    · exact h2

private lemma theta_sub_le_of_choose {a b n : ℕ} (ha : a ≤ b) (hb : b ≤ 2 * a)
    (hchoose : Nat.choose b a ≤ 4 ^ n) :
    theta b - theta a ≤ n * Real.log 4 := by
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono ha
  have hsdiff : Nat.primesLE b \ Nat.primesLE a = (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    tauto
  have hdiff : theta b - theta a = ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log p := by
    unfold theta
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff]
  rw [hdiff]
  have hprod_pos : (0 : ℝ) < ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  have hprod_le : ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ) ≤ (4 : ℝ) ^ n := by
    have hdvd := prod_primes_Ioc_dvd_choose ha hb
    have hpos : 0 < Nat.choose b a := Nat.choose_pos ha
    exact_mod_cast (Nat.le_of_dvd hpos hdvd).trans hchoose
  have hlog : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log p =
      Real.log (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ)) := by
    rw [Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos.ne'
  rw [hlog]
  calc Real.log (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ))
      ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hprod_le
    _ = n * Real.log 4 := Real.log_pow 4 n

private lemma theta_le (m : ℕ) : theta m ≤ m * Real.log 4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | m
    · simp [theta, Nat.primesLE_zero]
    · simp [theta, Nat.primesLE_one]
      positivity
    · have hm2 : 2 ≤ m + 2 := by omega
      by_cases heven : (m + 2) % 2 = 0
      · set n := (m + 2) / 2
        have hn_eq : 2 * n = m + 2 := by omega
        have hn_lt : n < m + 2 := by omega
        have ih_n := ih n hn_lt
        have hdiff := theta_sub_le_of_choose (a := n) (b := 2 * n) (n := n)
          (by omega) (by omega) (choose_two_mul_le_four_pow n)
        rw [hn_eq] at hdiff
        have hcast : ((m + 2 : ℕ) : ℝ) = (n : ℝ) + (n : ℝ) := by exact_mod_cast (by omega : m + 2 = n + n)
        linarith
      · set n := (m + 1) / 2
        have hn_eq : 2 * n + 1 = m + 2 := by omega
        have hn1_lt : n + 1 < m + 2 := by omega
        have ih_n1 := ih (n + 1) hn1_lt
        have hdiff := theta_sub_le_of_choose (a := n + 1) (b := 2 * n + 1) (n := n)
          (by omega) (by omega) (by
            rw [Nat.choose_symm_eq (by omega)]
            have : 2 * n + 1 - (n + 1) = n := by omega
            rw [this]
            exact choose_two_mul_succ_le_four_pow n)
        rw [hn_eq] at hdiff
        have hcast : ((m + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + (n : ℝ) := by
          exact_mod_cast (by omega : m + 2 = (n + 1) + n)
        linarith

end OMA.Erdos961Chebyshev

theorem OMA.solution : OMA.R_Erdos961_erdos_961_variants_erdos_upper_bound_R1.H1 := by
  -- Use Real.log 4 < 1.3863 < 1.39, split at y = ⌊(k : ℝ) ^ (199 / 200 : ℝ)⌋₊
  have hlog4_lt : Real.log 4 < 1.387 := by
    -- Real.log 4 = 2 * Real.log 2; Real.log_two_lt_d9 : Real.log 2 < 0.6931471808
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  -- (k : ℝ) ^ (199 / 200) * Real.log k / k → 0 as k → ∞
  have h_small : ∀ᶠ k : ℕ in Filter.atTop,
      (k : ℝ) ^ (199 / 200 : ℝ) * Real.log k ≤ 0.004 * (k : ℝ) := by
    have ht : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 200 : ℝ)) Filter.atTop (nhds 0) :=
      Real.tendsto_log_div_rpow_atTop (1 / 200 : ℝ) (by norm_num)
    have ht_nat := ht.comp tendsto_natCast_atTop_atTop
    filter_upwards [ht_nat.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 0.004)),
        Filter.eventually_ge_atTop 2] with k hk hk2
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : Real.log k / (k : ℝ) ^ (1 / 200 : ℝ) < 0.004 := hk
    have hrpow : (k : ℝ) ^ (199 / 200 : ℝ) * (k : ℝ) ^ (1 / 200 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]
      norm_num
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hk_pos _)] at h1
    calc (k : ℝ) ^ (199 / 200 : ℝ) * Real.log k
        ≤ (k : ℝ) ^ (199 / 200 : ℝ) * (0.004 * (k : ℝ) ^ (1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1.le (Real.rpow_nonneg hk_pos.le _)
      _ = 0.004 * ((k : ℝ) ^ (199 / 200 : ℝ) * (k : ℝ) ^ (1 / 200 : ℝ)) := by ring
      _ = 0.004 * (k : ℝ) := by rw [hrpow]
  have h_log_large : ∀ᶠ k : ℕ in Filter.atTop, (1000 : ℝ) ≤ Real.log k :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1000
  filter_upwards [h_small, h_log_large, Filter.eventually_ge_atTop 1000] with k hk_small hk_log1000 hk1000
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos : 0 < Real.log k := by linarith
  let y : ℕ := Nat.floor ((k : ℝ) ^ (199 / 200 : ℝ))
  have hy_gt : (k : ℝ) ^ (199 / 200 : ℝ) - 1 < y := Nat.sub_one_lt_floor _
  have hy_le_rpow : (y : ℝ) ≤ (k : ℝ) ^ (199 / 200 : ℝ) := Nat.floor_le (by positivity)
  have hk_rpow_ge : (10 : ℝ) < (k : ℝ) ^ (199 / 200 : ℝ) := by
    have h1 : (1000 : ℝ) ^ (199 / 200 : ℝ) ≤ (k : ℝ) ^ (199 / 200 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hk1000) (by norm_num)
    have h2 : (10 : ℝ) < (1000 : ℝ) ^ (199 / 200 : ℝ) := by
      rw [show (10 : ℝ) = (1000 : ℝ) ^ (1 / 3 : ℝ) by
        rw [← Real.rpow_natCast (10 : ℝ) 3]
        norm_num
        rw [← Real.rpow_mul (by norm_num)]
        norm_num]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    linarith
  have hpi_split : (Nat.primeCounting k : ℝ) ≤ (y : ℝ) +
      (OMA.Erdos961Chebyshev.theta k) / Real.log y := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hsub : Nat.primesLE k = Nat.primesLE y ∪ (Finset.Ioc y k).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      omega
    have hcard_le : (Nat.primesLE k).card ≤ (Nat.primesLE y).card + ((Finset.Ioc y k).filter Nat.Prime).card := by
      rw [hsub]
      exact Finset.card_union_le _ _
    have hy_card : (Nat.primesLE y).card ≤ y := by
      have : Nat.primesLE y ⊆ Finset.Icc 1 y := by
        intro p hp
        rw [Nat.mem_primesLE] at hp
        exact Finset.mem_Icc.mpr ⟨hp.2.pos, hp.1⟩
      exact (Finset.card_le_card this).trans (by simp)
    have hlog_y_pos : 0 < Real.log y := by
      apply Real.log_pos
      linarith
    have hsum_ge : ((Finset.Ioc y k).filter Nat.Prime).card * Real.log y ≤
        OMA.Erdos961Chebyshev.theta k := by
      have h1 : ((Finset.Ioc y k).filter Nat.Prime).card * Real.log y =
          ∑ _p ∈ (Finset.Ioc y k).filter Nat.Prime, Real.log y := by simp
      have h2 : ∑ _p ∈ (Finset.Ioc y k).filter Nat.Prime, Real.log y ≤
          ∑ p ∈ (Finset.Ioc y k).filter Nat.Prime, Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp_lt := (Finset.mem_Ioc.mp hp_mem.1).1
        apply Real.log_le_log (by linarith : (0 : ℝ) < y)
        exact_mod_cast hp_lt.le
      have h3 : ∑ p ∈ (Finset.Ioc y k).filter Nat.Prime, Real.log p ≤ OMA.Erdos961Chebyshev.theta k := by
        unfold OMA.Erdos961Chebyshev.theta
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have hp_mem := Finset.mem_filter.mp hp
          exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp hp_mem.1).2, hp_mem.2⟩
        · intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos.le)
      linarith
    have hdiv_le : (((Finset.Ioc y k).filter Nat.Prime).card : ℝ) ≤
        OMA.Erdos961Chebyshev.theta k / Real.log y :=
      (le_div_iff₀ hlog_y_pos).mpr hsum_ge
    have hcast : ((Nat.primesLE k).card : ℝ) ≤
        ((Nat.primesLE y).card : ℝ) + (((Finset.Ioc y k).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  have hy_ge_09 : 0.9 * (k : ℝ) ^ (199 / 200 : ℝ) ≤ (y : ℝ) := by linarith
  have hlog_y_ge : 0.994 * Real.log k ≤ Real.log y := by
    have h1 : Real.log (0.9 * (k : ℝ) ^ (199 / 200 : ℝ)) ≤ Real.log y :=
      Real.log_le_log (by positivity) hy_ge_09
    have h2 : Real.log (0.9 * (k : ℝ) ^ (199 / 200 : ℝ)) =
        Real.log 0.9 + (199 / 200 : ℝ) * Real.log k := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hk_pos _).ne', Real.log_rpow hk_pos]
    have hlog09 : -1 ≤ Real.log 0.9 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      have := Real.exp_neg_one_lt_d9
      linarith
    linarith
  have htheta_le : OMA.Erdos961Chebyshev.theta k ≤ (k : ℝ) * 1.387 := by
    have := OMA.Erdos961Chebyshev.theta_le k
    nlinarith [show (0 : ℝ) ≤ k by positivity]
  have hterm1 : (y : ℝ) ≤ 0.004 * (k : ℝ) / Real.log k := by
    rw [le_div_iff₀ hlog_pos]
    calc (y : ℝ) * Real.log k ≤ (k : ℝ) ^ (199 / 200 : ℝ) * Real.log k :=
          mul_le_mul_of_nonneg_right hy_le_rpow hlog_pos.le
      _ ≤ 0.004 * (k : ℝ) := hk_small
  have hterm2 : OMA.Erdos961Chebyshev.theta k / Real.log y ≤ 1.396 * (k : ℝ) / Real.log k := by
    have hlog_y_pos : 0 < Real.log y := by linarith
    calc OMA.Erdos961Chebyshev.theta k / Real.log y
        ≤ ((k : ℝ) * 1.387) / (0.994 * Real.log k) :=
          div_le_div₀ (by positivity) htheta_le (by positivity) hlog_y_ge
      _ = (1.387 / 0.994) * ((k : ℝ) / Real.log k) := by ring
      _ ≤ 1.396 * ((k : ℝ) / Real.log k) := by
          apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1.396 * (k : ℝ) / Real.log k := by ring
  linarith
