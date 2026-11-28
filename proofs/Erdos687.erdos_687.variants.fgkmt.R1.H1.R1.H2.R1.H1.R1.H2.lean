import OMAReductions.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1
-- Credit: @carterleffen

/-!
# Admissible prime tuples and Chebyshev density on dyadic intervals

Proves `OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1.H2`:
for all sufficiently large `x`, with `r = floor((log x) ^ (1 / 5))` and
`P = {p ∈ (x / 2, x] : p prime}`,

* there exists a set `H` of `r` primes in `(r, 2 * r ^ 2]`, and
* `(1 / 10) * x / log x ≤ |P| ≤ 4 * x / log x`.

Both the lower bound on `|P|` and the existence of `r` primes in `(r ^ 2, 2 * r ^ 2] ⊆ (r, 2 * r ^ 2]`
follow from an elementary Erdos-Chebyshev central binomial coefficient lower bound on
`#((Ioc n (2 * n)).filter Nat.Prime)`. The upper bound on `|P|` follows directly from
`primorial_le_four_pow`.
-/

namespace Erdos687Thm5H2

open Finset Filter Real Nat

private lemma four_pow_le_mul_centralBinom (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * n.centralBinom := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 4 ^ n := by
    rw [Nat.sum_range_choose, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  calc 4 ^ n
      = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := hsum.symm
    _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), n.centralBinom := by
        apply Finset.sum_le_sum
        intro k _
        simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.choose_le_middle k (2 * n)
    _ = (2 * n + 1) * n.centralBinom := by simp

private lemma centralBinom_le_dyadic_primes (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by
  have hn_pos : 0 < n := by omega
  have h2n_pos : 1 ≤ 2 * n := by omega
  let f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  have hsplit1 : Finset.range (2 * n + 1) =
      Finset.range (2 * n / 3 + 1) ∪ Finset.Ioc (2 * n / 3) (2 * n) := by
    ext p
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj1 : Disjoint (Finset.range (2 * n / 3 + 1)) (Finset.Ioc (2 * n / 3) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_range] at hp1
    rw [Finset.mem_Ioc] at hp2
    omega
  have hsplit2 : Finset.Ioc (2 * n / 3) (2 * n) =
      Finset.Ioc (2 * n / 3) n ∪ Finset.Ioc n (2 * n) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj2 : Disjoint (Finset.Ioc (2 * n / 3) n) (Finset.Ioc n (2 * n)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_Ioc] at hp1 hp2
    omega
  have hprod_all : n.centralBinom =
      (∏ p ∈ Finset.range (2 * n / 3 + 1), f p) *
      (∏ p ∈ Finset.Ioc (2 * n / 3) n, f p) *
      (∏ p ∈ Finset.Ioc n (2 * n), f p) := by
    rw [← n.prod_pow_factorization_centralBinom, hsplit1, Finset.prod_union hdisj1,
      hsplit2, Finset.prod_union hdisj2, mul_assoc]
  have hmid : ∏ p ∈ Finset.Ioc (2 * n / 3) n, f p = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_Ioc] at hp
    dsimp only [f]
    have h3p : 2 * n < 3 * p := by omega
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp.2 h3p, pow_zero]
  have hlow : ∏ p ∈ Finset.range (2 * n / 3 + 1), f p ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
    have hS : ∏ p ∈ S, f p = ∏ p ∈ Finset.range (2 * n / 3 + 1), f p := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
    rw [← hS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      have hIcc : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right h2n_pos ((Finset.card_le_card fun x hx => ?_).trans hIcc.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        have hp_prime : p.Prime := (Finset.mem_filter.mp h1).2
        refine (Nat.pow_le_pow_right hp_prime.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      have hsub : S.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)) ⊆ Nat.primesLE (2 * n / 3) := by
        intro p hp
        obtain ⟨h1, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1a, h1b⟩ := Finset.mem_filter.mp h1
        rw [Nat.mem_primesLE]
        exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h1a), h1b⟩
      exact Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
        (Nat.mem_primesLE.mp hp).2.one_lt.le
  have hhigh : ∏ p ∈ Finset.Ioc n (2 * n), f p ≤
      (2 * n) ^ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by
    have hfilt : ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, f p =
        ∏ p ∈ Finset.Ioc n (2 * n), f p := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
    rw [← hfilt]
    calc ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, f p
        ≤ ∏ _p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (2 * n) :=
          Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = (2 * n) ^ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by simp
  rw [hprod_all, hmid, mul_one]
  exact Nat.mul_le_mul hlow hhigh

private lemma card_primes_dyadic_lower :
    ∀ᶠ n : ℕ in atTop,
      (1 / 3 : ℝ) * (n : ℝ) / Real.log (2 * (n : ℝ)) ≤
        (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
  have hsqrt_div : Tendsto (fun n : ℕ => √(2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.log t / t ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => 2 * (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)) ^ (1 / 2 : ℝ))) atTop (nhds 0) := by
      simpa using (h1.comp h2).const_mul (2 : ℝ)
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    rw [← Real.sqrt_eq_rpow]
    have hsqrt_pos : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr h2n_pos
    field_simp [hn_pos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt h2n_pos.le]
    ring
  have hlog_div : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (nhds 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (1 : ℝ)
        ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop))
    have h3 : Tendsto (fun n : ℕ => 3 * (Real.log (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1))) atTop (nhds 0) := by
      simpa using (h1.comp h2).const_mul (3 : ℝ)
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact div_nonneg (Real.log_nonneg (by linarith)) hn_pos.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) + 1) := Real.log_nonneg (by linarith)
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  filter_upwards [eventually_ge_atTop 10,
    hsqrt_div.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 20)),
    hlog_div.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 20))] with n hn hsq_small hlg_small
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  set C : ℕ := ((Finset.Ioc n (2 * n)).filter Nat.Prime).card
  have hcomb : 4 ^ n ≤ (2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ C) :=
    (four_pow_le_mul_centralBinom n).trans
      (Nat.mul_le_mul_left (2 * n + 1) (centralBinom_le_dyadic_primes n (by omega)))
  have hcombR : (4 : ℝ) ^ n ≤
      (2 * (n : ℝ) + 1) * ((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) * (2 * (n : ℝ)) ^ C) := by
    exact_mod_cast hcomb
  have hlog := Real.log_le_log (by positivity) hcombR
  rw [Real.log_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hdiv3 : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    have h1 : (2 * n / 3) * 3 ≤ 2 * n := Nat.div_mul_le_self (2 * n) 3
    have h2 : ((2 * n / 3 : ℕ) : ℝ) * 3 ≤ 2 * (n : ℝ) := by exact_mod_cast h1
    linarith
  have hsqrt_le : (Nat.sqrt (2 * n) : ℝ) ≤ √(2 * (n : ℝ)) := by
    have h1 : (Nat.sqrt (2 * n) : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
      have hnat : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
      have hR : (Nat.sqrt (2 * n) : ℝ) * (Nat.sqrt (2 * n) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnat
      nlinarith
    exact Real.le_sqrt_of_sq_le h1
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog2_lo : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4_lo : (1.38 : ℝ) ≤ Real.log 4 := by rw [hlog4]; linarith
  have hterm1 : Real.log (2 * (n : ℝ) + 1) ≤ (1 / 20 : ℝ) * (n : ℝ) :=
    (div_le_iff₀ hn_pos).mp hlg_small
  have hterm2 : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
    have h1 : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤
        √(2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hsqrt_le hlog2n_pos.le
    have h2 : √(2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) ≤ (1 / 20 : ℝ) * (n : ℝ) :=
      (div_le_iff₀ hn_pos).mp hsq_small
    linarith
  have hterm3 : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (n : ℝ) / 3) * Real.log 4 :=
    mul_le_mul_of_nonneg_right hdiv3 (by linarith)
  rw [div_le_iff₀ hlog2n_pos]
  nlinarith

private lemma card_primes_dyadic_upper :
    ∀ᶠ x : ℕ in atTop,
      (((Finset.Ioc (x / 2) x).filter Nat.Prime).card : ℝ) ≤ 4 * (x : ℝ) / Real.log (x : ℝ) := by
  filter_upwards [eventually_ge_atTop 100] with x hx
  have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  set P := (Finset.Ioc (x / 2) x).filter Nat.Prime
  have hsub : P ⊆ Nat.primesLE x := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    rw [Nat.mem_primesLE]
    exact ⟨(Finset.mem_Ioc.mp h1).2, h2⟩
  have hprod_le : ∏ p ∈ P, p ≤ 4 ^ x := by
    have h1 : ∏ p ∈ P, p ≤ ∏ p ∈ Nat.primesLE x, p :=
      Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => (Nat.mem_primesLE.mp hp).2.one_lt.le
    exact h1.trans (primorial_le_four_pow x)
  have hprod_ge : (x / 2 : ℝ) ^ P.card ≤ (∏ p ∈ P, p : ℕ) := by
    rw [Nat.cast_prod]
    calc (x / 2 : ℝ) ^ P.card
        = ∏ _p ∈ P, ((x : ℝ) / 2) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ P, (p : ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro p hp
          have hgt : x / 2 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hnat : x < 2 * p := by omega
          have hR : (x : ℝ) < 2 * (p : ℝ) := by exact_mod_cast hnat
          linarith
  have hpow_le : ((x : ℝ) / 2) ^ P.card ≤ (4 : ℝ) ^ x :=
    hprod_ge.trans (by exact_mod_cast hprod_le)
  have hlog := Real.log_le_log (by positivity) hpow_le
  rw [Real.log_pow, Real.log_pow, Real.log_div hxpos.ne' (by norm_num)] at hlog
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlogx_ge : (4 : ℝ) ≤ Real.log (x : ℝ) := by
    have hexp4 : Real.exp 4 ≤ 100 := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h4 : (Real.exp 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4
      linarith
    exact (Real.le_log_iff_exp_le hxpos).mpr (hexp4.trans hxR)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hden_ge : Real.log (x : ℝ) / 2 ≤ Real.log (x : ℝ) - Real.log 2 := by linarith
  have h1 : (P.card : ℝ) * (Real.log (x : ℝ) / 2) ≤ (x : ℝ) * Real.log 4 :=
    (mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg _)).trans hlog
  rw [le_div_iff₀ hlogx]
  nlinarith

private lemma tendsto_floor_log_rpow :
    Tendsto (fun x : ℕ => ⌊(Real.log (x : ℝ)) ^ (1 / 5 : ℝ)⌋₊) atTop atTop := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hlog
  exact tendsto_nat_floor_atTop.comp hrpow

private lemma exists_admissible_prime_tuple :
    ∀ᶠ r : ℕ in atTop,
      ∃ H : Finset ℕ, H.card = r ∧ (∀ h ∈ H, h.Prime ∧ r < h ∧ h ≤ 2 * r ^ 2) := by
  have hsq : Tendsto (fun r : ℕ => r ^ 2) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun r hr => ?_⟩
    calc b ≤ r := hr
      _ ≤ r * r := Nat.le_mul_self r
      _ = r ^ 2 := (sq r).symm
  have hdiv : Tendsto (fun r : ℕ => Real.log (2 * ((r ^ 2 : ℕ) : ℝ)) / (r : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (nhds 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun r : ℕ => 3 * (Real.log (r : ℝ) / (r : ℝ))) atTop (nhds 0) := by
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (3 : ℝ)
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop 2] with r hr
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      refine div_nonneg (Real.log_nonneg ?_) (by linarith)
      push_cast; nlinarith
    · filter_upwards [eventually_ge_atTop 4] with r hr
      have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
      have hle : 2 * ((r ^ 2 : ℕ) : ℝ) ≤ (r : ℝ) ^ (3 : ℕ) := by push_cast; nlinarith
      have hlog_le : Real.log (2 * ((r ^ 2 : ℕ) : ℝ)) ≤ 3 * Real.log (r : ℝ) := by
        have := Real.log_le_log (by push_cast; positivity) hle
        rw [Real.log_pow] at this
        simpa using this
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hlog_le (by linarith)
  filter_upwards [hsq.eventually card_primes_dyadic_lower,
    eventually_ge_atTop 4,
    hdiv.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with r hcard hr4 hlog_le
  set S := (Finset.Ioc (r ^ 2) (2 * r ^ 2)).filter Nat.Prime
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog_pos : 0 < Real.log (2 * ((r ^ 2 : ℕ) : ℝ)) := by
    apply Real.log_pos
    have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    push_cast; nlinarith
  have hlog_bound : Real.log (2 * ((r ^ 2 : ℕ) : ℝ)) ≤ (1 / 3 : ℝ) * (r : ℝ) :=
    (div_le_iff₀ hr_pos).mp hlog_le
  have hr_le_S : r ≤ S.card := by
    have hR : (r : ℝ) ≤ (S.card : ℝ) := by
      refine le_trans ?_ hcard
      rw [le_div_iff₀ hlog_pos]
      have hcast : ((r ^ 2 : ℕ) : ℝ) = (r : ℝ) * (r : ℝ) := by push_cast; ring
      rw [hcast] at hlog_bound ⊢
      nlinarith
    exact_mod_cast hR
  obtain ⟨H, hHsub, hHcard⟩ := Finset.exists_subset_card_eq hr_le_S
  refine ⟨H, hHcard, fun h hh => ?_⟩
  obtain ⟨hIoc, hprime⟩ := Finset.mem_filter.mp (hHsub hh)
  obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hIoc
  refine ⟨hprime, ?_, hle⟩
  nlinarith

end Erdos687Thm5H2

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1.H2 := by
  have hhalf : Filter.Tendsto (fun x : ℕ => x / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun x hx => by omega⟩
  filter_upwards [Erdos687Thm5H2.tendsto_floor_log_rpow.eventually Erdos687Thm5H2.exists_admissible_prime_tuple,
    hhalf.eventually Erdos687Thm5H2.card_primes_dyadic_lower,
    Erdos687Thm5H2.card_primes_dyadic_upper,
    Filter.eventually_ge_atTop 100] with x hH hPlo hPup hx100
  refine ⟨hH, ?_, hPup⟩
  have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hsub : (Finset.Ioc (x / 2) (2 * (x / 2))).filter Nat.Prime ⊆
      (Finset.Ioc (x / 2) x).filter Nat.Prime := by
    apply Finset.filter_subset_filter
    apply Finset.Ioc_subset_Ioc_right
    omega
  have hcard_le : (((Finset.Ioc (x / 2) (2 * (x / 2))).filter Nat.Prime).card : ℝ) ≤
      (((Finset.Ioc (x / 2) x).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2m_pos : (0 : ℝ) < 2 * ((x / 2 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((x / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ x / 2)
    linarith
  have h2m_le : 2 * ((x / 2 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 * (x / 2) ≤ x)
  have h2m_ge : (x : ℝ) - 1 ≤ 2 * ((x / 2 : ℕ) : ℝ) := by
    have : x ≤ 2 * (x / 2) + 1 := by omega
    have hR : (x : ℝ) ≤ 2 * ((x / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hlog2m_pos : 0 < Real.log (2 * ((x / 2 : ℕ) : ℝ)) := Real.log_pos (by linarith)
  have hlog2m_le : Real.log (2 * ((x / 2 : ℕ) : ℝ)) ≤ Real.log (x : ℝ) :=
    Real.log_le_log h2m_pos h2m_le
  have hstep1 : (1 / 10 : ℝ) * (x : ℝ) / Real.log (x : ℝ) ≤
      (1 / 3 : ℝ) * ((x / 2 : ℕ) : ℝ) / Real.log (2 * ((x / 2 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ hlogx hlog2m_pos]
    have hnum : (1 / 10 : ℝ) * (x : ℝ) ≤ (1 / 3 : ℝ) * ((x / 2 : ℕ) : ℝ) := by linarith
    have h1 : (1 / 10 : ℝ) * (x : ℝ) * Real.log (2 * ((x / 2 : ℕ) : ℝ)) ≤
        (1 / 10 : ℝ) * (x : ℝ) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2m_le (by positivity)
    have h2 : (1 / 10 : ℝ) * (x : ℝ) * Real.log (x : ℝ) ≤
        (1 / 3 : ℝ) * ((x / 2 : ℕ) : ℝ) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_right hnum hlogx.le
    linarith
  exact hstep1.trans (hPlo.trans hcard_le)
