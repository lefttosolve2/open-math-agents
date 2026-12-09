import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H1
-- Credit: @para1lel

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H1`:
There is no primitive abundant `n < 10^21` with `9` distinct prime factors, `3^17 ‖ n`, and `5 ∣ n`.

Proof by AM-GM on `m = n / 3`:
1. Since `m ∈ n.properDivisors`, `m` is deficient, so `σ(m) / m < 2`.
2. Letting `S = n.primeFactors \ {3, 5}` (`|S| = 7`), multiplicativity gives
   `(σ(3^16) / 3^16) * (6 / 5) * (1 + ∑_{p ∈ S} 1/p) ≤ σ(m) / m < 2`,
   hence `∑_{p ∈ S} 1/p < 1/8`.
3. By AM-GM on `{1/p : p ∈ S}`, `(∏_{p ∈ S} 1/p) ≤ ((1/7) * ∑_{p ∈ S} 1/p)^7 < (1/56)^7`,
   so `56^7 < ∏_{p ∈ S} p`, giving `10^21 < 3^17 * 5 * 56^7 < 3^17 * 5 * ∏_{p ∈ S} p ≤ n < 10^21`.
-/

open scoped BigOperators
open ArithmeticFunction

private lemma sigma_3_pow_16 : sigma 1 (3 ^ 16) = 64570081 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_lt_two_mul_of_deficient {m : ℕ} (hm : m.Deficient) :
    sigma 1 m < 2 * m := by
  have hdef : ∑ i ∈ m.properDivisors, i < m := hm
  have hsum : ∑ i ∈ m.divisors, i = (∑ i ∈ m.properDivisors, i) + m :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig : sigma 1 m = ∑ i ∈ m.divisors, i := by
    simp [sigma_apply]
  omega

private lemma sigma_prime_pow_ge_add_pred {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e + p ^ (e - 1) ≤ sigma 1 (p ^ e) := by
  have hsig : sigma 1 (p ^ e) = ∑ d ∈ (p ^ e).divisors, d := by simp [sigma_apply]
  rw [hsig]
  have hne : p ^ e ≠ p ^ (e - 1) := by
    have hlt : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hmem1 : p ^ e ∈ (p ^ e).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero e hp.ne_zero⟩
  have hmem2 : p ^ (e - 1) ∈ (p ^ e).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩
  have hsub : ({p ^ e, p ^ (e - 1)} : Finset ℕ) ⊆ (p ^ e).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem2
  calc p ^ e + p ^ (e - 1)
      = ∑ d ∈ ({p ^ e, p ^ (e - 1)} : Finset ℕ), d := by rw [Finset.sum_pair hne]
    _ ≤ ∑ d ∈ (p ^ e).divisors, d := Finset.sum_le_sum_of_subset hsub

private lemma sigma_prime_pow_div_ge {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (1 : ℝ) + 1 / (p : ℝ) ≤ (sigma 1 (p ^ e) : ℝ) / (p ^ e : ℝ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpe0 : (0 : ℝ) < (p ^ e : ℝ) := by positivity
  rw [le_div_iff₀ hpe0]
  have hnat : (p ^ e + p ^ (e - 1) : ℕ) ≤ sigma 1 (p ^ e) := sigma_prime_pow_ge_add_pred hp he
  have hcast : ((p ^ e : ℕ) : ℝ) + ((p ^ (e - 1) : ℕ) : ℝ) ≤ (sigma 1 (p ^ e) : ℝ) := by
    exact_mod_cast hnat
  have hmul : (1 + 1 / (p : ℝ)) * (p ^ e : ℝ) = (p ^ e : ℝ) + (p ^ (e - 1) : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [hmul]
  simpa using hcast

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ih' : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma sigma_prod_prime_pow (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    sigma 1 (∏ p ∈ s, p ^ f p) = ∏ p ∈ s, sigma 1 (p ^ f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have haP : a.Prime := hs a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact ((Nat.coprime_primes haP (hsP p hp)).mpr hne).pow (f a) (f p)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih hsP]

private lemma sigma_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  exact sigma_prod_prime_pow m.primeFactors m.factorization (fun p hp => Nat.prime_of_mem_primeFactors hp)

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro n hn _hodd hab hprim h3 hcard h5 _hn7 hv3
  exfalso
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    have : 0 < 0 := hab
    omega
  obtain ⟨m, hm_eq⟩ := h3
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm_eq
    exact hn0 hm_eq
  have hm_prop : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := sigma_lt_two_mul_of_deficient (hprim m hm_prop)
  -- Compare factorizations of n and m
  have hfac_n : n.factorization = (3 : ℕ).factorization + m.factorization := by
    rw [hm_eq]
    exact Nat.factorization_mul (by norm_num) hm0
  have hm_v3 : m.factorization 3 = 16 := by
    have h33 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by norm_num)
    have h := congrFun (congrArg DFunLike.coe hfac_n) 3
    simp only [Finsupp.add_apply, h33, hv3] at h
    omega
  have hm_vp : ∀ p, p ≠ 3 → m.factorization p = n.factorization p := by
    intro p hp3
    have h3p : (3 : ℕ).factorization p = 0 := by
      rw [Nat.Prime.factorization (by norm_num)]
      exact Finsupp.single_eq_of_ne hp3
    have h := congrFun (congrArg DFunLike.coe hfac_n) p
    simp only [Finsupp.add_apply, h3p, zero_add] at h
    omega
  have hm_pf : m.primeFactors = n.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hm0, Nat.mem_primeFactors_of_ne_zero hn0]
    by_cases hp3 : p = 3
    · subst hp3
      constructor
      · intro _; exact ⟨by norm_num, ⟨m, hm_eq⟩⟩
      · intro _; exact ⟨by norm_num, Nat.dvd_of_factorization_pos (by omega)⟩
    · constructor
      · intro ⟨hp, hpd⟩
        exact ⟨hp, hpd.trans ⟨3, by omega⟩⟩
      · intro ⟨hp, hpd⟩
        have hpos : 0 < n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpd
        have hmpos : 0 < m.factorization p := by rw [hm_vp p hp3]; exact hpos
        exact ⟨hp, Nat.dvd_of_factorization_pos hmpos.ne'⟩
  -- Split primeFactors into {3, 5} and S (card 7)
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨by norm_num, ⟨m, hm_eq⟩⟩
  have h5_mem : 5 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨by norm_num, h5⟩
  set S : Finset ℕ := (n.primeFactors.erase 3).erase 5
  have h5_mem_e3 : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by norm_num, h5_mem⟩
  have h3_not_S : 3 ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have h5_not_S : 5 ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
  have hS_card : S.card = 7 := by
    rw [Finset.card_erase_of_mem h5_mem_e3, Finset.card_erase_of_mem h3_mem, hcard]
  have hpf_eq : n.primeFactors = insert 3 (insert 5 S) := by
    ext p
    simp only [S, Finset.mem_insert, Finset.mem_erase]
    by_cases h3p : p = 3
    · subst h3p; simp [h3_mem]
    · by_cases h5p : p = 5
      · subst h5p; simp [h5_mem]
      · simp [h3p, h5p]
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  have hS_epos : ∀ p ∈ S, 1 ≤ n.factorization p := fun p hp => by
    have hmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have ⟨hpP, hpd⟩ := (Nat.mem_primeFactors_of_ne_zero hn0).mp hmem
    exact (hpP.dvd_iff_one_le_factorization hn0).mp hpd
  have hS_ne3 : ∀ p ∈ S, p ≠ 3 := fun p hp h => h3_not_S (h ▸ hp)
  have h5_epos : 1 ≤ n.factorization 5 :=
    ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization hn0).mp h5
  -- Factorizations of n, m, and sigma 1 m over insert 3 (insert 5 S)
  have h3_not_ins5 : 3 ∉ insert 5 S := by
    simp [h3_not_S]
  have hn_fac_prod : n = 3 ^ 17 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hv3] at h
    exact h.symm
  have hm_fac_prod : m = 3 ^ 16 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hm_pf, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hm_v3, hm_vp 5 (by norm_num)] at h
    have hprod : ∏ p ∈ S, p ^ m.factorization p = ∏ p ∈ S, p ^ n.factorization p :=
      Finset.prod_congr rfl (fun p hp => by rw [hm_vp p (hS_ne3 p hp)])
    rw [hprod] at h
    exact h.symm
  have hsig_m : sigma 1 m =
      sigma 1 (3 ^ 16) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p)) := by
    rw [sigma_eq_prod_primeFactors hm0, hm_pf, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hm_v3, hm_vp 5 (by norm_num)]
    congr 2
    exact Finset.prod_congr rfl (fun p hp => by rw [hm_vp p (hS_ne3 p hp)])
  -- Lower bound on σ(m) / m in ℝ
  have hsig_div_eq :
      (sigma 1 m : ℝ) / (m : ℝ) =
        ((sigma 1 (3 ^ 16) : ℝ) / (3 ^ 16 : ℝ)) *
        ((sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ)) *
        ∏ p ∈ S, ((sigma 1 (p ^ n.factorization p) : ℝ) / (p ^ n.factorization p : ℝ)) := by
    rw [hsig_m, hm_fac_prod]
    push_cast
    rw [Finset.prod_div_distrib]
    ring
  have h3_val : (sigma 1 (3 ^ 16) : ℝ) / (3 ^ 16 : ℝ) = (64570081 : ℝ) / 43046721 := by
    rw [sigma_3_pow_16]; norm_num
  have h5_lb : (6 : ℝ) / 5 ≤ (sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ) := by
    have h := sigma_prime_pow_div_ge (by norm_num : Nat.Prime 5) h5_epos
    linarith
  have hS_prod_lb :
      ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) ≤
        ∏ p ∈ S, ((sigma 1 (p ^ n.factorization p) : ℝ) / (p ^ n.factorization p : ℝ)) := by
    refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
    exact sigma_prime_pow_div_ge (hS_prime p hp) (hS_epos p hp)
  have hprod_ge_sum : (1 : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) :=
    one_add_sum_le_prod_one_add S (fun p => (1 : ℝ) / (p : ℝ)) (fun p _ => by positivity)
  have hm_lt_two : (sigma 1 m : ℝ) / (m : ℝ) < 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    rw [div_lt_iff₀ hm_pos]
    exact_mod_cast hm_def
  have hcomb :
      ((64570081 : ℝ) / 43046721) * ((6 : ℝ) / 5) * (1 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) < 2 := by
    have h1 : 0 ≤ (1 : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      have : 0 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg (fun p _ => by positivity)
      linarith
    have h2 :
        ((64570081 : ℝ) / 43046721) * ((6 : ℝ) / 5) ≤
          ((sigma 1 (3 ^ 16) : ℝ) / (3 ^ 16 : ℝ)) *
          ((sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ)) := by
      rw [h3_val]
      exact mul_le_mul_of_nonneg_left h5_lb (by positivity)
    have h3 :
        ((64570081 : ℝ) / 43046721) * ((6 : ℝ) / 5) * (1 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
          (sigma 1 m : ℝ) / (m : ℝ) := by
      rw [hsig_div_eq]
      exact mul_le_mul h2 (hprod_ge_sum.trans hS_prod_lb) h1 (by positivity)
    linarith
  have hsum_lt : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) < (1 : ℝ) / 8 := by linarith
  -- Apply AM-GM on {1 / p : p ∈ S}
  have hamgm :
      ∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7) ≤
        ∑ p ∈ S, ((1 : ℝ) / 7) * ((1 : ℝ) / (p : ℝ)) := by
    refine Real.geom_mean_le_arith_mean_weighted S (fun _ => (1 : ℝ) / 7) (fun p => (1 : ℝ) / (p : ℝ))
      (fun _ _ => by positivity) ?_ (fun _ _ => by positivity)
    rw [Finset.sum_const, hS_card, nsmul_eq_mul]
    norm_num
  have harith_lt : ∑ p ∈ S, ((1 : ℝ) / 7) * ((1 : ℝ) / (p : ℝ)) < (1 : ℝ) / 56 := by
    rw [← Finset.mul_sum]
    linarith
  have hgeom_lt : ∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7) < (1 : ℝ) / 56 :=
    lt_of_le_of_lt hamgm harith_lt
  have hpow_lt :
      (∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7)) ^ (7 : ℕ) < ((1 : ℝ) / 56) ^ (7 : ℕ) :=
    pow_lt_pow_left₀ hgeom_lt (Finset.prod_nonneg (fun _ _ => by positivity)) (by norm_num)
  have hgeom_pow :
      (∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7)) ^ (7 : ℕ) = ∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hgeom_pow] at hpow_lt
  -- Convert ∏ (1/p) < (1/56)^7 to 56^7 < ∏ p
  have hprod_S_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos (fun p hp => Nat.cast_pos.mpr (hS_prime p hp).pos)
  have hprod_inv : ∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) = 1 / ∏ p ∈ S, (p : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hprod_inv] at hpow_lt
  have h56_lt : (56 : ℝ) ^ (7 : ℕ) < ∏ p ∈ S, (p : ℝ) := by
    have h56pos : (0 : ℝ) < (56 : ℝ) ^ (7 : ℕ) := by positivity
    rw [one_div_pow] at hpow_lt
    exact (one_div_lt_one_div hprod_S_pos h56pos).mp hpow_lt
  -- Compare with n < 10^21
  have hprod_le_pow : ∏ p ∈ S, p ≤ ∏ p ∈ S, p ^ n.factorization p := by
    refine Finset.prod_le_prod' fun p hp => ?_
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (hS_prime p hp).pos (hS_epos p hp)
  have h5_le_pow : 5 ≤ 5 ^ n.factorization 5 := by
    calc 5 = 5 ^ 1 := (pow_one 5).symm
      _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by norm_num) h5_epos
  have hn_lb_nat : 3 ^ 17 * (5 * ∏ p ∈ S, p) ≤ n := by
    rw [hn_fac_prod]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h5_le_pow hprod_le_pow)
  have hn_lb_real : (3 ^ 17 * 5 : ℝ) * ∏ p ∈ S, (p : ℝ) ≤ (n : ℝ) := by
    have h : ((3 ^ 17 * (5 * ∏ p ∈ S, p) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lb_nat
    push_cast at h
    linarith
  have h56_mul : (3 ^ 17 * 5 : ℝ) * (56 : ℝ) ^ (7 : ℕ) < (3 ^ 17 * 5 : ℝ) * ∏ p ∈ S, (p : ℝ) :=
    mul_lt_mul_of_pos_left h56_lt (by positivity)
  have hn_lt_real : (n : ℝ) < (10 ^ 21 : ℝ) := by exact_mod_cast hn
  have hnum : (10 ^ 21 : ℝ) ≤ (3 ^ 17 * 5 : ℝ) * (56 : ℝ) ^ (7 : ℕ) := by norm_num
  linarith
