import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H3_R1
import Mathlib

/-!
# Vectorized `ℚ`-Kernel Super-Compression Proof of `RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R2.H3.R2.H1`

Certifies `14` monotonic `e`-blocks (`15` colossally abundant transitions
on `(1/156, 1/28]`) in one file (`0 sorryAx`).
-/

namespace AuxVecBox_R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H3_R1

open Real Finset
open scoped ArithmeticFunction.sigma

section AuxVectorHelpers

lemma sig1_pp {p c : ℕ} (hp : p.Prime) :
    σ 1 (p ^ c) = ∑ i ∈ Finset.range (c + 1), p ^ i := by
  simp [ArithmeticFunction.sigma_apply_prime_pow hp]

lemma sigma_pp_succ_eq {p d : ℕ} (hp : p.Prime) :
    σ 1 (p ^ (d + 1)) = p * σ 1 (p ^ d) + 1 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp, ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  rw [Finset.sum_range_succ' (fun i => p ^ i) (d + 1), pow_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

lemma sigma_pp_succ_le {p d : ℕ} (hp : p.Prime) :
    σ 1 (p ^ (d + 1)) ≤ (p + 1) * σ 1 (p ^ d) := by
  have h1 : 1 ≤ σ 1 (p ^ d) :=
    Nat.one_le_iff_ne_zero.mpr (ArithmeticFunction.sigma_pos 1 (p ^ d) (pow_ne_zero d hp.ne_zero)).ne'
  rw [sigma_pp_succ_eq hp]
  nlinarith

lemma sigma_pp_ratio_anti {p d₀ d : ℕ} (hp : p.Prime) (hd : d₀ ≤ d) :
    σ 1 (p ^ (d + 1)) * σ 1 (p ^ d₀) ≤ σ 1 (p ^ (d₀ + 1)) * σ 1 (p ^ d) := by
  induction d, hd using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hp1 : 1 ≤ p := hp.one_le
    have hk_pos : 0 < σ 1 (p ^ k) :=
      ArithmeticFunction.sigma_pos 1 (p ^ k) (pow_ne_zero k hp.ne_zero)
    have hstep : σ 1 (p ^ (k + 2)) * σ 1 (p ^ k) ≤ σ 1 (p ^ (k + 1)) * σ 1 (p ^ (k + 1)) := by
      rw [sigma_pp_succ_eq hp (d := k + 1), sigma_pp_succ_eq hp (d := k)]
      have h1s : σ 1 (p ^ k) ≤ p * σ 1 (p ^ k) := by
        simpa using Nat.mul_le_mul_right (σ 1 (p ^ k)) hp1
      nlinarith
    have hmul : σ 1 (p ^ (k + 2)) * (σ 1 (p ^ k) * σ 1 (p ^ d₀)) ≤
        σ 1 (p ^ (k + 1)) * (σ 1 (p ^ (d₀ + 1)) * σ 1 (p ^ k)) := by
      calc σ 1 (p ^ (k + 2)) * (σ 1 (p ^ k) * σ 1 (p ^ d₀))
          = (σ 1 (p ^ (k + 2)) * σ 1 (p ^ k)) * σ 1 (p ^ d₀) := by ring
        _ ≤ (σ 1 (p ^ (k + 1)) * σ 1 (p ^ (k + 1))) * σ 1 (p ^ d₀) := Nat.mul_le_mul_right _ hstep
        _ = σ 1 (p ^ (k + 1)) * (σ 1 (p ^ (k + 1)) * σ 1 (p ^ d₀)) := by ring
        _ ≤ σ 1 (p ^ (k + 1)) * (σ 1 (p ^ (d₀ + 1)) * σ 1 (p ^ k)) := Nat.mul_le_mul_left _ ih
    nlinarith

lemma factor_step_up {m p : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 (p ^ (m.factorization p + 1)) : ℝ) ≤
      (σ 1 (p ^ m.factorization p) : ℝ) * (p : ℝ) * (p : ℝ) ^ e := by
  set c := m.factorization p
  set q := m / p ^ c
  have hdvd : p ^ c ∣ m := Nat.ordProj_dvd m p
  have hm_eq : p ^ c * q = m := Nat.mul_div_cancel' hdvd
  have hcop_p : p.Coprime q := Nat.coprime_ordCompl hp hm.ne'
  have hcop : (p ^ c).Coprime q := hcop_p.pow_left c
  have hcop_succ : (p ^ (c + 1)).Coprime q := hcop_p.pow_left (c + 1)
  have hq_pos : 0 < q := by
    refine Nat.pos_of_ne_zero fun hqz => ?_
    have : p ^ c * q = 0 := by rw [hqz, mul_zero]
    omega
  have hmp_eq : p ^ (c + 1) * q = m * p := by rw [pow_succ, mul_right_comm, hm_eq]
  have hsig_m : σ 1 m = σ 1 (p ^ c) * σ 1 q := by
    rw [← hm_eq, (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop]
  have hsig_mp : σ 1 (m * p) = σ 1 (p ^ (c + 1)) * σ 1 q := by
    rw [← hmp_eq, (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_succ]
  have hstep := hmax (m * p) (mul_pos hm hp.pos)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsq_pos : (0 : ℝ) < σ 1 q := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 q hq_pos.ne')
  have hme_pos : (0 : ℝ) < (m : ℝ) ^ e := rpow_pos_of_pos hm_pos e
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := rpow_pos_of_pos hp_pos e
  rw [hsig_mp, hsig_m, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_rpow hm_pos.le hp_pos.le] at hstep
  have hrew1 : ((σ 1 (p ^ (c + 1)) : ℝ) * σ 1 q) / ((m : ℝ) * p) / ((m : ℝ) ^ e * (p : ℝ) ^ e) =
      ((σ 1 q : ℝ) / m / (m : ℝ) ^ e) * ((σ 1 (p ^ (c + 1)) : ℝ) / ((p : ℝ) * (p : ℝ) ^ e)) := by field_simp
  have hrew2 : ((σ 1 (p ^ c) : ℝ) * σ 1 q) / (m : ℝ) / (m : ℝ) ^ e =
      ((σ 1 q : ℝ) / m / (m : ℝ) ^ e) * (σ 1 (p ^ c) : ℝ) := by field_simp
  rw [hrew1, hrew2] at hstep
  have hfac_pos : 0 < (σ 1 q : ℝ) / m / (m : ℝ) ^ e := by positivity
  have hdiv : (σ 1 (p ^ (c + 1)) : ℝ) / ((p : ℝ) * (p : ℝ) ^ e) ≤ (σ 1 (p ^ c) : ℝ) := by nlinarith
  have hmul := (div_le_iff₀ (mul_pos hp_pos hpe_pos)).mp hdiv
  linarith

lemma factor_step_down {m p d : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hc : m.factorization p = d + 1)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 (p ^ d) : ℝ) * (p : ℝ) * (p : ℝ) ^ e ≤ (σ 1 (p ^ (d + 1)) : ℝ) := by
  set r := m / p ^ (d + 1)
  have hdvd : p ^ (d + 1) ∣ m := by simpa [hc] using Nat.ordProj_dvd m p
  have hm_eq : p ^ (d + 1) * r = m := Nat.mul_div_cancel' hdvd
  have hcop_p : p.Coprime r := by simpa [r, hc] using Nat.coprime_ordCompl hp hm.ne'
  have hcop_succ : (p ^ (d + 1)).Coprime r := hcop_p.pow_left (d + 1)
  have hcop_d : (p ^ d).Coprime r := hcop_p.pow_left d
  have hr_pos : 0 < r := by
    refine Nat.pos_of_ne_zero fun hrz => ?_
    have : p ^ (d + 1) * r = 0 := by rw [hrz, mul_zero]
    omega
  set sub := p ^ d * r
  have hsig_m : σ 1 m = σ 1 (p ^ (d + 1)) * σ 1 r := by
    rw [← hm_eq, (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_succ]
  have hsig_sub : σ 1 sub = σ 1 (p ^ d) * σ 1 r := by
    dsimp [sub]; rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_d]
  have hsub_pos : 0 < sub := mul_pos (pow_pos hp.pos d) hr_pos
  have hmq_eq : sub * p = m := by
    calc sub * p = (p ^ d * p) * r := by dsimp [sub]; ring
      _ = p ^ (d + 1) * r := by rw [← pow_succ]
      _ = m := hm_eq
  have hstep := hmax sub hsub_pos
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsubR_pos : (0 : ℝ) < sub := by exact_mod_cast hsub_pos
  have hsr_pos : (0 : ℝ) < σ 1 r := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 r hr_pos.ne')
  have hsub_e_pos : (0 : ℝ) < (sub : ℝ) ^ e := rpow_pos_of_pos hsubR_pos e
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := rpow_pos_of_pos hp_pos e
  rw [← hmq_eq, hsig_sub] at hstep
  have hsig_m' : σ 1 (sub * p) = σ 1 (p ^ (d + 1)) * σ 1 r := by rw [hmq_eq, hsig_m]
  rw [hsig_m', Nat.cast_mul (σ 1 (p ^ d)) (σ 1 r), Nat.cast_mul (σ 1 (p ^ (d + 1))) (σ 1 r),
      Nat.cast_mul sub p, mul_rpow hsubR_pos.le hp_pos.le] at hstep
  have hrew1 : ((σ 1 (p ^ d) : ℝ) * σ 1 r) / (sub : ℝ) / ((sub : ℝ) ^ e) =
      ((σ 1 r : ℝ) / (sub : ℝ) / ((sub : ℝ) ^ e)) * (σ 1 (p ^ d) : ℝ) := by field_simp
  have hrew2 : ((σ 1 (p ^ (d + 1)) : ℝ) * σ 1 r) / ((sub : ℝ) * p) / (((sub : ℝ) ^ e) * (p : ℝ) ^ e) =
      ((σ 1 r : ℝ) / (sub : ℝ) / ((sub : ℝ) ^ e)) *
        ((σ 1 (p ^ (d + 1)) : ℝ) / ((p : ℝ) * (p : ℝ) ^ e)) := by field_simp
  rw [hrew1, hrew2] at hstep
  have hfac_pos : 0 < (σ 1 r : ℝ) / (sub : ℝ) / ((sub : ℝ) ^ e) := by positivity
  have hdiv : (σ 1 (p ^ d) : ℝ) ≤ (σ 1 (p ^ (d + 1)) : ℝ) / ((p : ℝ) * (p : ℝ) ^ e) := by nlinarith
  have hmul := (le_div_iff₀ (mul_pos hp_pos hpe_pos)).mp hdiv
  linarith

lemma not_mem_primeFactors_of_exp_ge {m p a b : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hb : 0 < b) (he_lo : (a : ℝ) / b ≤ e) (hnum : (p + 1) ^ b < p ^ (b + a))
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    p ∉ m.primeFactors := by
  intro hmem
  have hc_ne : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  obtain ⟨d, hc⟩ := Nat.exists_eq_succ_of_ne_zero hc_ne
  have hdown := factor_step_down hm hp hc hmax
  have hsucc : (σ 1 (p ^ (d + 1)) : ℝ) ≤ ((p : ℝ) + 1) * (σ 1 (p ^ d) : ℝ) := by exact_mod_cast sigma_pp_succ_le hp
  have hsd_pos : (0 : ℝ) < σ 1 (p ^ d) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ d) (pow_ne_zero d hp.ne_zero))
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe_le : (p : ℝ) * (p : ℝ) ^ e ≤ (p : ℝ) + 1 := by nlinarith
  have hpow := pow_le_pow_left₀ (by positivity) hpe_le b
  rw [mul_pow, ← rpow_natCast ((p : ℝ) ^ e) b, ← rpow_mul hp0.le] at hpow
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have ha_le : (a : ℝ) ≤ e * b := (div_le_iff₀ hbR).mp he_lo
  have hrp : (p : ℝ) ^ (a : ℝ) ≤ (p : ℝ) ^ (e * b) := rpow_le_rpow_of_exponent_le hp1.le ha_le
  rw [rpow_natCast] at hrp
  have hnumR : ((p : ℝ) + 1) ^ b < (p : ℝ) ^ b * (p : ℝ) ^ a := by rw [← pow_add]; exact_mod_cast hnum
  have hpb_pos : (0 : ℝ) < (p : ℝ) ^ b := pow_pos hp0 b
  nlinarith

lemma val_le_of_exp_ge {m p c₀ a b : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hb : 0 < b) (he_lo : (a : ℝ) / b ≤ e)
    (hnum : (σ 1 (p ^ (c₀ + 1))) ^ b < (σ 1 (p ^ c₀)) ^ b * p ^ (b + a))
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    m.factorization p ≤ c₀ := by
  by_contra! hgt
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m.factorization p ≠ 0)
  have hd_ge : c₀ ≤ d := by omega
  have hdown := factor_step_down hm hp hd hmax
  have hanti : (σ 1 (p ^ (d + 1)) : ℝ) * (σ 1 (p ^ c₀) : ℝ) ≤
      (σ 1 (p ^ (c₀ + 1)) : ℝ) * (σ 1 (p ^ d) : ℝ) := by exact_mod_cast sigma_pp_ratio_anti hp hd_ge
  have hsd_pos : (0 : ℝ) < σ 1 (p ^ d) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ d) (pow_ne_zero d hp.ne_zero))
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hbase : (σ 1 (p ^ c₀) : ℝ) * (p : ℝ) * (p : ℝ) ^ e ≤ (σ 1 (p ^ (c₀ + 1)) : ℝ) := by nlinarith
  have hpow := pow_le_pow_left₀ (by positivity) hbase b
  rw [mul_pow, mul_pow, ← rpow_natCast ((p : ℝ) ^ e) b, ← rpow_mul hp0.le] at hpow
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have ha_le : (a : ℝ) ≤ e * b := (div_le_iff₀ hbR).mp he_lo
  have hrp : (p : ℝ) ^ (a : ℝ) ≤ (p : ℝ) ^ (e * b) := rpow_le_rpow_of_exponent_le hp1.le ha_le
  rw [rpow_natCast] at hrp
  have hnumR : (σ 1 (p ^ (c₀ + 1)) : ℝ) ^ b < (σ 1 (p ^ c₀) : ℝ) ^ b * ((p : ℝ) ^ b * (p : ℝ) ^ a) := by
    rw [← pow_add]; exact_mod_cast hnum
  have hpos_fac : 0 < (σ 1 (p ^ c₀) : ℝ) ^ b * (p : ℝ) ^ b := by
    have : (0 : ℝ) < σ 1 (p ^ c₀) := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ c₀) (pow_ne_zero c₀ hp.ne_zero))
    positivity
  nlinarith

lemma val_ge_of_exp_le {m p c₀ a b : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hb : 0 < b) (he_hi : e ≤ (a : ℝ) / b)
    (hnum : ∀ c < c₀, (σ 1 (p ^ c)) ^ b * p ^ (b + a) < (σ 1 (p ^ (c + 1))) ^ b)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    c₀ ≤ m.factorization p := by
  by_contra! hlt
  set c := m.factorization p
  have hup := factor_step_up hm hp hmax
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpow := pow_le_pow_left₀ (by positivity) hup b
  have hmul_pow : ((σ 1 (p ^ c) : ℝ) * (p : ℝ) * (p : ℝ) ^ e) ^ b =
      (σ 1 (p ^ c) : ℝ) ^ b * (p : ℝ) ^ b * ((p : ℝ) ^ e) ^ b := by ring
  rw [hmul_pow, ← rpow_natCast ((p : ℝ) ^ e) b, ← rpow_mul hp0.le] at hpow
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have heb_le : e * b ≤ a := (le_div_iff₀ hbR).mp he_hi
  have hrp : (p : ℝ) ^ (e * b) ≤ (p : ℝ) ^ (a : ℝ) := rpow_le_rpow_of_exponent_le hp1.le heb_le
  rw [rpow_natCast] at hrp
  have hnumR : (σ 1 (p ^ c) : ℝ) ^ b * ((p : ℝ) ^ b * (p : ℝ) ^ a) < (σ 1 (p ^ (c + 1)) : ℝ) ^ b := by
    rw [← pow_add]; exact_mod_cast hnum c hlt
  have hpos_fac : 0 ≤ (σ 1 (p ^ c) : ℝ) ^ b * (p : ℝ) ^ b := by positivity
  nlinarith

lemma abundancy_eq_prod_primeFactors {m : ℕ} (hm : 0 < m) :
    (σ 1 m : ℝ) / m =
      ∏ p ∈ m.primeFactors,
        (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1))) := by
  have hs : (σ 1 m : ℝ) = ∏ p ∈ m.primeFactors, ∑ i ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ i := by
    have h := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (n := m) hm.ne'
    rw [h]; simp
  have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  rw [hs, hm_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  rw [geom_sum_eq hp1.ne', div_div, mul_comm ((p : ℝ) - 1)]

lemma local_factor_one_le {p c : ℕ} (hp : p.Prime) :
    (1 : ℝ) ≤ ((p : ℝ) ^ (c + 1) - 1) / ((p : ℝ) ^ c * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hden_pos : 0 < (p : ℝ) ^ c * ((p : ℝ) - 1) := mul_pos (pow_pos hp_pos c) hp1_pos
  rw [one_le_div hden_pos]
  have hpc1 : (1 : ℝ) ≤ (p : ℝ) ^ c := one_le_pow₀ (by linarith)
  rw [pow_succ]; nlinarith

lemma local_factor_mono {p a c : ℕ} (hp : p.Prime) (hac : a ≤ c) :
    ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ a * ((p : ℝ) - 1)) ≤
      ((p : ℝ) ^ (c + 1) - 1) / ((p : ℝ) ^ c * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow_le : (p : ℝ) ^ a ≤ (p : ℝ) ^ c := pow_le_pow_right₀ (by linarith) hac
  calc ((p : ℝ) ^ (a + 1) - 1) * ((p : ℝ) ^ c * ((p : ℝ) - 1))
      = ((p : ℝ) * (p : ℝ) ^ (a + c) - (p : ℝ) ^ c) * ((p : ℝ) - 1) := by rw [pow_succ', pow_add]; ring
    _ ≤ ((p : ℝ) * (p : ℝ) ^ (a + c) - (p : ℝ) ^ a) * ((p : ℝ) - 1) := mul_le_mul_of_nonneg_right (by linarith) hp1_pos.le
    _ = ((p : ℝ) ^ (c + 1) - 1) * ((p : ℝ) ^ a * ((p : ℝ) - 1)) := by rw [pow_succ', pow_add]; ring

lemma prod_le_prod_subset_one_le {s t : Finset ℕ} {f : ℕ → ℝ} (h : s ⊆ t)
    (hf1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := Finset.one_le_prod fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1
  have h0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf1 i (h hi))
  nlinarith

lemma exp_rat_lt_div {a b p q : ℕ} (hb : 0 < b) (hq : 0 < q)
    (test : 27183 ^ a * q ^ b < p ^ b * 10000 ^ a) :
    exp ((a : ℝ) / b) < (p : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h10R : (0 : ℝ) < (10000 : ℝ) ^ a := by positivity
  have hq_pow : (0 : ℝ) < (q : ℝ) ^ b := pow_pos hqR b
  have htestR : (27183 : ℝ) ^ a * (q : ℝ) ^ b < (p : ℝ) ^ b * (10000 : ℝ) ^ a := by exact_mod_cast test
  have hdiv : ((27183 : ℝ) / 10000) ^ a < ((p : ℝ) / q) ^ b := by
    rw [div_pow, div_pow, div_lt_div_iff₀ h10R hq_pow]; exact htestR
  by_contra! h
  have hpow := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg p) hqR.le) h b
  rw [← exp_nat_mul] at hpow
  have ident : (b : ℝ) * ((a : ℝ) / b) = a := by field_simp [hbR.ne']
  rw [ident, show exp (a : ℝ) = exp 1 ^ a by simp] at hpow
  have he : exp 1 ≤ (27183 : ℝ) / 10000 := by linarith [exp_one_lt_d9]
  exact (not_lt_of_ge (hpow.trans (pow_le_pow_left₀ (exp_pos _).le he a))) hdiv

lemma exp_gamma_gt : (1777 : ℝ) / 1000 < exp eulerMascheroniConstant := by
  have hlog2 : Real.log 2 ≤ (69315 / 100000 : ℝ) := by
    have h := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 6
    norm_num [Finset.sum_range_succ] at h; linarith
  have hlog256 : Real.log (256 : ℝ) ≤ 8 * (69315 / 100000 : ℝ) := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith
  have hr : ((23 : ℚ) / 40 + 8 * (69315 / 100000)) < harmonic 255 := by decide +kernel
  have hrR' : ((((23 : ℚ) / 40 + 8 * (69315 / 100000)) : ℚ) : ℝ) < (harmonic 255 : ℝ) := Rat.cast_lt.mpr hr
  have hrR : (23 : ℝ) / 40 + 8 * (69315 / 100000 : ℝ) < (harmonic 255 : ℝ) := by push_cast at hrR'; exact hrR'
  have hγ : (harmonic 255 : ℝ) - Real.log 256 < eulerMascheroniConstant := by
    simpa only [eulerMascheroniSeq, Nat.cast_ofNat, show (255 : ℝ) + 1 = 256 by norm_num]
      using eulerMascheroniSeq_lt_eulerMascheroniConstant 255
  have h23_40 : (23 : ℝ) / 40 < eulerMascheroniConstant := by linarith
  have he := exp_lt_exp.mpr h23_40
  have hpow : (1777 / 1000 : ℝ) ^ (40 : ℕ) < (2.71828 : ℝ) ^ (23 : ℕ) := by norm_num
  have he1 : (2.71828 : ℝ) ^ (23 : ℕ) ≤ (exp 1) ^ (23 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 23
  have hexp23 : (exp ((23 : ℝ) / 40)) ^ (40 : ℕ) = (exp 1) ^ (23 : ℕ) := by
    rw [← exp_nat_mul, ← exp_nat_mul]; congr 1; norm_num
  have hbase : (1777 / 1000 : ℝ) < exp ((23 : ℝ) / 40) := by
    by_contra! hle
    have hp := pow_le_pow_left₀ (exp_pos _).le hle 40
    linarith
  exact hbase.trans he

end AuxVectorHelpers


lemma log_prime_gt_2 : (30 : ℝ) / 44 < Real.log 2 := by
  have he : exp ((30 : ℝ) / 44) < (2 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 30) (b := 44) (p := 2) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_3 : (48 : ℝ) / 44 < Real.log 3 := by
  have he : exp ((48 : ℝ) / 44) < (3 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 48) (b := 44) (p := 3) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_5 : (70 : ℝ) / 44 < Real.log 5 := by
  have he : exp ((70 : ℝ) / 44) < (5 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 70) (b := 44) (p := 5) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_7 : (85 : ℝ) / 44 < Real.log 7 := by
  have he : exp ((85 : ℝ) / 44) < (7 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 85) (b := 44) (p := 7) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_11 : (105 : ℝ) / 44 < Real.log 11 := by
  have he : exp ((105 : ℝ) / 44) < (11 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 105) (b := 44) (p := 11) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_13 : (112 : ℝ) / 44 < Real.log 13 := by
  have he : exp ((112 : ℝ) / 44) < (13 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 112) (b := 44) (p := 13) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_17 : (124 : ℝ) / 44 < Real.log 17 := by
  have he : exp ((124 : ℝ) / 44) < (17 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 124) (b := 44) (p := 17) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_19 : (129 : ℝ) / 44 < Real.log 19 := by
  have he : exp ((129 : ℝ) / 44) < (19 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 129) (b := 44) (p := 19) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_23 : (137 : ℝ) / 44 < Real.log 23 := by
  have he : exp ((137 : ℝ) / 44) < (23 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 137) (b := 44) (p := 23) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_29 : (148 : ℝ) / 44 < Real.log 29 := by
  have he : exp ((148 : ℝ) / 44) < (29 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 148) (b := 44) (p := 29) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_31 : (151 : ℝ) / 44 < Real.log 31 := by
  have he : exp ((151 : ℝ) / 44) < (31 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 151) (b := 44) (p := 31) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_37 : (158 : ℝ) / 44 < Real.log 37 := by
  have he : exp ((158 : ℝ) / 44) < (37 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 158) (b := 44) (p := 37) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
lemma log_prime_gt_41 : (163 : ℝ) / 44 < Real.log 41 := by
  have he : exp ((163 : ℝ) / 44) < (41 : ℝ) := by
    have hdiv := exp_rat_lt_div (a := 163) (b := 44) (p := 41) (q := 1) (by decide) (by decide) (by norm_num)
    simpa using hdiv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he

set_option maxHeartbeats 1200000 in
lemma cert_box_0_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 4) (hhi_3 : m.factorization 3 ≤ 2) (hhi_5 : m.factorization 5 ≤ 1) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1)
    (hlo_2 : 4 ≤ m.factorization 2) (hlo_3 : 2 ≤ m.factorization 3) (hlo_5 : 1 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 4 else (if p = 3 then 2 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else 0)))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (418703 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 4 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (418703 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((418703 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 4 else (if p = 3 then 2 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else 0)))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else 0)))))
  have hsub_min : ({2, 3, 5, 7, 11} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (119 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 4 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (4 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 2 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (2 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 1 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (1 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((119 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((119 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((19 : ℝ) / 8) < (119 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 19) (b := 8) (p := 119) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (19 : ℝ) / 8 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((19 : ℝ) / 8)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((19 : ℝ) / 8) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (418703 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((19 : ℝ) / 8) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_0_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 4) (hhi_3 : m.factorization 3 ≤ 2) (hhi_5 : m.factorization 5 ≤ 1) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1)
    (hlo_2 : 4 ≤ m.factorization 2) (hlo_3 : 2 ≤ m.factorization 3) (hlo_5 : 1 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 4 else (if p = 3 then 2 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (450911 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 4 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (450911 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((450911 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 4 else (if p = 3 then 2 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else 0))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (147 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 4 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (4 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 2 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (2 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 1 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (1 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((147 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((147 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((31 : ℝ) / 12) < (147 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 31) (b := 12) (p := 147) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (31 : ℝ) / 12 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((31 : ℝ) / 12)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((31 : ℝ) / 12) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (450911 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((31 : ℝ) / 12) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_0 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 36 ≤ e) (he_hi : e ≤ (1 : ℝ) / 28)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 17 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 17)
      (a := 1) (b := 36) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 17, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 17 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 4 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 36) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 36) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 36) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 36) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 36) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 36) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 4 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 28) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 2 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 28) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 1 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 28) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 28) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 28) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 1 ≤ m.factorization 13
  · exact cert_box_0_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hcj
  · have hval0 : m.factorization 13 = 0 := by omega
    have hnot_jp : 13 ∉ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; intro hne; exact hne hval0
    have hsub_pre : m.primeFactors ⊆ ({2, 3, 5, 7, 11} : Finset ℕ) := by
      intro q hq; have h_er : q ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).erase 13 :=
        Finset.mem_erase.mpr ⟨fun heq => hnot_jp (heq ▸ hq), hsub_max hq⟩
      rwa [show ({2, 3, 5, 7, 11, 13} : Finset ℕ).erase 13 = ({2, 3, 5, 7, 11} : Finset ℕ) by decide] at h_er
    exact cert_box_0_pre hm0 hsub_pre hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11

set_option maxHeartbeats 1200000 in
lemma cert_box_1 {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 2) (hhi_5 : m.factorization 5 ≤ 1) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1)
    (hlo_2 : 4 ≤ m.factorization 2) (hlo_3 : 2 ≤ m.factorization 3) (hlo_5 : 1 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 2 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (458183 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (458183 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((458183 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 4 else (if p = 3 then 2 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else 0))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (147 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 4 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (4 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 2 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (2 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 1 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (1 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((147 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((147 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((31 : ℝ) / 12) < (147 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 31) (b := 12) (p := 147) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (31 : ℝ) / 12 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((31 : ℝ) / 12)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((31 : ℝ) / 12) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (458183 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((31 : ℝ) / 12) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_1 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (3 : ℝ) / 130 ≤ e) (he_hi : e ≤ (1 : ℝ) / 36)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 17 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 17)
      (a := 3) (b := 130) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 17, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 17 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 5 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 3) (b := 130) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 3) (b := 130) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 3) (b := 130) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 3) (b := 130) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 3) (b := 130) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 3) (b := 130) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 4 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 36) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 2 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 36) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 1 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 36) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 36) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 36) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 36) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  exact cert_box_1 hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13

set_option maxHeartbeats 1200000 in
lemma cert_box_2_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 2) (hhi_5 : m.factorization 5 ≤ 1) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 2 ≤ m.factorization 3) (hlo_5 : 1 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 2 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (458183 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (458183 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((458183 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 2 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else 0))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (309 : ℝ) / 22 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 2 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (2 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 1 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (1 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((309 : ℚ) / 22) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((309 : ℚ) / 22 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((21 : ℝ) / 8) < (309 : ℝ) / 22 := by
    have hd := exp_rat_lt_div (a := 21) (b := 8) (p := 309) (q := 22)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (21 : ℝ) / 8 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((21 : ℝ) / 8)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((21 : ℝ) / 8) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (458183 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((21 : ℝ) / 8) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_2_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 1) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 1 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (469932 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (469932 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((469932 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else 0))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (333 : ℝ) / 22 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 1 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (1 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((333 : ℚ) / 22) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((333 : ℚ) / 22 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((8 : ℝ) / 3) < (333 : ℝ) / 22 := by
    have hd := exp_rat_lt_div (a := 8) (b := 3) (p := 333) (q := 22)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (8 : ℝ) / 3 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((8 : ℝ) / 3)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((8 : ℝ) / 3) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (469932 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((8 : ℝ) / 3) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_2 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 45 ≤ e) (he_hi : e ≤ (3 : ℝ) / 130)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 17 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 17)
      (a := 1) (b := 45) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 17, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 17 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 5 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 45) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 3 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 45) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 45) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 45) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 45) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 45) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 5 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 3) (b := 130) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 2 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 3) (b := 130) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 1 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 3) (b := 130) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 3) (b := 130) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 3) (b := 130) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 3) (b := 130) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 3 ≤ m.factorization 3
  · exact cert_box_2_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hlo_2 hcj hlo_5 hlo_7 hlo_11 hlo_13
  · have hhi_pre_3 : m.factorization 3 ≤ 2 := by omega
    exact cert_box_2_pre hm0 hsub_max hhi_2 hhi_pre_3 hhi_5 hhi_7 hhi_11 hhi_13 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13

set_option maxHeartbeats 1200000 in
lemma cert_box_3_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 1) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 1 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (469932 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (469932 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((469932 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else 0))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (333 : ℝ) / 22 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 1 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (1 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((333 : ℚ) / 22) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((333 : ℚ) / 22 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((8 : ℝ) / 3) < (333 : ℝ) / 22 := by
    have hd := exp_rat_lt_div (a := 8) (b := 3) (p := 333) (q := 22)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (8 : ℝ) / 3 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((8 : ℝ) / 3)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((8 : ℝ) / 3) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (469932 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((8 : ℝ) / 3) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_3_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (485596 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (485596 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((485596 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else 0))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (184 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((184 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((184 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((11 : ℝ) / 4) < (184 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 11) (b := 4) (p := 184) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (11 : ℝ) / 4 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((11 : ℝ) / 4)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((11 : ℝ) / 4) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (485596 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((11 : ℝ) / 4) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_3 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (3 : ℝ) / 148 ≤ e) (he_hi : e ≤ (1 : ℝ) / 45)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 17 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 17)
      (a := 3) (b := 148) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 17, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 17 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 5 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 3) (b := 148) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 3 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 3) (b := 148) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 3) (b := 148) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 3) (b := 148) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 3) (b := 148) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 3) (b := 148) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 5 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 45) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 3 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 45) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 1 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 45) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 45) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 45) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 45) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 2 ≤ m.factorization 5
  · exact cert_box_3_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hlo_2 hlo_3 hcj hlo_7 hlo_11 hlo_13
  · have hhi_pre_5 : m.factorization 5 ≤ 1 := by omega
    exact cert_box_3_pre hm0 hsub_max hhi_2 hhi_3 hhi_pre_5 hhi_7 hhi_11 hhi_13 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13

set_option maxHeartbeats 1200000 in
lemma cert_box_4_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (485596 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (485596 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((485596 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else 0))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else 0))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (184 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((184 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((184 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((11 : ℝ) / 4) < (184 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 11) (b := 4) (p := 184) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (11 : ℝ) / 4 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((11 : ℝ) / 4)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((11 : ℝ) / 4) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (485596 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((11 : ℝ) / 4) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_4_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 0)))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (514160 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (514160 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((514160 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 0)))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else 0)))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (215 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((215 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((215 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((35 : ℝ) / 12) < (215 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 35) (b := 12) (p := 215) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (35 : ℝ) / 12 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((35 : ℝ) / 12)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((35 : ℝ) / 12) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (514160 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((35 : ℝ) / 12) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_4 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 51 ≤ e) (he_hi : e ≤ (3 : ℝ) / 148)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 19 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 19)
      (a := 1) (b := 51) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 19, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 19 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 5 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 51) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 3 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 51) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 51) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 51) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 51) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 51) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_17 : m.factorization 17 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 51) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (17 ^ 1) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (17 ^ (1 + 1)) = 307 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 5 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 3) (b := 148) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 3 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 3) (b := 148) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 2 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 3) (b := 148) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 3) (b := 148) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 3) (b := 148) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 3) (b := 148) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 1 ≤ m.factorization 17
  · exact cert_box_4_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hcj
  · have hval0 : m.factorization 17 = 0 := by omega
    have hnot_jp : 17 ∉ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; intro hne; exact hne hval0
    have hsub_pre : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
      intro q hq; have h_er : q ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ).erase 17 :=
        Finset.mem_erase.mpr ⟨fun heq => hnot_jp (heq ▸ hq), hsub_max hq⟩
      rwa [show ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ).erase 17 = ({2, 3, 5, 7, 11, 13} : Finset ℕ) by decide] at h_er
    exact cert_box_4_pre hm0 hsub_pre hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13

set_option maxHeartbeats 1200000 in
lemma cert_box_5_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 0)))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (514160 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (514160 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((514160 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else 0)))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else 0)))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (215 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((215 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((215 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((35 : ℝ) / 12) < (215 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 35) (b := 12) (p := 215) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (35 : ℝ) / 12 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((35 : ℝ) / 12)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((35 : ℝ) / 12) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (514160 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((35 : ℝ) / 12) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_5_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 0))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (541221 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (541221 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((541221 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 0))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else 0))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (989 : ℝ) / 44 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((989 : ℚ) / 44) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((989 : ℚ) / 44 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((37 : ℝ) / 12) < (989 : ℝ) / 44 := by
    have hd := exp_rat_lt_div (a := 37) (b := 12) (p := 989) (q := 44)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (37 : ℝ) / 12 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((37 : ℝ) / 12)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((37 : ℝ) / 12) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (541221 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((37 : ℝ) / 12) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_5 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 60 ≤ e) (he_hi : e ≤ (1 : ℝ) / 51)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 23 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 23)
      (a := 1) (b := 60) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 23, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 23 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 5 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 60) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 3 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 60) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 60) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 60) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 60) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 60) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_17 : m.factorization 17 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 60) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (17 ^ 1) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (17 ^ (1 + 1)) = 307 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_19 : m.factorization 19 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 60) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (19 ^ 1) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (19 ^ (1 + 1)) = 381 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 5 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 51) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 3 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 51) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 2 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 51) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 51) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 51) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 51) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_17 : 1 ≤ m.factorization 17 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 51) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (17 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (17 ^ (0 + 1)) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 1 ≤ m.factorization 19
  · exact cert_box_5_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hcj
  · have hval0 : m.factorization 19 = 0 := by omega
    have hnot_jp : 19 ∉ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; intro hne; exact hne hval0
    have hsub_pre : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) := by
      intro q hq; have h_er : q ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ).erase 19 :=
        Finset.mem_erase.mpr ⟨fun heq => hnot_jp (heq ▸ hq), hsub_max hq⟩
      rwa [show ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ).erase 19 = ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) by decide] at h_er
    exact cert_box_5_pre hm0 hsub_pre hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17

set_option maxHeartbeats 1200000 in
lemma cert_box_6_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 0))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (541221 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (541221 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((541221 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else 0))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else 0))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (989 : ℝ) / 44 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((989 : ℚ) / 44) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((989 : ℚ) / 44 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((37 : ℝ) / 12) < (989 : ℝ) / 44 := by
    have hd := exp_rat_lt_div (a := 37) (b := 12) (p := 989) (q := 44)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (37 : ℝ) / 12 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((37 : ℝ) / 12)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((37 : ℝ) / 12) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (541221 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((37 : ℝ) / 12) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_6_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 0)))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (564753 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (564753 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((564753 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 0)))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else 0)))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (563 : ℝ) / 22 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((563 : ℚ) / 22) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((563 : ℚ) / 22 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((51 : ℝ) / 16) < (563 : ℝ) / 22 := by
    have hd := exp_rat_lt_div (a := 51) (b := 16) (p := 563) (q := 22)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (51 : ℝ) / 16 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((51 : ℝ) / 16)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((51 : ℝ) / 16) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (564753 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((51 : ℝ) / 16) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_6 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 76 ≤ e) (he_hi : e ≤ (1 : ℝ) / 60)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 29 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 29)
      (a := 1) (b := 76) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 29, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 29 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 5 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 76) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 3 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 76) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 76) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 76) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 76) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 76) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_17 : m.factorization 17 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 76) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (17 ^ 1) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (17 ^ (1 + 1)) = 307 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_19 : m.factorization 19 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 76) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (19 ^ 1) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (19 ^ (1 + 1)) = 381 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_23 : m.factorization 23 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 76) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (23 ^ 1) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (23 ^ (1 + 1)) = 553 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 5 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 60) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 3 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 60) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 2 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 60) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 60) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 60) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 60) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_17 : 1 ≤ m.factorization 17 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 60) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (17 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (17 ^ (0 + 1)) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_19 : 1 ≤ m.factorization 19 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 60) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (19 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (19 ^ (0 + 1)) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 1 ≤ m.factorization 23
  · exact cert_box_6_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hcj
  · have hval0 : m.factorization 23 = 0 := by omega
    have hnot_jp : 23 ∉ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; intro hne; exact hne hval0
    have hsub_pre : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
      intro q hq; have h_er : q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).erase 23 :=
        Finset.mem_erase.mpr ⟨fun heq => hnot_jp (heq ▸ hq), hsub_max hq⟩
      rwa [show ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).erase 23 = ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) by decide] at h_er
    exact cert_box_6_pre hm0 hsub_pre hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19

set_option maxHeartbeats 1200000 in
lemma cert_box_7_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 5) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1)
    (hlo_2 : 5 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 0)))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (564753 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 5 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (564753 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((564753 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 5 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 0)))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else 0)))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (563 : ℝ) / 22 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 5 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (5 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((563 : ℚ) / 22) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((563 : ℚ) / 22 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((51 : ℝ) / 16) < (563 : ℝ) / 22 := by
    have hd := exp_rat_lt_div (a := 51) (b := 16) (p := 563) (q := 22)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (51 : ℝ) / 16 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((51 : ℝ) / 16)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((51 : ℝ) / 16) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (564753 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((51 : ℝ) / 16) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_7_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 0)))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (569235 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (569235 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((569235 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 0)))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else 0)))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (289 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((289 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((289 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((13 : ℝ) / 4) < (289 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 13) (b := 4) (p := 289) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (13 : ℝ) / 4 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((13 : ℝ) / 4)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((13 : ℝ) / 4) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (569235 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((13 : ℝ) / 4) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_7 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 90 ≤ e) (he_hi : e ≤ (1 : ℝ) / 76)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 29 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 29)
      (a := 1) (b := 90) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 29, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 29 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 6 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 90) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 6) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (6 + 1)) = 255 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 3 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 90) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 90) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 90) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 90) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 90) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_17 : m.factorization 17 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 90) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (17 ^ 1) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (17 ^ (1 + 1)) = 307 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_19 : m.factorization 19 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 90) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (19 ^ 1) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (19 ^ (1 + 1)) = 381 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_23 : m.factorization 23 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 90) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (23 ^ 1) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (23 ^ (1 + 1)) = 553 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 5 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 76) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 3 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 76) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 2 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 76) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 76) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 76) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 76) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_17 : 1 ≤ m.factorization 17 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 76) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (17 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (17 ^ (0 + 1)) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_19 : 1 ≤ m.factorization 19 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 76) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (19 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (19 ^ (0 + 1)) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_23 : 1 ≤ m.factorization 23 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 76) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (23 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (23 ^ (0 + 1)) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 6 ≤ m.factorization 2
  · exact cert_box_7_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hcj hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23
  · have hhi_pre_2 : m.factorization 2 ≤ 5 := by omega
    exact cert_box_7_pre hm0 hsub_max hhi_pre_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23

set_option maxHeartbeats 1200000 in
lemma cert_box_8_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 0)))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (569235 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (569235 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((569235 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else 0)))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else 0)))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (289 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((289 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((289 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((13 : ℝ) / 4) < (289 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 13) (b := 4) (p := 289) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (13 : ℝ) / 4 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((13 : ℝ) / 4)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((13 : ℝ) / 4) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (569235 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((13 : ℝ) / 4) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_8_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else 0))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (588863 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (588863 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((588863 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else 0))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else 0))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (326 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((326 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((326 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((27 : ℝ) / 8) < (326 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 27) (b := 8) (p := 326) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (27 : ℝ) / 8 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((27 : ℝ) / 8)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((27 : ℝ) / 8) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (588863 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((27 : ℝ) / 8) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_8 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 101 ≤ e) (he_hi : e ≤ (1 : ℝ) / 90)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 31 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 31)
      (a := 1) (b := 101) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 31, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 31 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 6 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 101) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 6) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (6 + 1)) = 255 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 3 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 101) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 101) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 101) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 101) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 101) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_17 : m.factorization 17 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 101) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (17 ^ 1) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (17 ^ (1 + 1)) = 307 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_19 : m.factorization 19 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 101) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (19 ^ 1) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (19 ^ (1 + 1)) = 381 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_23 : m.factorization 23 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 101) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (23 ^ 1) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (23 ^ (1 + 1)) = 553 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_29 : m.factorization 29 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 101) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (29 ^ 1) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (29 ^ (1 + 1)) = 871 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 6 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 90) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 3 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 90) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 2 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 90) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 90) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 90) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 90) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_17 : 1 ≤ m.factorization 17 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 90) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (17 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (17 ^ (0 + 1)) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_19 : 1 ≤ m.factorization 19 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 90) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (19 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (19 ^ (0 + 1)) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_23 : 1 ≤ m.factorization 23 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 90) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (23 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (23 ^ (0 + 1)) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 1 ≤ m.factorization 29
  · exact cert_box_8_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hcj
  · have hval0 : m.factorization 29 = 0 := by omega
    have hnot_jp : 29 ∉ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; intro hne; exact hne hval0
    have hsub_pre : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
      intro q hq; have h_er : q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).erase 29 :=
        Finset.mem_erase.mpr ⟨fun heq => hnot_jp (heq ▸ hq), hsub_max hq⟩
      rwa [show ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).erase 29 = ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) by decide] at h_er
    exact cert_box_8_pre hm0 hsub_pre hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23

set_option maxHeartbeats 1200000 in
lemma cert_box_9_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else 0))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (588863 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (588863 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((588863 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else 0))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else 0))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (326 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((326 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((326 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((27 : ℝ) / 8) < (326 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 27) (b := 8) (p := 326) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (27 : ℝ) / 8 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((27 : ℝ) / 8)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((27 : ℝ) / 8) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (588863 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((27 : ℝ) / 8) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_9_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1) (hhi_31 : m.factorization 31 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) (hlo_31 : 1 ≤ m.factorization 31) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (607859 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
      · rw [show cMax 31 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_31
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
      · exact local_factor_one_le (by norm_num : Nat.Prime 31)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (607859 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((607859 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else (if p = 31 then 151 else 0)))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 31 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (1455 : ℝ) / 44 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 31 = 1 by decide, show lpVal 31 = 151 by decide]
        have hlp := log_prime_gt_31; have hcm : (1 : ℝ) ≤ m.factorization 31 := by exact_mod_cast hlo_31
        have hlp_pos : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((1455 : ℚ) / 44) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((1455 : ℚ) / 44 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((55 : ℝ) / 16) < (1455 : ℝ) / 44 := by
    have hd := exp_rat_lt_div (a := 55) (b := 16) (p := 1455) (q := 44)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (55 : ℝ) / 16 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((55 : ℝ) / 16)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((55 : ℝ) / 16) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (607859 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((55 : ℝ) / 16) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_9 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 109 ≤ e) (he_hi : e ≤ (1 : ℝ) / 101)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 37 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 37)
      (a := 1) (b := 109) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 37, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 37 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 6 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 6) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (6 + 1)) = 255 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 3 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_17 : m.factorization 17 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (17 ^ 1) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (17 ^ (1 + 1)) = 307 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_19 : m.factorization 19 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (19 ^ 1) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (19 ^ (1 + 1)) = 381 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_23 : m.factorization 23 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (23 ^ 1) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (23 ^ (1 + 1)) = 553 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_29 : m.factorization 29 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (29 ^ 1) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (29 ^ (1 + 1)) = 871 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_31 : m.factorization 31 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 31) (a := 1) (b := 109) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (31 ^ 1) = 32 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (31 ^ (1 + 1)) = 993 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 6 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 101) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 3 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 101) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 2 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 101) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 101) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 101) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 101) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_17 : 1 ≤ m.factorization 17 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 101) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (17 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (17 ^ (0 + 1)) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_19 : 1 ≤ m.factorization 19 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 101) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (19 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (19 ^ (0 + 1)) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_23 : 1 ≤ m.factorization 23 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 101) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (23 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (23 ^ (0 + 1)) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_29 : 1 ≤ m.factorization 29 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 101) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (29 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (29 ^ (0 + 1)) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 1 ≤ m.factorization 31
  · exact cert_box_9_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hhi_31 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hlo_29 hcj
  · have hval0 : m.factorization 31 = 0 := by omega
    have hnot_jp : 31 ∉ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; intro hne; exact hne hval0
    have hsub_pre : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
      intro q hq; have h_er : q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ).erase 31 :=
        Finset.mem_erase.mpr ⟨fun heq => hnot_jp (heq ▸ hq), hsub_max hq⟩
      rwa [show ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ).erase 31 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) by decide] at h_er
    exact cert_box_9_pre hm0 hsub_pre hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hlo_29

set_option maxHeartbeats 1200000 in
lemma cert_box_10_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 1) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1) (hhi_31 : m.factorization 31 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 1 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) (hlo_31 : 1 ≤ m.factorization 31) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (607859 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
      · rw [show cMax 31 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_31
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
      · exact local_factor_one_le (by norm_num : Nat.Prime 31)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (607859 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((607859 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else (if p = 31 then 151 else 0)))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 31 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (1455 : ℝ) / 44 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 1 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (1 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 31 = 1 by decide, show lpVal 31 = 151 by decide]
        have hlp := log_prime_gt_31; have hcm : (1 : ℝ) ≤ m.factorization 31 := by exact_mod_cast hlo_31
        have hlp_pos : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((1455 : ℚ) / 44) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((1455 : ℚ) / 44 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((55 : ℝ) / 16) < (1455 : ℝ) / 44 := by
    have hd := exp_rat_lt_div (a := 55) (b := 16) (p := 1455) (q := 44)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (55 : ℝ) / 16 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((55 : ℝ) / 16)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((55 : ℝ) / 16) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (607859 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((55 : ℝ) / 16) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_10_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 2) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1) (hhi_31 : m.factorization 31 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 2 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) (hlo_31 : 1 ≤ m.factorization 31) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (618714 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
      · rw [show cMax 31 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_31
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
      · exact local_factor_one_le (by norm_num : Nat.Prime 31)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (618714 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((618714 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else (if p = 31 then 151 else 0)))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 31 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (35 : ℝ) / 1 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 2 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (2 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 31 = 1 by decide, show lpVal 31 = 151 by decide]
        have hlp := log_prime_gt_31; have hcm : (1 : ℝ) ≤ m.factorization 31 := by exact_mod_cast hlo_31
        have hlp_pos : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((35 : ℚ) / 1) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((35 : ℚ) / 1 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((7 : ℝ) / 2) < (35 : ℝ) / 1 := by
    have hd := exp_rat_lt_div (a := 7) (b := 2) (p := 35) (q := 1)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (7 : ℝ) / 2 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((7 : ℝ) / 2)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((7 : ℝ) / 2) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (618714 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((7 : ℝ) / 2) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_10 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 113 ≤ e) (he_hi : e ≤ (1 : ℝ) / 109)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 37 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 37)
      (a := 1) (b := 113) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 37, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 37 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 6 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 6) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (6 + 1)) = 255 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 3 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 2) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (2 + 1)) = 400 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_17 : m.factorization 17 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (17 ^ 1) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (17 ^ (1 + 1)) = 307 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_19 : m.factorization 19 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (19 ^ 1) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (19 ^ (1 + 1)) = 381 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_23 : m.factorization 23 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (23 ^ 1) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (23 ^ (1 + 1)) = 553 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_29 : m.factorization 29 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (29 ^ 1) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (29 ^ (1 + 1)) = 871 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_31 : m.factorization 31 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 31) (a := 1) (b := 113) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (31 ^ 1) = 32 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (31 ^ (1 + 1)) = 993 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 6 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 3 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 2 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 1 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_17 : 1 ≤ m.factorization 17 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (17 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (17 ^ (0 + 1)) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_19 : 1 ≤ m.factorization 19 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (19 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (19 ^ (0 + 1)) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_23 : 1 ≤ m.factorization 23 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (23 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (23 ^ (0 + 1)) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_29 : 1 ≤ m.factorization 29 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (29 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (29 ^ (0 + 1)) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_31 : 1 ≤ m.factorization 31 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 31) (a := 1) (b := 109) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (31 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (31 ^ (0 + 1)) = 32 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 2 ≤ m.factorization 7
  · exact cert_box_10_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hhi_31 hlo_2 hlo_3 hlo_5 hcj hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hlo_29 hlo_31
  · have hhi_pre_7 : m.factorization 7 ≤ 1 := by omega
    exact cert_box_10_pre hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_pre_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hhi_31 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hlo_29 hlo_31

set_option maxHeartbeats 1200000 in
lemma cert_box_11_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 3) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 2) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1) (hhi_31 : m.factorization 31 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 3 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 2 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) (hlo_31 : 1 ≤ m.factorization 31) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (618714 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 3 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
      · rw [show cMax 31 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_31
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
      · exact local_factor_one_le (by norm_num : Nat.Prime 31)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (618714 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((618714 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 3 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else (if p = 31 then 151 else 0)))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 31 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (35 : ℝ) / 1 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 3 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (3 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 2 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (2 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 31 = 1 by decide, show lpVal 31 = 151 by decide]
        have hlp := log_prime_gt_31; have hcm : (1 : ℝ) ≤ m.factorization 31 := by exact_mod_cast hlo_31
        have hlp_pos : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((35 : ℚ) / 1) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((35 : ℚ) / 1 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((7 : ℝ) / 2) < (35 : ℝ) / 1 := by
    have hd := exp_rat_lt_div (a := 7) (b := 2) (p := 35) (q := 1)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (7 : ℝ) / 2 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((7 : ℝ) / 2)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((7 : ℝ) / 2) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (618714 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((7 : ℝ) / 2) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_11_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 4) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 2) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1) (hhi_31 : m.factorization 31 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 4 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 2 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) (hlo_31 : 1 ≤ m.factorization 31) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 4 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (623870 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 4 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
      · rw [show cMax 31 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_31
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
      · exact local_factor_one_le (by norm_num : Nat.Prime 31)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (623870 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((623870 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 4 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else (if p = 31 then 151 else 0)))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 31 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (397 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 4 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (4 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 2 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (2 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 31 = 1 by decide, show lpVal 31 = 151 by decide]
        have hlp := log_prime_gt_31; have hcm : (1 : ℝ) ≤ m.factorization 31 := by exact_mod_cast hlo_31
        have hlp_pos : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((397 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((397 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((43 : ℝ) / 12) < (397 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 43) (b := 12) (p := 397) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (43 : ℝ) / 12 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((43 : ℝ) / 12)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((43 : ℝ) / 12) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (623870 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((43 : ℝ) / 12) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_11 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 133 ≤ e) (he_hi : e ≤ (1 : ℝ) / 113)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 37 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 37)
      (a := 1) (b := 133) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 37, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 37 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 6 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 6) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (6 + 1)) = 255 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 4 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 4) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (4 + 1)) = 364 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 2) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (2 + 1)) = 400 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_17 : m.factorization 17 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (17 ^ 1) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (17 ^ (1 + 1)) = 307 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_19 : m.factorization 19 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (19 ^ 1) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (19 ^ (1 + 1)) = 381 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_23 : m.factorization 23 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (23 ^ 1) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (23 ^ (1 + 1)) = 553 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_29 : m.factorization 29 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (29 ^ 1) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (29 ^ (1 + 1)) = 871 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_31 : m.factorization 31 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 31) (a := 1) (b := 133) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (31 ^ 1) = 32 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (31 ^ (1 + 1)) = 993 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 6 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 3 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 2 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 2 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_17 : 1 ≤ m.factorization 17 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (17 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (17 ^ (0 + 1)) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_19 : 1 ≤ m.factorization 19 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (19 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (19 ^ (0 + 1)) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_23 : 1 ≤ m.factorization 23 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (23 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (23 ^ (0 + 1)) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_29 : 1 ≤ m.factorization 29 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (29 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (29 ^ (0 + 1)) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_31 : 1 ≤ m.factorization 31 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 31) (a := 1) (b := 113) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (31 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (31 ^ (0 + 1)) = 32 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 4 ≤ m.factorization 3
  · exact cert_box_11_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hhi_31 hlo_2 hcj hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hlo_29 hlo_31
  · have hhi_pre_3 : m.factorization 3 ≤ 3 := by omega
    exact cert_box_11_pre hm0 hsub_max hhi_2 hhi_pre_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hhi_31 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hlo_29 hlo_31

set_option maxHeartbeats 1200000 in
lemma cert_box_12_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 4) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 2) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1) (hhi_31 : m.factorization 31 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 4 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 2 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) (hlo_31 : 1 ≤ m.factorization 31) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 4 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (623870 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 4 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
      · rw [show cMax 31 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_31
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
      · exact local_factor_one_le (by norm_num : Nat.Prime 31)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (623870 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((623870 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 4 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else 0)))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else (if p = 31 then 151 else 0)))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 31 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (397 : ℝ) / 11 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 4 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (4 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 2 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (2 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 31 = 1 by decide, show lpVal 31 = 151 by decide]
        have hlp := log_prime_gt_31; have hcm : (1 : ℝ) ≤ m.factorization 31 := by exact_mod_cast hlo_31
        have hlp_pos : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((397 : ℚ) / 11) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((397 : ℚ) / 11 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((43 : ℝ) / 12) < (397 : ℝ) / 11 := by
    have hd := exp_rat_lt_div (a := 43) (b := 12) (p := 397) (q := 11)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (43 : ℝ) / 12 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((43 : ℝ) / 12)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((43 : ℝ) / 12) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (623870 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((43 : ℝ) / 12) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_12_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 4) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 2) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1) (hhi_31 : m.factorization 31 ≤ 1) (hhi_37 : m.factorization 37 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 4 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 2 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) (hlo_31 : 1 ≤ m.factorization 31) (hlo_37 : 1 ≤ m.factorization 37) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 4 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else (if p = 37 then 1 else 0))))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (640731 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 4 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
      · rw [show cMax 31 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_31
      · rw [show cMax 37 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_37
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
      · exact local_factor_one_le (by norm_num : Nat.Prime 31)
      · exact local_factor_one_le (by norm_num : Nat.Prime 37)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (640731 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((640731 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 4 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else (if p = 37 then 1 else 0))))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else (if p = 31 then 151 else (if p = 37 then 158 else 0))))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 31 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 37 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (873 : ℝ) / 22 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 4 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (4 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 2 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (2 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 31 = 1 by decide, show lpVal 31 = 151 by decide]
        have hlp := log_prime_gt_31; have hcm : (1 : ℝ) ≤ m.factorization 31 := by exact_mod_cast hlo_31
        have hlp_pos : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 37 = 1 by decide, show lpVal 37 = 158 by decide]
        have hlp := log_prime_gt_37; have hcm : (1 : ℝ) ≤ m.factorization 37 := by exact_mod_cast hlo_37
        have hlp_pos : (0 : ℝ) < Real.log 37 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((873 : ℚ) / 22) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((873 : ℚ) / 22 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((29 : ℝ) / 8) < (873 : ℝ) / 22 := by
    have hd := exp_rat_lt_div (a := 29) (b := 8) (p := 873) (q := 22)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (29 : ℝ) / 8 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((29 : ℝ) / 8)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((29 : ℝ) / 8) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (640731 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((29 : ℝ) / 8) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_12 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 138 ≤ e) (he_hi : e ≤ (1 : ℝ) / 133)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 41 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 41)
      (a := 1) (b := 138) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 41, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 41 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 6 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 6) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (6 + 1)) = 255 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 4 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 4) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (4 + 1)) = 364 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 2) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (2 + 1)) = 400 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_17 : m.factorization 17 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (17 ^ 1) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (17 ^ (1 + 1)) = 307 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_19 : m.factorization 19 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (19 ^ 1) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (19 ^ (1 + 1)) = 381 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_23 : m.factorization 23 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (23 ^ 1) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (23 ^ (1 + 1)) = 553 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_29 : m.factorization 29 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (29 ^ 1) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (29 ^ (1 + 1)) = 871 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_31 : m.factorization 31 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 31) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (31 ^ 1) = 32 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (31 ^ (1 + 1)) = 993 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_37 : m.factorization 37 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 37) (a := 1) (b := 138) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (37 ^ 1) = 38 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (37 ^ (1 + 1)) = 1407 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 6 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 4 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 2 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 2 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_17 : 1 ≤ m.factorization 17 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (17 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (17 ^ (0 + 1)) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_19 : 1 ≤ m.factorization 19 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (19 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (19 ^ (0 + 1)) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_23 : 1 ≤ m.factorization 23 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (23 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (23 ^ (0 + 1)) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_29 : 1 ≤ m.factorization 29 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (29 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (29 ^ (0 + 1)) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_31 : 1 ≤ m.factorization 31 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 31) (a := 1) (b := 133) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (31 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (31 ^ (0 + 1)) = 32 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 1 ≤ m.factorization 37
  · exact cert_box_12_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hhi_31 hhi_37 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hlo_29 hlo_31 hcj
  · have hval0 : m.factorization 37 = 0 := by omega
    have hnot_jp : 37 ∉ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; intro hne; exact hne hval0
    have hsub_pre : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by
      intro q hq; have h_er : q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ).erase 37 :=
        Finset.mem_erase.mpr ⟨fun heq => hnot_jp (heq ▸ hq), hsub_max hq⟩
      rwa [show ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ).erase 37 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) by decide] at h_er
    exact cert_box_12_pre hm0 hsub_pre hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hhi_31 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hlo_29 hlo_31

set_option maxHeartbeats 1200000 in
lemma cert_box_13_pre {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 4) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 2) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1) (hhi_31 : m.factorization 31 ≤ 1) (hhi_37 : m.factorization 37 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 4 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 2 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) (hlo_31 : 1 ≤ m.factorization 31) (hlo_37 : 1 ≤ m.factorization 37) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 4 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else (if p = 37 then 1 else 0))))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (640731 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 4 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
      · rw [show cMax 31 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_31
      · rw [show cMax 37 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_37
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
      · exact local_factor_one_le (by norm_num : Nat.Prime 31)
      · exact local_factor_one_le (by norm_num : Nat.Prime 37)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (640731 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((640731 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 4 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else (if p = 37 then 1 else 0))))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else (if p = 31 then 151 else (if p = 37 then 158 else 0))))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 31 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 37 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (873 : ℝ) / 22 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 4 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (4 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 2 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (2 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 31 = 1 by decide, show lpVal 31 = 151 by decide]
        have hlp := log_prime_gt_31; have hcm : (1 : ℝ) ≤ m.factorization 31 := by exact_mod_cast hlo_31
        have hlp_pos : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 37 = 1 by decide, show lpVal 37 = 158 by decide]
        have hlp := log_prime_gt_37; have hcm : (1 : ℝ) ≤ m.factorization 37 := by exact_mod_cast hlo_37
        have hlp_pos : (0 : ℝ) < Real.log 37 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((873 : ℚ) / 22) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((873 : ℚ) / 22 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((29 : ℝ) / 8) < (873 : ℝ) / 22 := by
    have hd := exp_rat_lt_div (a := 29) (b := 8) (p := 873) (q := 22)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (29 : ℝ) / 8 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((29 : ℝ) / 8)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((29 : ℝ) / 8) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (640731 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((29 : ℝ) / 8) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 1200000 in
lemma cert_box_13_post {m : ℕ} (hm0 : 0 < m)
    (hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ))
    (hhi_2 : m.factorization 2 ≤ 6) (hhi_3 : m.factorization 3 ≤ 4) (hhi_5 : m.factorization 5 ≤ 2) (hhi_7 : m.factorization 7 ≤ 2) (hhi_11 : m.factorization 11 ≤ 1) (hhi_13 : m.factorization 13 ≤ 1) (hhi_17 : m.factorization 17 ≤ 1) (hhi_19 : m.factorization 19 ≤ 1) (hhi_23 : m.factorization 23 ≤ 1) (hhi_29 : m.factorization 29 ≤ 1) (hhi_31 : m.factorization 31 ≤ 1) (hhi_37 : m.factorization 37 ≤ 1) (hhi_41 : m.factorization 41 ≤ 1)
    (hlo_2 : 6 ≤ m.factorization 2) (hlo_3 : 4 ≤ m.factorization 3) (hlo_5 : 2 ≤ m.factorization 5) (hlo_7 : 2 ≤ m.factorization 7) (hlo_11 : 1 ≤ m.factorization 11) (hlo_13 : 1 ≤ m.factorization 13) (hlo_17 : 1 ≤ m.factorization 17) (hlo_19 : 1 ≤ m.factorization 19) (hlo_23 : 1 ≤ m.factorization 23) (hlo_29 : 1 ≤ m.factorization 29) (hlo_31 : 1 ≤ m.factorization 31) (hlo_37 : 1 ≤ m.factorization 37) (hlo_41 : 1 ≤ m.factorization 41) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  let cMax (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 4 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else (if p = 37 then 1 else (if p = 41 then 1 else 0)))))))))))))
  have hab_le : (σ 1 m : ℝ) / m ≤ (656358 : ℝ) / 100000 := by
    rw [abundancy_eq_prod_primeFactors hm0]
    have hstep1 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (local_factor_one_le (Nat.prime_of_mem_primeFactors hp))) (fun p hp => ?_)
      have hpS := hsub_max hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMax 2 = 6 by decide]; exact local_factor_mono (by norm_num) hhi_2
      · rw [show cMax 3 = 4 by decide]; exact local_factor_mono (by norm_num) hhi_3
      · rw [show cMax 5 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_5
      · rw [show cMax 7 = 2 by decide]; exact local_factor_mono (by norm_num) hhi_7
      · rw [show cMax 11 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_11
      · rw [show cMax 13 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_13
      · rw [show cMax 17 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_17
      · rw [show cMax 19 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_19
      · rw [show cMax 23 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_23
      · rw [show cMax 29 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_29
      · rw [show cMax 31 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_31
      · rw [show cMax 37 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_37
      · rw [show cMax 41 = 1 by decide]; exact local_factor_mono (by norm_num) hhi_41
    have hstep2 :
        (∏ p ∈ m.primeFactors, (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1)))) ≤
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), (((p : ℝ) ^ (cMax p + 1) - 1) / ((p : ℝ) ^ cMax p * ((p : ℝ) - 1))) := by
      refine prod_le_prod_subset_one_le hsub_max (fun p hpS => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact local_factor_one_le (by norm_num : Nat.Prime 2)
      · exact local_factor_one_le (by norm_num : Nat.Prime 3)
      · exact local_factor_one_le (by norm_num : Nat.Prime 5)
      · exact local_factor_one_le (by norm_num : Nat.Prime 7)
      · exact local_factor_one_le (by norm_num : Nat.Prime 11)
      · exact local_factor_one_le (by norm_num : Nat.Prime 13)
      · exact local_factor_one_le (by norm_num : Nat.Prime 17)
      · exact local_factor_one_le (by norm_num : Nat.Prime 19)
      · exact local_factor_one_le (by norm_num : Nat.Prime 23)
      · exact local_factor_one_le (by norm_num : Nat.Prime 29)
      · exact local_factor_one_le (by norm_num : Nat.Prime 31)
      · exact local_factor_one_le (by norm_num : Nat.Prime 37)
      · exact local_factor_one_le (by norm_num : Nat.Prime 41)
    have hq_prod :
        (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) ≤
        (656358 : ℚ) / 100000 := by decide +kernel
    have hr_prod' : (((∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), (((p : ℚ) ^ (cMax p + 1) - 1) / ((p : ℚ) ^ cMax p * ((p : ℚ) - 1)))) : ℚ) : ℝ) ≤
        (((656358 : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_mono hq_prod
    push_cast at hr_prod'
    linarith
  let cMin (p : ℕ) : ℕ := (if p = 2 then 6 else (if p = 3 then 4 else (if p = 5 then 2 else (if p = 7 then 2 else (if p = 11 then 1 else (if p = 13 then 1 else (if p = 17 then 1 else (if p = 19 then 1 else (if p = 23 then 1 else (if p = 29 then 1 else (if p = 31 then 1 else (if p = 37 then 1 else (if p = 41 then 1 else 0)))))))))))))
  let lpVal (p : ℕ) : ℕ := (if p = 2 then 30 else (if p = 3 then 48 else (if p = 5 then 70 else (if p = 7 then 85 else (if p = 11 then 105 else (if p = 13 then 112 else (if p = 17 then 124 else (if p = 19 then 129 else (if p = 23 then 137 else (if p = 29 then 148 else (if p = 31 then 151 else (if p = 37 then 158 else (if p = 41 then 163 else 0)))))))))))))
  have hsub_min : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hne : m.factorization 2 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 3 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 5 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 7 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 11 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 13 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 17 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 19 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 23 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 29 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 31 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 37 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    · have hne : m.factorization 41 ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hlog_m_gt : (1909 : ℝ) / 44 ≤ Real.log (m : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
    have h1 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), (cMin p : ℝ) * ((lpVal p : ℝ) / 44)) ≤
        ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hpS => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show cMin 2 = 6 by decide, show lpVal 2 = 30 by decide]
        have hlp := log_prime_gt_2; have hcm : (6 : ℝ) ≤ m.factorization 2 := by exact_mod_cast hlo_2
        have hlp_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 3 = 4 by decide, show lpVal 3 = 48 by decide]
        have hlp := log_prime_gt_3; have hcm : (4 : ℝ) ≤ m.factorization 3 := by exact_mod_cast hlo_3
        have hlp_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 5 = 2 by decide, show lpVal 5 = 70 by decide]
        have hlp := log_prime_gt_5; have hcm : (2 : ℝ) ≤ m.factorization 5 := by exact_mod_cast hlo_5
        have hlp_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 7 = 2 by decide, show lpVal 7 = 85 by decide]
        have hlp := log_prime_gt_7; have hcm : (2 : ℝ) ≤ m.factorization 7 := by exact_mod_cast hlo_7
        have hlp_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 11 = 1 by decide, show lpVal 11 = 105 by decide]
        have hlp := log_prime_gt_11; have hcm : (1 : ℝ) ≤ m.factorization 11 := by exact_mod_cast hlo_11
        have hlp_pos : (0 : ℝ) < Real.log 11 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 13 = 1 by decide, show lpVal 13 = 112 by decide]
        have hlp := log_prime_gt_13; have hcm : (1 : ℝ) ≤ m.factorization 13 := by exact_mod_cast hlo_13
        have hlp_pos : (0 : ℝ) < Real.log 13 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 17 = 1 by decide, show lpVal 17 = 124 by decide]
        have hlp := log_prime_gt_17; have hcm : (1 : ℝ) ≤ m.factorization 17 := by exact_mod_cast hlo_17
        have hlp_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 19 = 1 by decide, show lpVal 19 = 129 by decide]
        have hlp := log_prime_gt_19; have hcm : (1 : ℝ) ≤ m.factorization 19 := by exact_mod_cast hlo_19
        have hlp_pos : (0 : ℝ) < Real.log 19 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 23 = 1 by decide, show lpVal 23 = 137 by decide]
        have hlp := log_prime_gt_23; have hcm : (1 : ℝ) ≤ m.factorization 23 := by exact_mod_cast hlo_23
        have hlp_pos : (0 : ℝ) < Real.log 23 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 29 = 1 by decide, show lpVal 29 = 148 by decide]
        have hlp := log_prime_gt_29; have hcm : (1 : ℝ) ≤ m.factorization 29 := by exact_mod_cast hlo_29
        have hlp_pos : (0 : ℝ) < Real.log 29 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 31 = 1 by decide, show lpVal 31 = 151 by decide]
        have hlp := log_prime_gt_31; have hcm : (1 : ℝ) ≤ m.factorization 31 := by exact_mod_cast hlo_31
        have hlp_pos : (0 : ℝ) < Real.log 31 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 37 = 1 by decide, show lpVal 37 = 158 by decide]
        have hlp := log_prime_gt_37; have hcm : (1 : ℝ) ≤ m.factorization 37 := by exact_mod_cast hlo_37
        have hlp_pos : (0 : ℝ) < Real.log 37 := Real.log_pos (by norm_num); nlinarith
      · rw [show cMin 41 = 1 by decide, show lpVal 41 = 163 by decide]
        have hlp := log_prime_gt_41; have hcm : (1 : ℝ) ≤ m.factorization 41 := by exact_mod_cast hlo_41
        have hlp_pos : (0 : ℝ) < Real.log 41 := Real.log_pos (by norm_num); nlinarith
    have h2 :
        (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), (m.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_min fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have hq_sum :
        ((1909 : ℚ) / 44) ≤ ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44) := by decide +kernel
    have hr_sum' : (((1909 : ℚ) / 44 : ℚ) : ℝ) ≤
        (((∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), (cMin p : ℚ) * ((lpVal p : ℚ) / 44)) : ℚ) : ℝ) := Rat.cast_mono hq_sum
    push_cast at hr_sum'
    linarith
  have he_ll : exp ((15 : ℝ) / 4) < (1909 : ℝ) / 44 := by
    have hd := exp_rat_lt_div (a := 15) (b := 4) (p := 1909) (q := 44)
      (by decide) (by decide) (by norm_num)
    simpa using hd
  have hll_gt : (15 : ℝ) / 4 < Real.log (Real.log (m : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith [exp_pos ((15 : ℝ) / 4)])).mpr (he_ll.trans_le hlog_m_gt)
  have hprod : (1777 / 1000 : ℝ) * ((15 : ℝ) / 4) <
      exp eulerMascheroniConstant * Real.log (Real.log (m : ℝ)) :=
    mul_lt_mul'' exp_gamma_gt hll_gt (by norm_num) (by norm_num)
  have hgap : (656358 : ℝ) / 100000 ≤ (1777 / 1000 : ℝ) * ((15 : ℝ) / 4) := by norm_num
  have hmul_lt := (div_lt_iff₀ hmR_pos).mp (lt_of_le_of_lt hab_le (lt_of_le_of_lt hgap hprod))
  linarith

set_option maxHeartbeats 800000 in
lemma cert_block_13 {m : ℕ} {e : ℝ} (hm : 5040 < m)
    (hconsec : ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors)
    (he_lo : (1 : ℝ) / 156 ≤ e) (he_hi : e ≤ (1 : ℝ) / 138)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m) := by
  have hm0 : 0 < m := by omega
  have hp_out : 43 ∉ m.primeFactors :=
    not_mem_primeFactors_of_exp_ge hm0 (by norm_num : Nat.Prime 43)
      (a := 1) (b := 156) (by decide) (by simpa using he_lo) (by simp only [Nat.reduceAdd]; norm_num) hmax
  have hprimes_lt : ∀ q < 43, q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ) := by decide
  have hsub_max : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ) := by
    intro q hq; have hqp := Nat.prime_of_mem_primeFactors hq
    refine hprimes_lt q (by by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt; exact hp_out hq; exact hp_out (hconsec 43 q (by norm_num) hq hgt)) hqp
  have hhi_2 : m.factorization 2 ≤ 6 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (2 ^ 6) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (2 ^ (6 + 1)) = 255 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_3 : m.factorization 3 ≤ 4 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (3 ^ 4) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (3 ^ (4 + 1)) = 364 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_5 : m.factorization 5 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (5 ^ 2) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (5 ^ (2 + 1)) = 156 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_7 : m.factorization 7 ≤ 2 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (7 ^ 2) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (7 ^ (2 + 1)) = 400 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_11 : m.factorization 11 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (11 ^ 1) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (11 ^ (1 + 1)) = 133 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_13 : m.factorization 13 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (13 ^ 1) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (13 ^ (1 + 1)) = 183 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_17 : m.factorization 17 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (17 ^ 1) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (17 ^ (1 + 1)) = 307 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_19 : m.factorization 19 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (19 ^ 1) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (19 ^ (1 + 1)) = 381 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_23 : m.factorization 23 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (23 ^ 1) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (23 ^ (1 + 1)) = 553 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_29 : m.factorization 29 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (29 ^ 1) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (29 ^ (1 + 1)) = 871 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_31 : m.factorization 31 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 31) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (31 ^ 1) = 32 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (31 ^ (1 + 1)) = 993 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_37 : m.factorization 37 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 37) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (37 ^ 1) = 38 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (37 ^ (1 + 1)) = 1407 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hhi_41 : m.factorization 41 ≤ 1 := by
    refine val_le_of_exp_ge hm0 (by norm_num : Nat.Prime 41) (a := 1) (b := 156) (by decide) (by simpa using he_lo) ?_ hmax
    rw [show σ 1 (41 ^ 1) = 42 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
        show σ 1 (41 ^ (1 + 1)) = 1723 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_2 : 6 ≤ m.factorization 2 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 2) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (2 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (0 + 1)) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 1) = 3 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (1 + 1)) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 2) = 7 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (2 + 1)) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 3) = 15 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (3 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 4) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (4 + 1)) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (2 ^ 5) = 63 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (2 ^ (5 + 1)) = 127 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_3 : 4 ≤ m.factorization 3 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 3) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (3 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (0 + 1)) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 1) = 4 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (1 + 1)) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 2) = 13 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (2 + 1)) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (3 ^ 3) = 40 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (3 ^ (3 + 1)) = 121 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_5 : 2 ≤ m.factorization 5 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 5) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (5 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (0 + 1)) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (5 ^ 1) = 6 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (5 ^ (1 + 1)) = 31 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_7 : 2 ≤ m.factorization 7 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 7) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (7 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (0 + 1)) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
    · rw [show σ 1 (7 ^ 1) = 8 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (7 ^ (1 + 1)) = 57 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_11 : 1 ≤ m.factorization 11 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 11) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (11 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (11 ^ (0 + 1)) = 12 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_13 : 1 ≤ m.factorization 13 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 13) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (13 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (13 ^ (0 + 1)) = 14 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_17 : 1 ≤ m.factorization 17 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 17) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (17 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (17 ^ (0 + 1)) = 18 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_19 : 1 ≤ m.factorization 19 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 19) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (19 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (19 ^ (0 + 1)) = 20 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_23 : 1 ≤ m.factorization 23 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 23) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (23 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (23 ^ (0 + 1)) = 24 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_29 : 1 ≤ m.factorization 29 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 29) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (29 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (29 ^ (0 + 1)) = 30 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_31 : 1 ≤ m.factorization 31 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 31) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (31 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (31 ^ (0 + 1)) = 32 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  have hlo_37 : 1 ≤ m.factorization 37 := by
    refine val_ge_of_exp_le hm0 (by norm_num : Nat.Prime 37) (a := 1) (b := 138) (by decide) (by simpa using he_hi) ?_ hmax
    intro c hc; interval_cases c
    · rw [show σ 1 (37 ^ 0) = 1 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ],
          show σ 1 (37 ^ (0 + 1)) = 38 by rw [sig1_pp (by norm_num)]; norm_num [Finset.sum_range_succ]]; simp only [Nat.reduceAdd]; norm_num
  by_cases hcj : 1 ≤ m.factorization 41
  · exact cert_box_13_post hm0 hsub_max hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hhi_31 hhi_37 hhi_41 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hlo_29 hlo_31 hlo_37 hcj
  · have hval0 : m.factorization 41 = 0 := by omega
    have hnot_jp : 41 ∉ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; intro hne; exact hne hval0
    have hsub_pre : m.primeFactors ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) := by
      intro q hq; have h_er : q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ).erase 41 :=
        Finset.mem_erase.mpr ⟨fun heq => hnot_jp (heq ▸ hq), hsub_max hq⟩
      rwa [show ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ).erase 41 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) by decide] at h_er
    exact cert_box_13_pre hm0 hsub_pre hhi_2 hhi_3 hhi_5 hhi_7 hhi_11 hhi_13 hhi_17 hhi_19 hhi_23 hhi_29 hhi_31 hhi_37 hlo_2 hlo_3 hlo_5 hlo_7 hlo_11 hlo_13 hlo_17 hlo_19 hlo_23 hlo_29 hlo_31 hlo_37


end AuxVecBox_R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H3_R1

open Real Finset AuxVecBox_R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H3_R1 in
open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H3_R1.H1 := by
  intro m hm hconsec ⟨e, he_lo, he_hi, hmax⟩
  by_cases hmid_0 : (1 : ℝ) / 36 ≤ e
  · exact cert_block_0 hm hconsec hmid_0 he_hi hmax
  · have he_hi : e ≤ (1 : ℝ) / 36 := le_of_not_ge hmid_0
    by_cases hmid_1 : (3 : ℝ) / 130 ≤ e
    · exact cert_block_1 hm hconsec hmid_1 he_hi hmax
    · have he_hi : e ≤ (3 : ℝ) / 130 := le_of_not_ge hmid_1
      by_cases hmid_2 : (1 : ℝ) / 45 ≤ e
      · exact cert_block_2 hm hconsec hmid_2 he_hi hmax
      · have he_hi : e ≤ (1 : ℝ) / 45 := le_of_not_ge hmid_2
        by_cases hmid_3 : (3 : ℝ) / 148 ≤ e
        · exact cert_block_3 hm hconsec hmid_3 he_hi hmax
        · have he_hi : e ≤ (3 : ℝ) / 148 := le_of_not_ge hmid_3
          by_cases hmid_4 : (1 : ℝ) / 51 ≤ e
          · exact cert_block_4 hm hconsec hmid_4 he_hi hmax
          · have he_hi : e ≤ (1 : ℝ) / 51 := le_of_not_ge hmid_4
            by_cases hmid_5 : (1 : ℝ) / 60 ≤ e
            · exact cert_block_5 hm hconsec hmid_5 he_hi hmax
            · have he_hi : e ≤ (1 : ℝ) / 60 := le_of_not_ge hmid_5
              by_cases hmid_6 : (1 : ℝ) / 76 ≤ e
              · exact cert_block_6 hm hconsec hmid_6 he_hi hmax
              · have he_hi : e ≤ (1 : ℝ) / 76 := le_of_not_ge hmid_6
                by_cases hmid_7 : (1 : ℝ) / 90 ≤ e
                · exact cert_block_7 hm hconsec hmid_7 he_hi hmax
                · have he_hi : e ≤ (1 : ℝ) / 90 := le_of_not_ge hmid_7
                  by_cases hmid_8 : (1 : ℝ) / 101 ≤ e
                  · exact cert_block_8 hm hconsec hmid_8 he_hi hmax
                  · have he_hi : e ≤ (1 : ℝ) / 101 := le_of_not_ge hmid_8
                    by_cases hmid_9 : (1 : ℝ) / 109 ≤ e
                    · exact cert_block_9 hm hconsec hmid_9 he_hi hmax
                    · have he_hi : e ≤ (1 : ℝ) / 109 := le_of_not_ge hmid_9
                      by_cases hmid_10 : (1 : ℝ) / 113 ≤ e
                      · exact cert_block_10 hm hconsec hmid_10 he_hi hmax
                      · have he_hi : e ≤ (1 : ℝ) / 113 := le_of_not_ge hmid_10
                        by_cases hmid_11 : (1 : ℝ) / 133 ≤ e
                        · exact cert_block_11 hm hconsec hmid_11 he_hi hmax
                        · have he_hi : e ≤ (1 : ℝ) / 133 := le_of_not_ge hmid_11
                          by_cases hmid_12 : (1 : ℝ) / 138 ≤ e
                          · exact cert_block_12 hm hconsec hmid_12 he_hi hmax
                          · have he_hi : e ≤ (1 : ℝ) / 138 := le_of_not_ge hmid_12
                            exact cert_block_13 hm hconsec (le_of_lt he_lo) he_hi hmax
