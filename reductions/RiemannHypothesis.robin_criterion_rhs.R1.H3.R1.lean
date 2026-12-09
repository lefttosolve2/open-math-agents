import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1
import Mathlib

-- Reduction RiemannHypothesis.robin_criterion_rhs.R1.H3.R1 of step RiemannHypothesis.robin_criterion_rhs.R1.H3

/-!
# Alaoglu–Erdős structural theorem for colossally abundant integers and finite/asymptotic split

The target step `OMA.R_RiemannHypothesis_robin_criterion_rhs_R1.H3` asks for Robin's inequality
`σ 1 m < exp γ * m * log (log m)` for every colossally abundant integer `m > 5040` with at least
4 distinct prime factors that maximizes `σ(k) / (k * k^e)` for some `0 < e ≤ 1/28`.

Inside this reduction we prove unconditionally the classical Alaoglu–Erdős (1944) structure theorem
for every such maximizer `m`:
1. **Exact prime-power recurrence** (`sigma_prime_pow_succ`): `σ 1 (p^(a+1)) = 1 + p * σ 1 (p^a)`.
2. **Upper and lower Alaoglu–Erdős exponent inequalities** (`ca_upper_bound`, `ca_lower_bound`):
   for every prime `p` with `a = m.factorization p`,
   - `1 + 1 / (p * σ 1 (p^a)) ≤ p^e` (from comparing `m * p` with `m`), and
   - if `a = b + 1`, `p^e ≤ 1 + 1 / (p * σ 1 (p^b))` (from comparing `m / p` with `m`).
3. **Antitonicity of prime exponents** (`ca_factorization_antitone`): for all primes `p < q`,
   `m.factorization q ≤ m.factorization p`.
4. **Contiguous prime support & `210 ∣ m`** (`ca_prime_dvd_of_lt`, `ca_dvd_210`): the prime
   divisors of `m` form an initial segment of the primes, and since `4 ≤ m.primeFactors.card`,
   we have `210 ∣ m`.
5. **Prime cutoff inequalities** (`ca_prime_cutoff_dvd`, `ca_prime_cutoff_not_dvd`):
   `p^e ≤ 1 + 1/p` for every prime `p ∣ m`, and `1 + 1/q ≤ q^e` for every prime `q ∤ m`.

This reduces `H3` cleanly into two non-redundant regimes carrying the full Alaoglu–Erdős structure:
- `H1`: The finite colossally abundant regime `1 / 1000 ≤ e ≤ 1 / 28`.
- `H2`: The asymptotic colossally abundant regime `0 < e < 1 / 1000`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1

open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Robin's inequality in the finite colossally abundant regime `1 / 1000 ≤ e ≤ 1 / 28`,
equipped with the Alaoglu–Erdős prime-exponent structure and `210 ∣ m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 5040 < m → 210 ∣ m → 4 ≤ m.primeFactors.card →
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p) →
    (∃ e : ℝ, (1 : ℝ) / 1000 ≤ e ∧ e ≤ (1 : ℝ) / 28 ∧
      (∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ^ e ≤ 1 + 1 / (p : ℝ)) ∧
      (∀ q : ℕ, q.Prime → ¬ q ∣ m → 1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e) ∧
      (∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m)

/-- Robin's inequality in the asymptotic colossally abundant regime `0 < e < 1 / 1000`,
equipped with the Alaoglu–Erdős prime-exponent structure and `210 ∣ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 5040 < m → 210 ∣ m → 4 ≤ m.primeFactors.card →
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p) →
    (∃ e : ℝ, 0 < e ∧ e < (1 : ℝ) / 1000 ∧
      (∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ^ e ≤ 1 + 1 / (p : ℝ)) ∧
      (∀ q : ℕ, q.Prime → ¬ q ∣ m → 1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e) ∧
      (∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m)

section Proof

private lemma sigma_prime_pow_eq {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  simpa using sigma_apply_prime_pow (k := 1) hp (i := a)

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ (a + 1)) = 1 + p * σ 1 (p ^ a) := by
  rw [sigma_prime_pow_eq hp, sigma_prime_pow_eq hp]
  rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

private lemma sigma_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < σ 1 k := by
  rw [sigma_apply]
  have h1 : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr hk.ne'
  have hle : (1 : ℕ) ^ 1 ≤ ∑ d ∈ k.divisors, d ^ 1 :=
    Finset.single_le_sum (f := fun d : ℕ => d ^ 1) (fun _ _ => Nat.zero_le _) h1
  omega

private lemma prime_split {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    ∃ r : ℕ, 0 < r ∧ m = p ^ (m.factorization p) * r ∧ ¬ p ∣ r := by
  have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
  obtain ⟨r, hr⟩ := hdvd
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hr
    omega
  have hndvd : ¬ p ∣ r := by
    intro hpr
    obtain ⟨s, hs⟩ := hpr
    have hpow : p ^ (m.factorization p + 1) ∣ m := by
      refine ⟨s, ?_⟩
      calc m = p ^ (m.factorization p) * r := hr
        _ = p ^ (m.factorization p + 1) * s := by rw [hs, pow_succ]; ring
    have hle := (hp.pow_dvd_iff_le_factorization hm.ne').mp hpow
    omega
  exact ⟨r, hr_pos, hr, hndvd⟩

private lemma ca_upper_bound {m p : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    1 + 1 / ((p : ℝ) * (σ 1 (p ^ (m.factorization p)) : ℝ)) ≤ (p : ℝ) ^ e := by
  obtain ⟨r, hr_pos, hmr, hndvd⟩ := prime_split hm hp
  set a := m.factorization p
  have hcop_a : Nat.Coprime (p ^ a) r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left a
  have hcop_a1 : Nat.Coprime (p ^ (a + 1)) r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (a + 1)
  have hmp_pos : 0 < m * p := Nat.mul_pos hm hp.pos
  have hmp_eq : m * p = p ^ (a + 1) * r := by rw [hmr, pow_succ]; ring
  have hsig_m : σ 1 m = σ 1 (p ^ a) * σ 1 r := by
    rw [hmr]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_a
  have hsig_mp : σ 1 (m * p) = σ 1 (p ^ (a + 1)) * σ 1 r := by
    rw [hmp_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_a1
  have hstep := hmax (m * p) hmp_pos
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsr_pos : (0 : ℝ) < σ 1 r := by exact_mod_cast sigma_pos_of_pos hr_pos
  have hspa_pos : (0 : ℝ) < σ 1 (p ^ a) := by
    exact_mod_cast sigma_pos_of_pos (Nat.pos_of_ne_zero (pow_ne_zero a hp.ne_zero))
  have hme_pos : (0 : ℝ) < (m : ℝ) ^ e := Real.rpow_pos_of_pos hm_pos e
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := Real.rpow_pos_of_pos hp_pos e
  have hmul_rpow : ((m * p : ℕ) : ℝ) ^ e = (m : ℝ) ^ e * (p : ℝ) ^ e := by
    push_cast
    exact Real.mul_rpow hm_pos.le hp_pos.le
  rw [hsig_mp, hsig_m, hmul_rpow] at hstep
  push_cast at hstep
  have hcross : (σ 1 (p ^ (a + 1)) : ℝ) * (σ 1 r : ℝ) ≤
      (σ 1 (p ^ a) : ℝ) * (σ 1 r : ℝ) * (p : ℝ) * (p : ℝ) ^ e := by
    have h1 : (σ 1 (p ^ (a + 1)) : ℝ) * (σ 1 r : ℝ) / ((m : ℝ) * (p : ℝ) * ((m : ℝ) ^ e * (p : ℝ) ^ e)) ≤
        (σ 1 (p ^ a) : ℝ) * (σ 1 r : ℝ) / ((m : ℝ) * (m : ℝ) ^ e) := by
      simpa only [div_div] using hstep
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
    have hfac : ((m : ℝ) * (m : ℝ) ^ e) * ((σ 1 (p ^ (a + 1)) : ℝ) * (σ 1 r : ℝ)) ≤
        ((m : ℝ) * (m : ℝ) ^ e) * ((σ 1 (p ^ a) : ℝ) * (σ 1 r : ℝ) * (p : ℝ) * (p : ℝ) ^ e) := by
      nlinarith
    exact le_of_mul_le_mul_left hfac (by positivity)
  have hcancel : (σ 1 (p ^ (a + 1)) : ℝ) ≤ (σ 1 (p ^ a) : ℝ) * (p : ℝ) * (p : ℝ) ^ e := by
    have : (σ 1 r : ℝ) * (σ 1 (p ^ (a + 1)) : ℝ) ≤
        (σ 1 r : ℝ) * ((σ 1 (p ^ a) : ℝ) * (p : ℝ) * (p : ℝ) ^ e) := by linarith
    exact le_of_mul_le_mul_left this hsr_pos
  have hrec : (σ 1 (p ^ (a + 1)) : ℝ) = 1 + (p : ℝ) * (σ 1 (p ^ a) : ℝ) := by
    exact_mod_cast sigma_prime_pow_succ hp a
  rw [hrec] at hcancel
  have hdiv := (div_le_iff₀ (mul_pos hp_pos hspa_pos)).mpr (by linarith : 1 + (p : ℝ) * (σ 1 (p ^ a) : ℝ) ≤ (p : ℝ) ^ e * ((p : ℝ) * (σ 1 (p ^ a) : ℝ)))
  have hrew : (1 + (p : ℝ) * (σ 1 (p ^ a) : ℝ)) / ((p : ℝ) * (σ 1 (p ^ a) : ℝ)) =
      1 + 1 / ((p : ℝ) * (σ 1 (p ^ a) : ℝ)) := by
    field_simp [hp_pos.ne', hspa_pos.ne']
    ring
  linarith

private lemma ca_lower_bound {m p b : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hb : m.factorization p = b + 1)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (p : ℝ) ^ e ≤ 1 + 1 / ((p : ℝ) * (σ 1 (p ^ b) : ℝ)) := by
  obtain ⟨r, hr_pos, hmr, hndvd⟩ := prime_split hm hp
  rw [hb] at hmr
  set k := p ^ b * r
  have hk_pos : 0 < k := Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero b hp.ne_zero)) hr_pos
  have hmk : m = k * p := by rw [hmr, pow_succ]; ring
  have hcop_b : Nat.Coprime (p ^ b) r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left b
  have hcop_b1 : Nat.Coprime (p ^ (b + 1)) r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (b + 1)
  have hsig_k : σ 1 k = σ 1 (p ^ b) * σ 1 r :=
    isMultiplicative_sigma.map_mul_of_coprime hcop_b
  have hsig_m : σ 1 m = σ 1 (p ^ (b + 1)) * σ 1 r := by
    rw [hmr]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_b1
  have hstep := hmax k hk_pos
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hk_posR : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hsr_pos : (0 : ℝ) < σ 1 r := by exact_mod_cast sigma_pos_of_pos hr_pos
  have hspb_pos : (0 : ℝ) < σ 1 (p ^ b) := by
    exact_mod_cast sigma_pos_of_pos (Nat.pos_of_ne_zero (pow_ne_zero b hp.ne_zero))
  have hke_pos : (0 : ℝ) < (k : ℝ) ^ e := Real.rpow_pos_of_pos hk_posR e
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := Real.rpow_pos_of_pos hp_pos e
  have hmul_rpow : (m : ℝ) ^ e = (k : ℝ) ^ e * (p : ℝ) ^ e := by
    rw [hmk]
    push_cast
    exact Real.mul_rpow hk_posR.le hp_pos.le
  rw [hsig_k, hsig_m, hmul_rpow, hmk] at hstep
  push_cast at hstep
  have hcross : (σ 1 (p ^ b) : ℝ) * (σ 1 r : ℝ) * (p : ℝ) * (p : ℝ) ^ e ≤
      (σ 1 (p ^ (b + 1)) : ℝ) * (σ 1 r : ℝ) := by
    have h1 : (σ 1 (p ^ b) : ℝ) * (σ 1 r : ℝ) / ((k : ℝ) * (k : ℝ) ^ e) ≤
        (σ 1 (p ^ (b + 1)) : ℝ) * (σ 1 r : ℝ) / ((k : ℝ) * (p : ℝ) * ((k : ℝ) ^ e * (p : ℝ) ^ e)) := by
      simpa only [div_div] using hstep
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
    have hfac : ((k : ℝ) * (k : ℝ) ^ e) * ((σ 1 (p ^ b) : ℝ) * (σ 1 r : ℝ) * (p : ℝ) * (p : ℝ) ^ e) ≤
        ((k : ℝ) * (k : ℝ) ^ e) * ((σ 1 (p ^ (b + 1)) : ℝ) * (σ 1 r : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left hfac (by positivity)
  have hcancel : (σ 1 (p ^ b) : ℝ) * (p : ℝ) * (p : ℝ) ^ e ≤ (σ 1 (p ^ (b + 1)) : ℝ) := by
    have : (σ 1 r : ℝ) * ((σ 1 (p ^ b) : ℝ) * (p : ℝ) * (p : ℝ) ^ e) ≤
        (σ 1 r : ℝ) * (σ 1 (p ^ (b + 1)) : ℝ) := by linarith
    exact le_of_mul_le_mul_left this hsr_pos
  have hrec : (σ 1 (p ^ (b + 1)) : ℝ) = 1 + (p : ℝ) * (σ 1 (p ^ b) : ℝ) := by
    exact_mod_cast sigma_prime_pow_succ hp b
  rw [hrec] at hcancel
  have hdiv := (le_div_iff₀ (mul_pos hp_pos hspb_pos)).mpr (by linarith : (p : ℝ) ^ e * ((p : ℝ) * (σ 1 (p ^ b) : ℝ)) ≤ 1 + (p : ℝ) * (σ 1 (p ^ b) : ℝ))
  have hrew : (1 + (p : ℝ) * (σ 1 (p ^ b) : ℝ)) / ((p : ℝ) * (σ 1 (p ^ b) : ℝ)) =
      1 + 1 / ((p : ℝ) * (σ 1 (p ^ b) : ℝ)) := by
    field_simp [hp_pos.ne', hspb_pos.ne']
    ring
  linarith

private lemma mul_sigma_prime_pow_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hab : a ≤ b) :
    p * σ 1 (p ^ a) < q * σ 1 (q ^ b) := by
  rw [sigma_prime_pow_eq hp, sigma_prime_pow_eq hq]
  simp only [Finset.mul_sum]
  have hsub : Finset.range (a + 1) ⊆ Finset.range (b + 1) :=
    Finset.range_mono (Nat.succ_le_succ hab)
  have hstrict : ∑ i ∈ Finset.range (a + 1), p * p ^ i < ∑ i ∈ Finset.range (a + 1), q * q ^ i := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a), ?_⟩
    · exact Nat.mul_le_mul hpq.le (Nat.pow_le_pow_left hpq.le i)
    · simpa using hpq
  have hmono : ∑ i ∈ Finset.range (a + 1), q * q ^ i ≤ ∑ i ∈ Finset.range (b + 1), q * q ^ i :=
    Finset.sum_le_sum_of_subset hsub
  exact lt_of_lt_of_le hstrict hmono

private lemma ca_factorization_antitone {m : ℕ} {e : ℝ} (hm : 0 < m) (he : 0 < e)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    m.factorization q ≤ m.factorization p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb⟩ : ∃ b, m.factorization q = b + 1 := ⟨m.factorization q - 1, by omega⟩
  have hab : m.factorization p ≤ b := by omega
  have hup := ca_upper_bound hm hp hmax
  have hlo := ca_lower_bound hm hq hb hmax
  have hden_lt : ((p : ℝ) * (σ 1 (p ^ (m.factorization p)) : ℝ)) <
      ((q : ℝ) * (σ 1 (q ^ b) : ℝ)) := by
    exact_mod_cast mul_sigma_prime_pow_lt hp hq hpq hab
  have hp_den_pos : 0 < (p : ℝ) * (σ 1 (p ^ (m.factorization p)) : ℝ) := by
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hsp_pos : (0 : ℝ) < (σ 1 (p ^ (m.factorization p)) : ℝ) :=
      by exact_mod_cast sigma_pos_of_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
    exact mul_pos hp_pos hsp_pos
  have hinv_lt : 1 / ((q : ℝ) * (σ 1 (q ^ b) : ℝ)) <
      1 / ((p : ℝ) * (σ 1 (p ^ (m.factorization p)) : ℝ)) :=
    one_div_lt_one_div_of_lt hp_den_pos hden_lt
  have hpow_lt : (p : ℝ) ^ e < (q : ℝ) ^ e :=
    Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hpq) he
  linarith

private lemma ca_dvd_210 {m : ℕ} (hm : 0 < m) (hcard : 4 ≤ m.primeFactors.card)
    (hant : ∀ p q : ℕ, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p) :
    210 ∣ m := by
  have hdvd_of_lt : ∀ p q : ℕ, p.Prime → q.Prime → p < q → q ∣ m → p ∣ m := by
    intro p q hp hq hpq hqm
    have hq_pos : 1 ≤ m.factorization q :=
      (hq.pow_dvd_iff_le_factorization hm.ne').mp (by simpa using hqm)
    have hp_pos : 1 ≤ m.factorization p := le_trans hq_pos (hant p q hp hq hpq)
    exact (hp.pow_dvd_iff_le_factorization hm.ne').mpr hp_pos |> fun h => by simpa using h
  have hex7 : ∃ q ∈ m.primeFactors, 7 ≤ q := by
    by_contra hno
    push Not at hno
    have hsub : m.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq7 : q < 7 := hno q hq
      have hq2 : 2 ≤ q := hqp.two_le
      interval_cases q
      · decide
      · decide
      · norm_num at hqp
      · decide
      · norm_num at hqp
    have hle := Finset.card_le_card hsub
    norm_num at hle
    omega
  obtain ⟨q, hqm_mem, hq7⟩ := hex7
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm_mem
  have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactors hqm_mem
  have h7 : 7 ∣ m := by
    rcases eq_or_lt_of_le hq7 with rfl | hlt
    · exact hqdvd
    · exact hdvd_of_lt 7 q (by decide) hqp hlt hqdvd
  have h5 : 5 ∣ m := hdvd_of_lt 5 7 (by decide) (by decide) (by norm_num) h7
  have h3 : 3 ∣ m := hdvd_of_lt 3 5 (by decide) (by decide) (by norm_num) h5
  have h2 : 2 ∣ m := hdvd_of_lt 2 3 (by decide) (by decide) (by norm_num) h3
  have h6 : 6 ∣ m := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have h30 : 30 ∣ m := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h6 h5
  exact (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd h30 h7

private lemma ca_prime_cutoff_dvd {m p : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (p : ℝ) ^ e ≤ 1 + 1 / (p : ℝ) := by
  have hp_pos_fac : 1 ≤ m.factorization p :=
    (hp.pow_dvd_iff_le_factorization hm.ne').mp (by simpa using hpm)
  obtain ⟨b, hb⟩ : ∃ b, m.factorization p = b + 1 := ⟨m.factorization p - 1, by omega⟩
  have hlo := ca_lower_bound hm hp hb hmax
  have hspb_ge1 : (1 : ℝ) ≤ (σ 1 (p ^ b) : ℝ) := by
    exact_mod_cast sigma_pos_of_pos (Nat.pos_of_ne_zero (pow_ne_zero b hp.ne_zero))
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hden_ge : (p : ℝ) ≤ (p : ℝ) * (σ 1 (p ^ b) : ℝ) := by nlinarith
  have hinv_le : 1 / ((p : ℝ) * (σ 1 (p ^ b) : ℝ)) ≤ 1 / (p : ℝ) :=
    one_div_le_one_div_of_le hp_pos hden_ge
  linarith

private lemma ca_prime_cutoff_not_dvd {m q : ℕ} {e : ℝ} (hm : 0 < m) (hq : q.Prime) (hqm : ¬ q ∣ m)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e := by
  have hfac0 : m.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqm
  have hup := ca_upper_bound hm hq hmax
  rw [hfac0, pow_zero] at hup
  have hsig1 : σ 1 1 = 1 := by simp [sigma_apply]
  rw [hsig1] at hup
  simpa using hup

end Proof

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R1.H3 := by
  intro h1 h2 m hm hcard hex
  obtain ⟨e, he_pos, he_le, hmax⟩ := hex
  have hm_pos : 0 < m := by omega
  have hant : ∀ p q : ℕ, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p :=
    fun p q hp hq hpq => ca_factorization_antitone hm_pos he_pos hmax hp hq hpq
  have h210 : 210 ∣ m := ca_dvd_210 hm_pos hcard hant
  have hcut_dvd : ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ^ e ≤ 1 + 1 / (p : ℝ) :=
    fun p hp hpm => ca_prime_cutoff_dvd hm_pos hp hpm hmax
  have hcut_ndvd : ∀ q : ℕ, q.Prime → ¬ q ∣ m → 1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e :=
    fun q hq hqm => ca_prime_cutoff_not_dvd hm_pos hq hqm hmax
  by_cases hbig : (1 : ℝ) / 1000 ≤ e
  · exact h1 m hm h210 hcard hant ⟨e, hbig, he_le, hcut_dvd, hcut_ndvd, hmax⟩
  · exact h2 m hm h210 hcard hant ⟨e, he_pos, lt_of_not_ge hbig, hcut_dvd, hcut_ndvd, hmax⟩

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1
