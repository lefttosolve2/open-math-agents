import OMAStatements.S_oeis_a182938
import Mathlib

/-!
# Asymptotics of partial sums of OEIS A182938

We prove `OMA.S_oeis_a182938.main`: there exists `c : ℝ` with `|c - 0.33754| < 1e-5` such that
`(∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) / N ^ 2 → c` as `N → ∞`.

1. Write `fa = fg * hid` in `ArithmeticFunction ℤ` where `fg = fa * hmuId` and
   `hmuId n = n * μ n`. Then `fg` is multiplicative, `fg p = 0` on primes, and
   `fg (p ^ (e + 2)) = C(p, e + 2) - p * C(p, e + 1)`.
2. Prove `Summable (fun d : ℕ => ‖(fg d : ℝ) / d ^ 2‖)` via `Nat.smoothNumbers` and
   the prime-power Euler bound `1 + 2 / p ^ 2 ≤ exp (2 / p ^ 2)`.
3. Deduce `(∑ k ∈ Icc 1 N, (a k : ℝ)) / N ^ 2 → c := (1 / 2) * ∑' d, (fg d : ℝ) / d ^ 2`
   by Tannery's dominated convergence theorem (`tendsto_tsum_of_dominated_convergence`).
4. Express `∑' d, (fg d : ℝ) / d ^ 2` as an Euler product `∏_{p < n} E p` and compare
   `(E p) ^ 2 / (1 - p⁻¹ ^ 2) = (p - 1) / (p + 1) * S p ^ 2` against `ζ(2)⁻¹ = 6 / π ^ 2`.
5. Combine uniform prime tail bounds `1 - 2 / p ^ 3 ≤ R p ≤ 1` with exact integer-checked
   rational bounds over primes `< 150` and `Real.pi_gt_d6` / `Real.pi_lt_d6` to place
   `c ∈ (0.33753, 0.33755)`.
-/

namespace OeisA182938Proof

open OMA.S_oeis_a182938
open ArithmeticFunction Finset Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private def fa : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (a n : ℤ), rfl⟩

private def hid : ArithmeticFunction ℤ :=
  ⟨fun n => (n : ℤ), rfl⟩

private def hmuId : ArithmeticFunction ℤ :=
  ⟨fun n => (n : ℤ) * μ n, by simp⟩

private def fg : ArithmeticFunction ℤ := fa * hmuId

private lemma a_one : a 1 = 1 := by simp [a]

private lemma a_prime_pow {p e : ℕ} (hp : p.Prime) : a (p ^ e) = Nat.choose p e := by
  cases e with
  | zero => simp [a_one]
  | succ e =>
    unfold a
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp, Finset.prod_singleton,
      Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

private lemma fa_isMultiplicative : fa.IsMultiplicative := by
  refine ⟨by simp [fa, a_one], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [fa]
  by_cases hn : n = 0
  · subst hn; simp [fa]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [fa, coe_mk, hm, hn, hmn0, ↓reduceIte]
  norm_cast
  unfold a
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union hmn.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_n : p ∉ n.primeFactors := Finset.disjoint_left.mp hmn.disjoint_primeFactors hp
    have hfn : n.factorization p = 0 := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp_n
      exact hp_n
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, hfn, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_m : p ∉ m.primeFactors := Finset.disjoint_right.mp hmn.disjoint_primeFactors hp
    have hfm : m.factorization p = 0 := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp_m
      exact hp_m
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, hfm, zero_add]

private lemma hid_isMultiplicative : hid.IsMultiplicative := by
  refine ⟨by simp [hid], fun {m n} _ => ?_⟩
  simp [hid]

private lemma hmuId_isMultiplicative : hmuId.IsMultiplicative := by
  refine ⟨by simp [hmuId], fun {m n} hmn => ?_⟩
  simp only [hmuId, coe_mk, isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.cast_mul]
  ring

private lemma fg_isMultiplicative : fg.IsMultiplicative :=
  fa_isMultiplicative.mul hmuId_isMultiplicative

private lemma hid_mul_hmuId : hid * hmuId = 1 := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.mul_apply]
    have hcongr : (∑ x ∈ n.divisorsAntidiagonal, hid x.1 * hmuId x.2) =
        (n : ℤ) * ∑ x ∈ n.divisorsAntidiagonal, (ζ : ArithmeticFunction ℤ) x.1 * μ x.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hmx := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : x.1 ≠ 0 := fun h0 => hmx.2 (by rw [← hmx.1, h0, zero_mul])
      have hzeta : (ζ : ArithmeticFunction ℤ) x.1 = 1 := by
        simp [ArithmeticFunction.zeta_apply, hx1]
      simp only [hid, hmuId, coe_mk, hzeta, one_mul]
      have hmul_z : (x.1 : ℤ) * (x.2 : ℤ) = (n : ℤ) := by exact_mod_cast hmx.1
      calc (x.1 : ℤ) * ((x.2 : ℤ) * μ x.2)
          = ((x.1 : ℤ) * (x.2 : ℤ)) * μ x.2 := by ring
        _ = (n : ℤ) * μ x.2 := by rw [hmul_z]
    rw [hcongr, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_zeta_mul_moebius]
    by_cases hn1 : n = 1 <;> simp [hn1]

private lemma fg_mul_hid : fg * hid = fa := by
  rw [fg, mul_assoc, mul_comm hmuId hid, hid_mul_hmuId, mul_one]

private lemma a_eq_sum_fg {k : ℕ} (hk : 1 ≤ k) :
    (a k : ℤ) = ∑ d ∈ k.divisors, fg d * ((k / d : ℕ) : ℤ) := by
  have h1 : (fg * hid) k = (a k : ℤ) := by
    rw [fg_mul_hid, fa]
    simp [Nat.ne_of_gt hk]
  rw [← h1, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun d q => fg d * hid q)]
  rfl

private lemma fg_prime_pow {p : ℕ} (hp : p.Prime) :
    fg 1 = 1 ∧ fg p = 0 ∧
      ∀ e : ℕ, fg (p ^ (e + 2)) =
        (Nat.choose p (e + 2) : ℤ) - (p : ℤ) * Nat.choose p (e + 1) := by
  have hformula (e : ℕ) :
      fg (p ^ e) = ∑ j ∈ Finset.range (e + 1), fa (p ^ j) * hmuId (p ^ (e - j)) := by
    rw [fg, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y => fa x * hmuId y),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Function.Embedding.coeFn_mk]
    rw [Nat.pow_div hje hp.pos]
  refine ⟨fg_isMultiplicative.map_one, ?_, ?_⟩
  · have h1 := hformula 1
    have hap1 : a p = p := by simpa using a_prime_pow hp (e := 1)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, fa, coe_mk,
      Nat.one_ne_zero, hp.ne_zero, ↓reduceIte, a_one, hap1, hmuId,
      moebius_apply_prime hp, moebius_apply_one] at h1
    omega
  · intro e
    have h2 := hformula (e + 2)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h2
    have htail : ∑ j ∈ Finset.range (e + 1), fa (p ^ j) * hmuId (p ^ (e + 2 - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hge2 : 2 ≤ e + 2 - j := by omega
      have hmu0 : μ (p ^ (e + 2 - j)) = 0 := by
        rw [moebius_apply_prime_pow hp (by omega)]
        simp [show e + 2 - j ≠ 1 by omega]
      simp [hmuId, hmu0]
    rw [htail, zero_add, Nat.sub_self, show e + 2 - (e + 1) = 1 by omega, pow_zero, pow_one] at h2
    have hpow20 : p ^ (e + 2) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hpow10 : p ^ (e + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    simp only [fa, coe_mk, hpow20, hpow10, ↓reduceIte, a_prime_pow hp, hmuId,
      moebius_apply_one, moebius_apply_prime hp] at h2
    rw [h2]
    push_cast
    ring

private lemma fg_prime_pow_eq_zero {p e : ℕ} (hp : p.Prime) (he : p + 2 ≤ e) :
    fg (p ^ e) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  rw [(fg_prime_pow hp).2.2 k, Nat.choose_eq_zero_of_lt (by omega),
    Nat.choose_eq_zero_of_lt (by omega)]
  simp

private noncomputable def gTerm (d : ℕ) : ℝ := (fg d : ℝ) / (d : ℝ) ^ 2

private lemma gTerm_zero : gTerm 0 = 0 := by simp [gTerm]

private lemma gTerm_one : gTerm 1 = 1 := by simp [gTerm, fg_isMultiplicative.map_one]

private lemma gTerm_mul_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    gTerm (m * n) = gTerm m * gTerm n := by
  simp only [gTerm, fg_isMultiplicative.map_mul_of_coprime hmn, Int.cast_mul, Nat.cast_mul]
  ring

private lemma choose_mul_factorial_le_pow (p e : ℕ) :
    (Nat.choose p e : ℝ) * (e.factorial : ℝ) ≤ (p : ℝ) ^ e := by
  have h1 : e.factorial * Nat.choose p e ≤ p ^ e := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow p e
  exact_mod_cast (by simpa [mul_comm] using h1 : Nat.choose p e * e.factorial ≤ p ^ e)

private lemma factorial_ge_six {e : ℕ} (he : 3 ≤ e) : (6 : ℝ) ≤ (e.factorial : ℝ) := by
  have h0 : 6 ≤ Nat.factorial 3 := by decide
  exact_mod_cast h0.trans (Nat.factorial_le he)

private lemma factorial_ge_120 {e : ℕ} (he : 5 ≤ e) : (120 : ℝ) ≤ (e.factorial : ℝ) := by
  have h0 : 120 ≤ Nat.factorial 5 := by decide
  exact_mod_cast h0.trans (Nat.factorial_le he)

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, (f i - f (i + 1)) = f m - f n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; simp
  | succ n ih =>
    by_cases hm : m ≤ n
    · rw [Finset.sum_Ico_succ_top hm, ih hm]
      ring
    · have heq : m = n + 1 := by omega
      subst heq; simp

private lemma sum_Ico_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m n : ℕ) :
    ∑ e ∈ Finset.Ico m n, r ^ e ≤ r ^ m / (1 - r) := by
  by_cases hmn : m ≤ n
  · have hpos : 0 < 1 - r := sub_pos.mpr hr1
    rw [le_div_iff₀ hpos, Finset.sum_mul]
    have htele : ∑ e ∈ Finset.Ico m n, r ^ e * (1 - r) =
        ∑ e ∈ Finset.Ico m n, (r ^ e - r ^ (e + 1)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [pow_succ]; ring
    rw [htele, sum_Ico_sub_succ (fun e => r ^ e) hmn]
    have hpow : 0 ≤ r ^ n := pow_nonneg hr0 n
    linarith
  · have hmt : Finset.Ico m n = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hmt, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 m) (sub_nonneg.mpr hr1.le)

private lemma choose_two_cast {p : ℕ} (hp : 1 ≤ p) :
    (Nat.choose p 2 : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
  have hnat : Nat.choose p 2 * 2 = p * (p - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel]
    exact (Nat.even_mul_pred_self p).two_dvd
  have hcast : ((Nat.choose p 2 * 2 : ℕ) : ℝ) = ((p * (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp] at hcast
  push_cast at hcast
  linarith

private lemma norm_gTerm_prime_pow_tsum_le {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, ‖gTerm (p ^ e)‖) ≤ 1 + 2 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsupp : ∀ e ∉ Finset.range (p + 2), ‖gTerm (p ^ e)‖ = 0 := by
    intro e he
    have he' : p + 2 ≤ e := by simpa [Finset.mem_range] using he
    simp [gTerm, fg_prime_pow_eq_zero hp he']
  rw [tsum_eq_sum hsupp]
  have hsplit : Finset.range (p + 2) = {0, 1, 2} ∪ Finset.Ico 3 (p + 2) := by
    ext e
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico]
    have hp_ge2 := hp.two_le
    omega
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Ico 3 (p + 2)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_Ico] at he'
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h012 : ∑ e ∈ ({0, 1, 2} : Finset ℕ), ‖gTerm (p ^ e)‖ ≤ 1 + 1 / (p : ℝ) ^ 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have ht0 : ‖gTerm (p ^ 0)‖ = 1 := by simp [gTerm_one]
    have ht1 : ‖gTerm (p ^ 1)‖ = 0 := by simp [gTerm, (fg_prime_pow hp).2.1]
    have ht2 : ‖gTerm (p ^ 2)‖ ≤ 1 / (p : ℝ) ^ 2 := by
      have hfg2 : fg (p ^ 2) = (Nat.choose p 2 : ℤ) - (p : ℤ) * p := by
        simpa using (fg_prime_pow hp).2.2 0
      have hch2 := choose_two_cast hp.one_le
      have hval : gTerm (p ^ 2) = -((p : ℝ) * ((p : ℝ) + 1) / 2) / (p : ℝ) ^ 4 := by
        simp only [gTerm, hfg2, Int.cast_sub, Int.cast_natCast, Int.cast_mul, hch2, Nat.cast_pow]
        ring
      rw [hval, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have htail : ∑ e ∈ Finset.Ico 3 (p + 2), ‖gTerm (p ^ e)‖ ≤ 1 / (p : ℝ) ^ 2 := by
    have hle : ∀ e ∈ Finset.Ico 3 (p + 2), ‖gTerm (p ^ e)‖ ≤ (1 / (p : ℝ)) ^ e := by
      intro e he
      have he3 : 3 ≤ e := (Finset.mem_Ico.mp he).1
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
      have hfgk : (fg (p ^ (k + 2)) : ℝ) =
          (Nat.choose p (k + 2) : ℝ) - (p : ℝ) * (Nat.choose p (k + 1) : ℝ) := by
        exact_mod_cast (fg_prime_pow hp).2.2 k
      have hb1 : (Nat.choose p (k + 2) : ℝ) ≤ (p : ℝ) ^ (k + 2) := by
        exact_mod_cast Nat.choose_le_pow p (k + 2)
      have hb2 : (p : ℝ) * (Nat.choose p (k + 1) : ℝ) ≤ (p : ℝ) ^ (k + 2) := by
        have hch : (Nat.choose p (k + 1) : ℝ) ≤ (p : ℝ) ^ (k + 1) := by
          exact_mod_cast Nat.choose_le_pow p (k + 1)
        calc (p : ℝ) * (Nat.choose p (k + 1) : ℝ)
            ≤ (p : ℝ) * (p : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left hch hp_pos.le
          _ = (p : ℝ) ^ (k + 2) := by ring
      have habs : |(fg (p ^ (k + 2)) : ℝ)| ≤ (p : ℝ) ^ (k + 2) := by
        rw [hfgk, abs_le]
        have hc1 : (0 : ℝ) ≤ Nat.choose p (k + 2) := Nat.cast_nonneg _
        have hc2 : (0 : ℝ) ≤ (p : ℝ) * Nat.choose p (k + 1) := by positivity
        constructor <;> linarith
      simp only [gTerm, Real.norm_eq_abs, abs_div, Nat.cast_pow,
        abs_of_nonneg (pow_nonneg (pow_nonneg hp_pos.le _) _)]
      rw [show ((p : ℝ) ^ (k + 2)) ^ 2 = (p : ℝ) ^ (k + 2) * (p : ℝ) ^ (k + 2) by ring,
        div_le_iff₀ (by positivity), one_div, inv_pow]
      calc |(fg (p ^ (k + 2)) : ℝ)|
          ≤ (p : ℝ) ^ (k + 2) := habs
        _ = ((p : ℝ) ^ (k + 2))⁻¹ * ((p : ℝ) ^ (k + 2) * (p : ℝ) ^ (k + 2)) := by
            field_simp [hp_pos.ne']
    have hr0 : 0 ≤ (1 / (p : ℝ)) := by positivity
    have hr1 : (1 / (p : ℝ)) < 1 := by rw [div_lt_one hp_pos]; linarith
    have hsum_le := (Finset.sum_le_sum hle).trans (sum_Ico_pow_le hr0 hr1 3 (p + 2))
    refine hsum_le.trans ?_
    rw [div_le_div_iff₀ (sub_pos.mpr hr1) (by positivity)]
    have h1 : (1 / (p : ℝ)) ^ 3 * (p : ℝ) ^ 2 = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
    have h3 : 1 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      linarith
    have h2 : (1 : ℝ) / 2 ≤ 1 - 1 / (p : ℝ) := by linarith
    nlinarith
  exact (add_le_add h012 htail).trans_eq (by ring)

private lemma summable_norm_gTerm : Summable (fun d : ℕ => ‖gTerm d‖) := by
  let f : ℕ → ℝ := fun d => ‖gTerm d‖
  have hf0 : f 0 = 0 := by simp [f, gTerm_zero]
  have hf1 : f 1 = 1 := by simp [f, gTerm_one]
  have hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    simp [f, gTerm_mul_coprime hmn]
  have hfp : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖f (p ^ e)‖) := by
    intro p hp
    refine summable_of_ne_finset_zero (s := Finset.range (p + 2)) fun e he => ?_
    have he' : p + 2 ≤ e := by simpa [Finset.mem_range] using he
    simp [f, gTerm, fg_prime_pow_eq_zero hp he']
  have hzeta : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  refine summable_of_sum_range_le (fun _ => norm_nonneg _)
    (c := Real.exp (2 * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2)) fun N => ?_
  have hsm := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf1 hfmul hfp N
  have hrange_le : ∑ d ∈ Finset.range N, f d ≤ ∑' m : N.smoothNumbers, f m := by
    let emb : {d // d ∈ Finset.Ico 1 N} ↪ N.smoothNumbers :=
      ⟨fun d => ⟨d.1, Nat.mem_smoothNumbers_of_lt
        (Finset.mem_Ico.mp d.2).1 (Finset.mem_Ico.mp d.2).2⟩,
       fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) ∨ N = 0 := by
      by_cases hN : N = 0
      · exact Or.inr hN
      · left
        ext d
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
    rcases hsplit with hsp | rfl
    · rw [hsp, Finset.sum_insert (by simp), hf0, zero_add]
      have hs_eq : ∑ d ∈ Finset.Ico 1 N, f d =
          ∑ m ∈ (Finset.Ico 1 N).attach.map emb, f m.1 := by
        rw [Finset.sum_map]
        exact (Finset.sum_attach (Finset.Ico 1 N) f).symm
      rw [hs_eq]
      exact hsm.2.summable.sum_le_tsum _ fun _ _ => norm_nonneg _
    · simp only [Finset.range_zero, Finset.sum_empty]
      exact tsum_nonneg fun _ => norm_nonneg _
  have hprod_le : ∏ p ∈ N.primesBelow, ∑' e : ℕ, f (p ^ e) ≤
      Real.exp (2 * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2) := by
    calc ∏ p ∈ N.primesBelow, ∑' e : ℕ, f (p ^ e)
        ≤ ∏ p ∈ N.primesBelow, Real.exp (2 / (p : ℝ) ^ 2) := by
          refine Finset.prod_le_prod (fun _ _ => tsum_nonneg fun _ => norm_nonneg _)
            fun p hp => ?_
          have hpp := Nat.prime_of_mem_primesBelow hp
          have hb1 : ∑' e : ℕ, f (p ^ e) ≤ 1 + 2 / (p : ℝ) ^ 2 := by
            simpa [f] using norm_gTerm_prime_pow_tsum_le hpp
          exact hb1.trans (by linarith [Real.add_one_le_exp (2 / (p : ℝ) ^ 2)])
      _ = Real.exp (∑ p ∈ N.primesBelow, 2 / (p : ℝ) ^ 2) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp (2 * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2) := by
          rw [Real.exp_le_exp]
          have hsum_eq : ∑ p ∈ N.primesBelow, 2 / (p : ℝ) ^ 2 =
              2 * ∑ p ∈ N.primesBelow, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
          rw [hsum_eq]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact hzeta.sum_le_tsum N.primesBelow fun _ _ => by positivity
  exact hrange_le.trans (hsm.2.tsum_eq.symm ▸ hprod_le)

private lemma sum_Icc_one_cast (M : ℕ) :
    (∑ q ∈ Finset.Icc 1 M, (q : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
    push_cast
    ring

private lemma sum_a_Icc (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, (fg d : ℝ) * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
  have hZ : (∑ k ∈ Finset.Icc 1 N, (a k : ℤ)) =
      ∑ d ∈ Finset.Icc 1 N, fg d * ∑ q ∈ Finset.Icc 1 (N / d), (q : ℤ) := by
    have h1 : ∑ k ∈ Finset.Icc 1 N, (a k : ℤ) =
        ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          if d ∣ k then fg d * ((k / d : ℕ) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      rw [a_eq_sum_fg hk1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun d _ => rfl
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨hd, hk0⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hk1
        have hdN : d ≤ N := (Nat.le_of_dvd hk1 hd).trans hkN
        exact ⟨⟨hd1, hdN⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun k hk => k / d) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hk1 : 1 ≤ k := hk.1.1
      have hkN : k ≤ N := hk.1.2
      have hdiv_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk1 hk.2) hd1
      exact ⟨hdiv_pos, Nat.div_le_div_right hkN⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter] at hk₁ hk₂
      rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, heq]
    · intro q hq
      simp only [Finset.mem_Icc] at hq
      refine ⟨d * q, ?_, Nat.mul_div_right q hd1⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, dvd_mul_right, and_true]
      refine ⟨Nat.mul_pos hd1 hq.1, ?_⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd1).mp hq.2
    · intro k hk
      rfl
  have hR : (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, (fg d : ℝ) * ∑ q ∈ Finset.Icc 1 (N / d), (q : ℝ) := by
    have hc := congrArg (Int.cast : ℤ → ℝ) hZ
    push_cast at hc
    exact hc
  rw [hR]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sum_Icc_one_cast]

private noncomputable def contrib (N d : ℕ) : ℝ :=
  if d ∈ Finset.Icc 1 N then
    gTerm d * ((d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) ^ 2))
  else 0

private lemma contrib_tsum {N : ℕ} (hN : 1 ≤ N) :
    ∑' d : ℕ, contrib N d = (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) / (N : ℝ) ^ 2 := by
  have hsupp : ∀ d ∉ Finset.Icc 1 N, contrib N d = 0 := fun d hd => by simp [contrib, hd]
  rw [tsum_eq_sum hsupp, sum_a_Icc, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [contrib, hd, ↓reduceIte, gTerm]
  field_simp [hd_pos.ne', hN_pos.ne']

private lemma contrib_bound (N d : ℕ) : ‖contrib N d‖ ≤ ‖gTerm d‖ := by
  by_cases hd : d ∈ Finset.Icc 1 N
  · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hd1.trans hdN
    have hq_ge1 : (1 : ℝ) ≤ (N / d : ℕ) := by exact_mod_cast Nat.div_pos hdN hd1
    have hq_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self N d
    have hq1_le : ((N / d : ℕ) : ℝ) + 1 ≤ 2 * ((N : ℝ) / d) := by linarith
    have hfac_nonneg : 0 ≤ (d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) *
        (((N / d : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) ^ 2) := by positivity
    have hfac_le : (d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) *
        (((N / d : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc (d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1))
          ≤ (d : ℝ) ^ 2 * (((N : ℝ) / d) * (2 * ((N : ℝ) / d))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul hq_le hq1_le (by positivity) (by positivity)) (by positivity)
        _ = 2 * (N : ℝ) ^ 2 := by field_simp [hd_pos.ne']
    rw [contrib, if_pos hd, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hfac_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) hfac_le
  · simp [contrib, hd]

private lemma tendsto_contrib (d : ℕ) :
    Tendsto (fun N => contrib N d) atTop (𝓝 ((1 / 2 : ℝ) * gTerm d)) := by
  by_cases hd : d = 0
  · subst hd
    simp [contrib, gTerm_zero]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hd_div_N : Tendsto (fun N : ℕ => (d : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdq : Tendsto (fun N : ℕ => (d : ℝ) * ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hd_div_N)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
        have hlt : (N : ℝ) < (d : ℝ) * ((N / d : ℕ) : ℝ) + d := by
          have hnat : N < d * (N / d) + d := by
            have hdm := Nat.div_add_mod N d
            have hml := Nat.mod_lt N hd1
            omega
          exact_mod_cast hnat
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos, one_mul]
        linarith
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
        rw [div_le_one hN_pos]
        have hle : d * (N / d) ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self N d
        exact_mod_cast hle
    have hdq1 : Tendsto (fun N : ℕ => (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) / (N : ℝ)) atTop (𝓝 1) := by
      have hsum : Tendsto (fun N : ℕ => (d : ℝ) * ((N / d : ℕ) : ℝ) / (N : ℝ) + (d : ℝ) / (N : ℝ))
          atTop (𝓝 (1 + 0)) := hdq.add hd_div_N
      rw [add_zero] at hsum
      refine hsum.congr' (Eventually.of_forall fun N => ?_)
      ring
    have hfac : Tendsto (fun N : ℕ => ((d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) *
        (((N / d : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) ^ 2))) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hprod := (hdq.mul hdq1).div_const (2 : ℝ)
      simp only [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      field_simp [hN_pos.ne']
    have hgoal := hfac.const_mul (gTerm d)
    rw [mul_comm (gTerm d) (1 / 2 : ℝ)] at hgoal
    refine hgoal.congr' ?_
    filter_upwards [eventually_ge_atTop d] with N hN
    have hmem : d ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hd1, hN⟩
    simp [contrib, hmem]

private lemma tendsto_a_sum_div_sq :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) / (N : ℝ) ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑' d : ℕ, gTerm d)) := by
  have ht := tendsto_tsum_of_dominated_convergence summable_norm_gTerm tendsto_contrib
    (Eventually.of_forall contrib_bound)
  rw [← tsum_mul_left]
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact contrib_tsum hN

private noncomputable def S (p : ℕ) : ℝ :=
  ∑ e ∈ Finset.range (p + 1), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e)

private noncomputable def E (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹) * S p

private noncomputable def R (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) + 1) * (S p) ^ 2

private lemma tsum_gTerm_prime_pow {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, gTerm (p ^ e) = E p := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsupp : ∀ e ∉ Finset.range (p + 2), gTerm (p ^ e) = 0 := fun e he => by
    have he' : p + 2 ≤ e := by simpa [Finset.mem_range] using he
    simp [gTerm, fg_prime_pow_eq_zero hp he']
  rw [tsum_eq_sum hsupp, Finset.sum_range_succ']
  have h0 : gTerm (p ^ 0) = (Nat.choose p 0 : ℝ) / (p : ℝ) ^ (2 * 0) := by
    simp [gTerm_one]
  have hstep (j : ℕ) : gTerm (p ^ (j + 1)) =
      (Nat.choose p (j + 1) : ℝ) / (p : ℝ) ^ (2 * (j + 1)) -
        (p : ℝ)⁻¹ * ((Nat.choose p j : ℝ) / (p : ℝ) ^ (2 * j)) := by
    cases j with
    | zero =>
      have hf1 : fg p = 0 := (fg_prime_pow hp).2.1
      simp only [Nat.zero_add, pow_one, gTerm, hf1, Int.cast_zero, zero_div,
        Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, mul_zero, pow_zero, div_one]
      field_simp [hp_pos.ne']
      ring
    | succ k =>
      have hfg := (fg_prime_pow hp).2.2 k
      simp only [gTerm, hfg, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Nat.cast_pow]
      rw [show (p : ℝ) ^ (2 * (k + 1 + 1)) = ((p : ℝ) ^ (k + 1 + 1)) ^ 2 by rw [mul_comm 2, pow_mul],
        show (p : ℝ) ^ (2 * (k + 1)) = ((p : ℝ) ^ (k + 1)) ^ 2 by rw [mul_comm 2, pow_mul],
        show (p : ℝ) ^ (k + 1 + 1) = (p : ℝ) ^ (k + 1) * p by rw [pow_succ]]
      field_simp [hp_pos.ne']
  have hsum_j : ∑ j ∈ Finset.range (p + 1), gTerm (p ^ (j + 1)) =
      (∑ j ∈ Finset.range (p + 1), (Nat.choose p (j + 1) : ℝ) / (p : ℝ) ^ (2 * (j + 1))) -
        (p : ℝ)⁻¹ * S p := by
    simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, S]
  have hS_shift : (∑ j ∈ Finset.range (p + 1),
      (Nat.choose p (j + 1) : ℝ) / (p : ℝ) ^ (2 * (j + 1))) +
      (Nat.choose p 0 : ℝ) / (p : ℝ) ^ (2 * 0) = S p := by
    have h1 := Finset.sum_range_succ' (fun e => (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e)) (p + 1)
    have h2 := Finset.sum_range_succ (fun e => (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e)) (p + 1)
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self p), Nat.cast_zero, zero_div, add_zero] at h2
    rw [h1] at h2
    exact h2
  rw [h0, hsum_j]
  linarith [show E p = S p - (p : ℝ)⁻¹ * S p by unfold E; ring]

private lemma tendsto_E_prod :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, E p) atTop (𝓝 (∑' d : ℕ, gTerm d)) := by
  have he := EulerProduct.eulerProduct gTerm_one (fun {m n} hmn => gTerm_mul_coprime hmn)
    summable_norm_gTerm gTerm_zero
  refine he.congr' (Eventually.of_forall fun n => ?_)
  refine Finset.prod_congr rfl fun p hp => ?_
  exact tsum_gTerm_prime_pow (Nat.prime_of_mem_primesBelow hp)

private lemma tendsto_zeta_two_inv :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, (1 - ((p : ℝ) ^ 2)⁻¹))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hz := riemannZeta_eulerProduct (s := (2 : ℂ)) (by norm_num)
  have hc : Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - ((p : ℂ) ^ 2)⁻¹))
      atTop (𝓝 (((Real.pi : ℂ) ^ 2 / 6)⁻¹)) := by
    rw [riemannZeta_two] at hz
    have hne : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
    have hi := hz.inv₀ hne
    convert hi using 1
    funext n
    simp [Complex.cpow_neg, Complex.cpow_ofNat, Finset.prod_inv_distrib]
  have hr : Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - ((p : ℝ) ^ 2)⁻¹))
      atTop (𝓝 ((Real.pi ^ 2 / 6)⁻¹)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hc
    convert h using 1
    · funext n
      have he : ((∏ p ∈ Nat.primesBelow n, (1 - ((p : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) =
          ∏ p ∈ Nat.primesBelow n, (1 - ((p : ℂ) ^ 2)⁻¹) := by simp
      rw [Function.comp_apply, ← he, Complex.ofReal_re]
    · congr 1
      have he : ((((Real.pi ^ 2 / 6)⁻¹ : ℝ)) : ℂ) = ((Real.pi : ℂ) ^ 2 / 6)⁻¹ := by simp
      rw [← he, Complex.ofReal_re]
  convert hr using 2
  field_simp

private lemma E_sq_div_eq_R {p : ℕ} (hp : p.Prime) :
    (E p) ^ 2 / (1 - ((p : ℝ) ^ 2)⁻¹) = R p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold E R
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) + 1 ≠ 0 by linarith,
    show (p : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]
  ring

private lemma tendsto_R_prod :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, R p)
      atTop (𝓝 ((∑' d : ℕ, gTerm d) ^ 2 / (6 / Real.pi ^ 2))) := by
  have hpi_pos : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
  have hdiv := (tendsto_E_prod.pow 2).div tendsto_zeta_two_inv hpi_pos.ne'
  refine hdiv.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply]
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact E_sq_div_eq_R (Nat.prime_of_mem_primesBelow hp)

private lemma S_ge_three_terms {p : ℕ} (hp : p.Prime) :
    (2 * (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + (p : ℝ) - 1) / (2 * (p : ℝ) ^ 3) ≤ S p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (p + 1) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_range]
    omega
  have hle : ∑ e ∈ ({0, 1, 2} : Finset ℕ), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) ≤ S p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
      div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  have hch2 := choose_two_cast hp.one_le
  have h012 : (Nat.choose p 0 : ℝ) / (p : ℝ) ^ (2 * 0) +
      ((Nat.choose p 1 : ℝ) / (p : ℝ) ^ (2 * 1) +
        (Nat.choose p 2 : ℝ) / (p : ℝ) ^ (2 * 2)) =
      (2 * (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + (p : ℝ) - 1) / (2 * (p : ℝ) ^ 3) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, pow_zero, div_one,
      Nat.choose_one_right, mul_one, hch2]
    field_simp [hp_pos.ne']
    ring
  exact h012 ▸ hle

private lemma S_le_upper_poly {p : ℕ} (hp : p.Prime) :
    S p ≤ (4 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - 1) / (4 * (p : ℝ) ^ 3) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_r2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hsplit : Finset.range (p + 1) = {0, 1, 2} ∪ Finset.Ico 3 (p + 1) := by
    ext e
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico]
    omega
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Ico 3 (p + 1)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_Ico] at he'
    omega
  unfold S
  rw [hsplit, Finset.sum_union hdisj]
  have h012 : ∑ e ∈ ({0, 1, 2} : Finset ℕ), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) =
      (2 * (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + (p : ℝ) - 1) / (2 * (p : ℝ) ^ 3) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hch2 := choose_two_cast hp.one_le
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, pow_zero, div_one,
      Nat.choose_one_right, mul_one, hch2]
    field_simp [hp_pos.ne']
    ring
  have htail : ∑ e ∈ Finset.Ico 3 (p + 1), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) ≤
      1 / (4 * (p : ℝ) ^ 3) := by
    by_cases hp3 : p = 2
    · subst hp3; norm_num
    · have hp_ge3 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
      have hterm : ∀ e ∈ Finset.Ico 3 (p + 1),
          (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) ≤ (1 / 6 : ℝ) * (1 / (p : ℝ)) ^ e := by
        intro e he
        have he3 : 3 ≤ e := (Finset.mem_Ico.mp he).1
        have hf6 := factorial_ge_six he3
        have hcf := choose_mul_factorial_le_pow p e
        have hch : (Nat.choose p e : ℝ) ≤ (p : ℝ) ^ e / 6 := by
          calc (Nat.choose p e : ℝ)
              ≤ (p : ℝ) ^ e / (e.factorial : ℝ) := by
                rw [le_div_iff₀ (by positivity)]; exact hcf
            _ ≤ (p : ℝ) ^ e / 6 := by
                exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hf6
        rw [show (p : ℝ) ^ (2 * e) = (p : ℝ) ^ e * (p : ℝ) ^ e by ring,
          show (1 / (p : ℝ)) ^ e = ((p : ℝ) ^ e)⁻¹ by rw [one_div, inv_pow],
          show (1 / 6 : ℝ) * ((p : ℝ) ^ e)⁻¹ = ((p : ℝ) ^ e / 6) / ((p : ℝ) ^ e * (p : ℝ) ^ e) by
            field_simp [hp_pos.ne']]
        exact div_le_div_of_nonneg_right hch (by positivity)
      have hr0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
      have hsum_le : ∑ e ∈ Finset.Ico 3 (p + 1), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) ≤
          (1 / 6 : ℝ) * ((1 / (p : ℝ)) ^ 3 / (1 - 1 / (p : ℝ))) := by
        calc ∑ e ∈ Finset.Ico 3 (p + 1), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e)
            ≤ ∑ e ∈ Finset.Ico 3 (p + 1), (1 / 6 : ℝ) * (1 / (p : ℝ)) ^ e :=
              Finset.sum_le_sum hterm
          _ = (1 / 6 : ℝ) * ∑ e ∈ Finset.Ico 3 (p + 1), (1 / (p : ℝ)) ^ e := by
              rw [← Finset.mul_sum]
          _ ≤ (1 / 6 : ℝ) * ((1 / (p : ℝ)) ^ 3 / (1 - 1 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left (sum_Ico_pow_le hr0 hr1 3 (p + 1)) (by norm_num)
      refine hsum_le.trans ?_
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h1 : (1 / 6 : ℝ) * ((1 / (p : ℝ)) ^ 3 / (1 - 1 / (p : ℝ))) =
          1 / (6 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
        field_simp [hp_pos.ne', hp1_pos.ne']
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have hlin : 4 * (p : ℝ) ≤ 6 * ((p : ℝ) - 1) := by linarith
      have hmul : 4 * (p : ℝ) ^ 3 ≤ 6 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
        nlinarith [sq_nonneg (p : ℝ)]
      linarith
  rw [h012]
  have heq : (2 * (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + (p : ℝ) - 1) / (2 * (p : ℝ) ^ 3) +
      1 / (4 * (p : ℝ) ^ 3) =
      (4 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - 1) / (4 * (p : ℝ) ^ 3) := by
    field_simp [hp_pos.ne']
    ring
  linarith

private lemma R_bounds {p : ℕ} (hp : p.Prime) :
    1 - 2 / (p : ℝ) ^ 3 ≤ R p ∧ R p ≤ 1 := by
  have hp_r2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1_nonneg : 0 ≤ (p : ℝ) - 1 := by linarith
  set q : ℝ := (p : ℝ) - 2
  have hq : 0 ≤ q := sub_nonneg.mpr hp_r2
  have hpq : (p : ℝ) = q + 2 := by simp [q]
  have hS_lo := S_ge_three_terms hp
  have hS_hi := S_le_upper_poly hp
  have hS_lo_nonneg : 0 ≤ (2 * (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + (p : ℝ) - 1) / (2 * (p : ℝ) ^ 3) := by
    rw [div_nonneg_iff]; left; constructor <;> nlinarith
  have hS_nonneg : 0 ≤ S p := hS_lo_nonneg.trans hS_lo
  constructor
  · have hstep : ((p : ℝ) - 1) / ((p : ℝ) + 1) *
        ((2 * (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + (p : ℝ) - 1) / (2 * (p : ℝ) ^ 3)) ^ 2 ≤ R p := by
      unfold R
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ hS_lo_nonneg hS_lo 2
    refine le_trans ?_ hstep
    rw [show 1 - 2 / (p : ℝ) ^ 3 = ((p : ℝ) ^ 3 - 2) / (p : ℝ) ^ 3 by
      field_simp [hp_pos.ne']]
    rw [show ((p : ℝ) - 1) / ((p : ℝ) + 1) *
        ((2 * (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + (p : ℝ) - 1) / (2 * (p : ℝ) ^ 3)) ^ 2 =
        ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + (p : ℝ) - 1) ^ 2 /
          (4 * ((p : ℝ) + 1) * (p : ℝ) ^ 6) by rw [div_pow, div_mul_div_comm]; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 4 * ((p : ℝ) + 1) * (p : ℝ) ^ 6 * (((p : ℝ) ^ 3 - 2)) ≤
        ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + (p : ℝ) - 1) ^ 2 * (p : ℝ) ^ 3 := by
      have hid : ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + (p : ℝ) - 1) ^ 2 * (p : ℝ) ^ 3 -
          4 * ((p : ℝ) + 1) * (p : ℝ) ^ 6 * ((p : ℝ) ^ 3 - 2) =
          (p : ℝ) ^ 3 * (5 * q ^ 3 + 31 * q ^ 2 + 67 * q + 49) := by
        rw [hpq]; ring
      have hpos_rhs : 0 ≤ (p : ℝ) ^ 3 * (5 * q ^ 3 + 31 * q ^ 2 + 67 * q + 49) := by positivity
      linarith
    linarith [hpoly]
  · have hstep : R p ≤ ((p : ℝ) - 1) / ((p : ℝ) + 1) *
        ((4 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - 1) / (4 * (p : ℝ) ^ 3)) ^ 2 := by
      unfold R
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ hS_nonneg hS_hi 2
    refine le_trans hstep ?_
    rw [show ((p : ℝ) - 1) / ((p : ℝ) + 1) *
        ((4 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - 1) / (4 * (p : ℝ) ^ 3)) ^ 2 =
        ((p : ℝ) - 1) * (4 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - 1) ^ 2 /
          (16 * ((p : ℝ) + 1) * (p : ℝ) ^ 6) by rw [div_pow, div_mul_div_comm]; ring]
    rw [div_le_one (by positivity)]
    have hid : 16 * ((p : ℝ) + 1) * (p : ℝ) ^ 6 -
        ((p : ℝ) - 1) * (4 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - 1) ^ 2 =
        24 * q ^ 4 + 204 * q ^ 3 + 648 * q ^ 2 + 907 * q + 471 := by
      rw [hpq]; ring
    have hpos_rhs : 0 ≤ 24 * q ^ 4 + 204 * q ^ 3 + 648 * q ^ 2 + 907 * q + 471 := by positivity
    linarith

private lemma R_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ R p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1_nonneg : 0 ≤ (p : ℝ) - 1 := by linarith
  unfold R
  positivity

private lemma prod_ge_one_sub_sum {α : Type*} [DecidableEq α] (s : Finset α) (f a : α → ℝ)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hf1 : ∀ x ∈ s, f x ≤ 1)
    (ha0 : ∀ x ∈ s, 0 ≤ a x) (hfa : ∀ x ∈ s, 1 - a x ≤ f x) :
    1 - ∑ x ∈ s, a x ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx_mem : x ∈ insert x s := Finset.mem_insert_self x s
    have hfx0 := hf0 x hx_mem
    have hfx1 := hf1 x hx_mem
    have hax0 := ha0 x hx_mem
    have hfxa := hfa x hx_mem
    have hsum_a0 : 0 ≤ ∑ y ∈ s, a y :=
      Finset.sum_nonneg fun y hy => ha0 y (Finset.mem_insert_of_mem hy)
    have ih' := ih (fun y hy => hf0 y (Finset.mem_insert_of_mem hy))
      (fun y hy => hf1 y (Finset.mem_insert_of_mem hy))
      (fun y hy => ha0 y (Finset.mem_insert_of_mem hy))
      (fun y hy => hfa y (Finset.mem_insert_of_mem hy))
    have hprod0 : 0 ≤ ∏ y ∈ s, f y := Finset.prod_nonneg fun y hy => hf0 y (Finset.mem_insert_of_mem hy)
    by_cases hsum : 0 ≤ 1 - ∑ y ∈ s, a y
    · calc 1 - (a x + ∑ y ∈ s, a y)
          ≤ (1 - a x) * (1 - ∑ y ∈ s, a y) := by nlinarith
        _ ≤ f x * ∏ y ∈ s, f y := by
          by_cases hax1 : 0 ≤ 1 - a x
          · exact mul_le_mul hfxa ih' hsum hfx0
          · have hprod_le : (1 - a x) * (1 - ∑ y ∈ s, a y) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum
            exact hprod_le.trans (mul_nonneg hfx0 hprod0)
    · have hlt : 1 - (a x + ∑ y ∈ s, a y) ≤ 0 := by linarith
      exact hlt.trans (mul_nonneg hfx0 hprod0)

private lemma sum_primesBelow_filter_two_div_cube_le (n : ℕ) :
    ∑ p ∈ n.primesBelow.filter (150 ≤ ·), 2 / (p : ℝ) ^ 3 ≤ 1 / (149 : ℝ) ^ 2 := by
  by_cases hn : n ≤ 150
  · have hmt : n.primesBelow.filter (150 ≤ ·) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
      omega
    rw [hmt, Finset.sum_empty]
    positivity
  · have hsub : n.primesBelow.filter (150 ≤ ·) ⊆ Finset.Ico 150 n := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
      simp only [Finset.mem_Ico]
      exact ⟨hp.2, hp.1.1⟩
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
      div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg (Nat.cast_nonneg k) 3)
    have hle2 : ∑ k ∈ Finset.Ico 150 n, 2 / (k : ℝ) ^ 3 ≤
        ∑ k ∈ Finset.Ico 150 n, (1 / ((k : ℝ) - 1) ^ 2 - 1 / (k : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk150 : 150 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkr : (150 : ℝ) ≤ k := by exact_mod_cast hk150
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hden1 : (0 : ℝ) < ((k : ℝ) - 1) ^ 2 := sq_pos_of_pos hk1_pos
      have hden2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
      have hden3 : (0 : ℝ) < (k : ℝ) ^ 3 := pow_pos hk_pos 3
      rw [div_sub_div _ _ hden1.ne' hden2.ne', div_le_div_iff₀ hden3 (mul_pos hden1 hden2)]
      nlinarith
    have htele : ∑ k ∈ Finset.Ico 150 n, (1 / ((k : ℝ) - 1) ^ 2 - 1 / (k : ℝ) ^ 2) =
        1 / (149 : ℝ) ^ 2 - 1 / ((n : ℝ) - 1) ^ 2 := by
      have hsub_eq : ∑ k ∈ Finset.Ico 150 n, (1 / ((k : ℝ) - 1) ^ 2 - 1 / (k : ℝ) ^ 2) =
          ∑ k ∈ Finset.Ico 150 n, (1 / (((k : ℕ) : ℝ) - 1) ^ 2 - 1 / (((k + 1 : ℕ) : ℝ) - 1) ^ 2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring_nf
      rw [hsub_eq, sum_Ico_sub_succ (fun k : ℕ => 1 / ((k : ℝ) - 1) ^ 2) (by omega : 150 ≤ n)]
      norm_num
    have hpos_end : 0 ≤ 1 / ((n : ℝ) - 1) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
    linarith

private lemma tail_bounds_ratio :
    (1 - 1 / (149 : ℝ) ^ 2) * (∏ p ∈ Nat.primesBelow 150, R p) ≤
      (∑' d : ℕ, gTerm d) ^ 2 / (6 / Real.pi ^ 2) ∧
      (∑' d : ℕ, gTerm d) ^ 2 / (6 / Real.pi ^ 2) ≤ ∏ p ∈ Nat.primesBelow 150, R p := by
  have hlo : ∀ᶠ n : ℕ in atTop,
      (1 - 1 / (149 : ℝ) ^ 2) * (∏ p ∈ Nat.primesBelow 150, R p) ≤ ∏ p ∈ n.primesBelow, R p := by
    filter_upwards [eventually_ge_atTop 150] with n hn
    have hsub : Nat.primesBelow 150 = n.primesBelow.filter (fun p => ¬ 150 ≤ p) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesBelow]
      constructor
      · intro ⟨hp1, hp2⟩
        exact ⟨⟨hp1.trans_le hn, hp2⟩, by omega⟩
      · rintro ⟨⟨_, hp2⟩, hp3⟩
        exact ⟨by omega, hp2⟩
    have hsplit : ∏ p ∈ n.primesBelow, R p =
        (∏ p ∈ n.primesBelow.filter (150 ≤ ·), R p) * (∏ p ∈ Nat.primesBelow 150, R p) := by
      rw [hsub, Finset.prod_filter_mul_prod_filter_not]
    have htail_ge : 1 - 1 / (149 : ℝ) ^ 2 ≤ ∏ p ∈ n.primesBelow.filter (150 ≤ ·), R p := by
      have hprod := prod_ge_one_sub_sum (n.primesBelow.filter (150 ≤ ·)) R
        (fun p => 2 / (p : ℝ) ^ 3)
        (fun p hp => R_nonneg (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1))
        (fun p hp => (R_bounds (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)).2)
        (fun _ _ => by positivity)
        (fun p hp => (R_bounds (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)).1)
      linarith [sum_primesBelow_filter_two_div_cube_le n]
    have hhead_nonneg : 0 ≤ ∏ p ∈ Nat.primesBelow 150, R p :=
      Finset.prod_nonneg fun p hp => R_nonneg (Nat.prime_of_mem_primesBelow hp)
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right htail_ge hhead_nonneg
  have hhi : ∀ᶠ n : ℕ in atTop,
      ∏ p ∈ n.primesBelow, R p ≤ ∏ p ∈ Nat.primesBelow 150, R p := by
    filter_upwards [eventually_ge_atTop 150] with n hn
    have hsub : Nat.primesBelow 150 = n.primesBelow.filter (fun p => ¬ 150 ≤ p) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesBelow]
      constructor
      · intro ⟨hp1, hp2⟩
        exact ⟨⟨hp1.trans_le hn, hp2⟩, by omega⟩
      · rintro ⟨⟨_, hp2⟩, hp3⟩
        exact ⟨by omega, hp2⟩
    have hsplit : ∏ p ∈ n.primesBelow, R p =
        (∏ p ∈ n.primesBelow.filter (150 ≤ ·), R p) * (∏ p ∈ Nat.primesBelow 150, R p) := by
      rw [hsub, Finset.prod_filter_mul_prod_filter_not]
    have htail_le : ∏ p ∈ n.primesBelow.filter (150 ≤ ·), R p ≤ 1 :=
      Finset.prod_le_one
        (fun p hp => R_nonneg (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1))
        (fun p hp => (R_bounds (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)).2)
    have hhead_nonneg : 0 ≤ ∏ p ∈ Nat.primesBelow 150, R p :=
      Finset.prod_nonneg fun p hp => R_nonneg (Nat.prime_of_mem_primesBelow hp)
    rw [hsplit]
    exact mul_le_of_le_one_left hhead_nonneg htail_le
  exact ⟨ge_of_tendsto tendsto_R_prod hlo, le_of_tendsto tendsto_R_prod hhi⟩

private def sLoNum (p : ℕ) : ℕ :=
  if p = 2 then 2 ^ 8 + 2 * 2 ^ 6 + 2 ^ 4
  else if p = 3 then 3 ^ 8 + 3 * 3 ^ 6 + 3 * 3 ^ 4 + 3 ^ 2
  else p ^ 8 + p * p ^ 6 + (p * (p - 1) / 2) * p ^ 4 +
    (p * (p - 1) * (p - 2) / 6) * p ^ 2 + (p * (p - 1) * (p - 2) * (p - 3) / 24)

private def sLoDen (p : ℕ) : ℕ := p ^ 8

private def sHiNum (p : ℕ) : ℕ :=
  if p < 5 then sLoNum p else 120 * (p - 1) * sLoNum p + p ^ 4

private def sHiDen (p : ℕ) : ℕ :=
  if p < 5 then sLoDen p else 120 * (p - 1) * sLoDen p

private lemma sLo_eq_sum {p : ℕ} (hp : p.Prime) :
    (sLoNum p : ℝ) / (sLoDen p : ℝ) =
      ∑ e ∈ Finset.range (min (p + 1) 5), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases hp2 : p = 2
  · subst hp2
    rw [show min (2 + 1) 5 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [sLoNum, sLoDen]
  · by_cases hp3 : p = 3
    · subst hp3
      rw [show min (3 + 1) 5 = 4 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [sLoNum, sLoDen]
    · have hp2_ge := hp.two_le
      have hp5 : 5 ≤ p := by
        by_contra hlt
        have hp4 : p = 4 := by omega
        subst hp4
        exact absurd hp (by decide)
      have hmin : min (p + 1) 5 = 5 := by omega
      have hc2 : p * (p - 1) / 2 = Nat.choose p 2 := by rw [Nat.choose_two_right]
      have hc3 : p * (p - 1) * (p - 2) / 6 = Nat.choose p 3 := by
        have h := Nat.descFactorial_eq_factorial_mul_choose p 3
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
          Nat.descFactorial_zero, mul_one] at h
        have h6 : 6 * Nat.choose p 3 = p * (p - 1) * (p - 2) := by
          have hfact : Nat.factorial 3 = 6 := by decide
          rw [hfact] at h
          simp only [Nat.sub_zero] at h
          linarith [show (p - 2) * ((p - 1) * p) = p * (p - 1) * (p - 2) by ring]
        rw [← h6, Nat.mul_div_right _ (by decide)]
      have hc4 : p * (p - 1) * (p - 2) * (p - 3) / 24 = Nat.choose p 4 := by
        have h := Nat.descFactorial_eq_factorial_mul_choose p 4
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
          Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one] at h
        have h24 : 24 * Nat.choose p 4 = p * (p - 1) * (p - 2) * (p - 3) := by
          have hfact : Nat.factorial 4 = 24 := by decide
          rw [hfact] at h
          simp only [Nat.sub_zero] at h
          linarith [show (p - 3) * ((p - 2) * ((p - 1) * p)) =
            p * (p - 1) * (p - 2) * (p - 3) by ring]
        rw [← h24, Nat.mul_div_right _ (by decide)]
      have hsLo_nat : sLoNum p = Nat.choose p 0 * p ^ 8 + Nat.choose p 1 * p ^ 6 +
          Nat.choose p 2 * p ^ 4 + Nat.choose p 3 * p ^ 2 + Nat.choose p 4 := by
        simp only [sLoNum, hp2, hp3, ↓reduceIte, hc2, hc3, hc4, Nat.choose_zero_right,
          Nat.choose_one_right, one_mul]
      rw [hmin, hsLo_nat, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [sLoDen, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      field_simp [hp_pos.ne']
      ring

private lemma sLo_le_S {p : ℕ} (hp : p.Prime) :
    (sLoNum p : ℝ) / (sLoDen p : ℝ) ≤ S p := by
  rw [sLo_eq_sum hp]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
    (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
  simp only [Finset.mem_range] at he ⊢
  omega

private lemma S_le_sHi {p : ℕ} (hp : p.Prime) :
    S p ≤ (sHiNum p : ℝ) / (sHiDen p : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp_r2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hsLo := sLo_eq_sum hp
  by_cases hp5 : p < 5
  · have hmin : min (p + 1) 5 = p + 1 := by omega
    simp only [sHiNum, sHiDen, hp5, ↓reduceIte]
    rw [hsLo, hmin]
    rfl
  · have hp_ge5 : 5 ≤ p := by omega
    have hmin : min (p + 1) 5 = 5 := by omega
    have hsplit : Finset.range (p + 1) = Finset.range 5 ∪ Finset.Ico 5 (p + 1) := by
      ext e
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range 5) (Finset.Ico 5 (p + 1)) := by
      rw [Finset.disjoint_left]
      intro e he he'
      simp only [Finset.mem_range] at he
      simp only [Finset.mem_Ico] at he'
      omega
    have hsHi_eq : (sHiNum p : ℝ) / (sHiDen p : ℝ) =
        (sLoNum p : ℝ) / (sLoDen p : ℝ) + 1 / (120 * (p : ℝ) ^ 4 * ((p : ℝ) - 1)) := by
      have h1p : (1 : ℕ) ≤ p := hp.one_le
      have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub h1p]; simp
      simp only [sHiNum, sHiDen, hp5, ↓reduceIte, sLoDen, Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, hsub]
      field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
    unfold S
    rw [hsplit, Finset.sum_union hdisj, hsHi_eq, hsLo, hmin]
    rw [add_le_add_iff_left]
    have hterm : ∀ e ∈ Finset.Ico 5 (p + 1),
        (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) ≤ (1 / 120 : ℝ) * (1 / (p : ℝ)) ^ e := by
      intro e he
      have he5 : 5 ≤ e := (Finset.mem_Ico.mp he).1
      have hf120 := factorial_ge_120 he5
      have hcf := choose_mul_factorial_le_pow p e
      have hch : (Nat.choose p e : ℝ) ≤ (p : ℝ) ^ e / 120 := by
        calc (Nat.choose p e : ℝ)
            ≤ (p : ℝ) ^ e / (e.factorial : ℝ) := by
              rw [le_div_iff₀ (by positivity)]; exact hcf
          _ ≤ (p : ℝ) ^ e / 120 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hf120
      rw [show (p : ℝ) ^ (2 * e) = (p : ℝ) ^ e * (p : ℝ) ^ e by ring,
        show (1 / (p : ℝ)) ^ e = ((p : ℝ) ^ e)⁻¹ by rw [one_div, inv_pow],
        show (1 / 120 : ℝ) * ((p : ℝ) ^ e)⁻¹ = ((p : ℝ) ^ e / 120) / ((p : ℝ) ^ e * (p : ℝ) ^ e) by
          field_simp [hp_pos.ne']]
      exact div_le_div_of_nonneg_right hch (by positivity)
    have hr0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; exact_mod_cast hp.one_lt
    calc ∑ e ∈ Finset.Ico 5 (p + 1), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e)
        ≤ ∑ e ∈ Finset.Ico 5 (p + 1), (1 / 120 : ℝ) * (1 / (p : ℝ)) ^ e := Finset.sum_le_sum hterm
      _ = (1 / 120 : ℝ) * ∑ e ∈ Finset.Ico 5 (p + 1), (1 / (p : ℝ)) ^ e := by rw [← Finset.mul_sum]
      _ ≤ (1 / 120 : ℝ) * ((1 / (p : ℝ)) ^ 5 / (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_Ico_pow_le hr0 hr1 5 (p + 1)) (by norm_num)
      _ = 1 / (120 * (p : ℝ) ^ 4 * ((p : ℝ) - 1)) := by
          field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]

private def ps150 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

private def loVals : List ℕ :=
  [8138020833, 7656560966, 7555719136, 7519205479, 7509807773, 7504118081,
   7501574196, 7499752385, 7498725417, 7498213088, 7497793676, 7497547003,
   7497365713, 7497208563, 7497088219, 7497004294, 7496943458, 7496888412,
   7496846869, 7496811959, 7496779841, 7496754499, 7496732647, 7496714923,
   7496701233, 7496689106, 7496677671, 7496667471, 7496657823, 7496649163,
   7496643063, 7496637505, 7496632645, 7496627992, 7496624214]

private def hiVals : List ℕ :=
  [8138020834, 7656560968, 7555760540, 7519254235, 7509857250, 7504167859,
   7501624046, 7499802275, 7498775320, 7498262995, 7497843586, 7497596914,
   7497415625, 7497258476, 7497138133, 7497054209, 7496993373, 7496938327,
   7496896785, 7496861876, 7496829759, 7496804418, 7496782567, 7496764844,
   7496751155, 7496739029, 7496727595, 7496717396, 7496707749, 7496699090,
   7496692991, 7496687434, 7496682575, 7496677923, 7496674146]

private def stepLo (a : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | p :: ps, l1 :: ls =>
    ((p + 1) * (sLoDen p) ^ 2 * l1 ≤ (p - 1) * (sLoNum p) ^ 2 * a) && stepLo l1 ps ls
  | _, _ => false

private def stepHi (a : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | p :: ps, h1 :: hs =>
    ((p - 1) * (sHiNum p) ^ 2 * a ≤ (p + 1) * (sHiDen p) ^ 2 * h1) && stepHi h1 ps hs
  | _, _ => false

private def isSmallPrimeTest (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 ||
    (1 < p && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0)

private lemma prime_iff_smallTest {p : ℕ} (hp : p < 150) :
    p.Prime ↔ isSmallPrimeTest p = true := by
  have hdvd_small : ∀ m : ℕ, 2 ≤ m → m ≤ 12 → 2 ∣ m ∨ 3 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m ∨ 11 ∣ m := by
    intro m hm1 hm2
    interval_cases m <;> decide
  constructor
  · intro hpr
    by_cases hsmall : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11
    · rcases hsmall with rfl | rfl | rfl | rfl | rfl <;> decide
    · have hp1 : 1 < p := hpr.one_lt
      have hnd (q : ℕ) (hq : q.Prime) (hne : p ≠ q) : p % q ≠ 0 := by
        intro hmod
        have hdvd := Nat.dvd_of_mod_eq_zero hmod
        rcases hpr.eq_one_or_self_of_dvd q hdvd with h1 | hself
        · exact hq.ne_one h1
        · exact hne hself.symm
      have h2ne : p % 2 ≠ 0 := hnd 2 Nat.prime_two (by tauto)
      have h2 : p % 2 = 1 := by omega
      have h3 : p % 3 ≠ 0 := hnd 3 Nat.prime_three (by tauto)
      have h5 : p % 5 ≠ 0 := hnd 5 (by decide) (by tauto)
      have h7 : p % 7 ≠ 0 := hnd 7 (by decide) (by tauto)
      have h11 : p % 11 ≠ 0 := hnd 11 (by decide) (by tauto)
      simp [isSmallPrimeTest, hp1, h2, h3, h5, h7, h11]
  · intro ht
    simp only [isSmallPrimeTest, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, decide_eq_true_eq] at ht
    rcases ht with ((((rfl | rfl) | rfl) | rfl) | rfl) | ⟨⟨⟨⟨⟨hp1, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩
    · decide
    · decide
    · decide
    · decide
    · decide
    · rw [Nat.prime_def_le_sqrt]
      refine ⟨hp1, fun m hm1 hm2 hdvd => ?_⟩
      have hsq : m ≤ 12 := by
        have hlt : Nat.sqrt p < 13 := Nat.sqrt_lt'.mpr (by omega)
        omega
      have hmod : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rcases hdvd_small m hm1 hsq with h | h | h | h | h
      · exact h2 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
      · exact h3 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
      · exact h5 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
      · exact h7 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
      · exact h11 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))

private def checkBlock (k : ℕ) : Bool :=
  (List.range 10).all fun i =>
    let p := 10 * k + i
    (isSmallPrimeTest p) == decide (p ∈ ps150)

private lemma ps150_nodup : ps150.Nodup := by decide
private lemma ps150_blocks_ok : (List.range 15).all checkBlock = true := by decide
private lemma ps150_lt : ∀ p ∈ ps150, p < 150 := by decide
private lemma ps150_ge2 : ∀ p ∈ ps150, 2 ≤ p := by decide
private lemma stepLo_ok : stepLo 10000000000 ps150 loVals = true := by decide
private lemma stepHi_ok : stepHi 10000000000 ps150 hiVals = true := by decide

private lemma ps150_mem {p : ℕ} (hp : p < 150) : p.Prime ↔ p ∈ ps150 := by
  have hk : p / 10 ∈ List.range 15 := List.mem_range.mpr (by omega)
  have hi : p % 10 ∈ List.range 10 := List.mem_range.mpr (by omega)
  have hb := List.all_eq_true.mp ps150_blocks_ok (p / 10) hk
  have hbi := List.all_eq_true.mp hb (p % 10) hi
  change ((isSmallPrimeTest (10 * (p / 10) + p % 10)) ==
    decide (10 * (p / 10) + p % 10 ∈ ps150)) = true at hbi
  rw [Nat.div_add_mod p 10, beq_iff_eq] at hbi
  have hiff : isSmallPrimeTest p = true ↔ p ∈ ps150 := by
    constructor
    · intro h1; rw [h1] at hbi; exact decide_eq_true_eq.mp hbi.symm
    · intro h2; rw [hbi]; exact decide_eq_true h2
  exact (prime_iff_smallTest hp).trans hiff

private lemma primesBelow_150_eq : Nat.primesBelow 150 = ps150.toFinset := by
  ext p
  simp only [Nat.mem_primesBelow, List.mem_toFinset]
  constructor
  · rintro ⟨hp1, hp2⟩
    exact (ps150_mem hp1).mp hp2
  · intro hp
    have hlt := ps150_lt p hp
    exact ⟨hlt, (ps150_mem hlt).mpr hp⟩

private noncomputable def rLo (p : ℕ) : ℝ :=
  (((p : ℝ) - 1) / ((p : ℝ) + 1)) * ((sLoNum p : ℝ) / (sLoDen p : ℝ)) ^ 2

private noncomputable def rHi (p : ℕ) : ℝ :=
  (((p : ℝ) - 1) / ((p : ℝ) + 1)) * ((sHiNum p : ℝ) / (sHiDen p : ℝ)) ^ 2

private lemma stepLo_bound (ps ls : List ℕ) (a : ℕ)
    (h : stepLo a ps ls = true) (hge : ∀ p ∈ ps, 2 ≤ p) :
    (ls.getLastD a : ℝ) ≤ (a : ℝ) * (ps.map rLo).prod := by
  induction ps generalizing ls a with
  | nil =>
    cases ls with
    | nil => simp
    | cons _ _ => simp [stepLo] at h
  | cons p ps ih =>
    cases ls with
    | nil => simp [stepLo] at h
    | cons l1 ls =>
      simp only [stepLo, Bool.and_eq_true, decide_eq_true_eq] at h
      have hp2 : 2 ≤ p := hge p (by simp)
      have hden_pos : 0 < sLoDen p := pow_pos (by omega) 8
      have hcast : ((p : ℝ) + 1) * (sLoDen p : ℝ) ^ 2 * (l1 : ℝ) ≤
          ((p : ℝ) - 1) * (sLoNum p : ℝ) ^ 2 * (a : ℝ) := by
        have hp1 : 1 ≤ p := by omega
        have hn : ((p + 1) * (sLoDen p) ^ 2 * l1 : ℝ) ≤ ((p - 1) * (sLoNum p) ^ 2 * a : ℝ) := by
          exact_mod_cast h.1
        push_cast at hn ⊢
        exact hn
      have hstep : (l1 : ℝ) ≤ (a : ℝ) * rLo p := by
        have hpos1 : (0 : ℝ) < (p : ℝ) + 1 := by exact_mod_cast (by omega : 0 < p + 1)
        have hpos2 : (0 : ℝ) < (sLoDen p : ℝ) ^ 2 := by exact_mod_cast pow_pos hden_pos 2
        rw [show (a : ℝ) * rLo p =
            (((p : ℝ) - 1) * (sLoNum p : ℝ) ^ 2 * (a : ℝ)) / (((p : ℝ) + 1) * (sLoDen p : ℝ) ^ 2) by
          unfold rLo
          field_simp [hpos1.ne', show (sLoDen p : ℝ) ≠ 0 by positivity]]
        rw [le_div_iff₀ (mul_pos hpos1 hpos2)]
        linarith
      have hih := ih ls l1 h.2 (fun q hq => hge q (by simp [hq]))
      have hprod_nonneg : 0 ≤ (ps.map rLo).prod := by
        refine List.prod_nonneg ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hge q (by simp [hq])
        have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith
        unfold rLo
        positivity
      rw [List.getLastD_cons, List.map_cons, List.prod_cons, ← mul_assoc]
      exact hih.trans (mul_le_mul_of_nonneg_right hstep hprod_nonneg)

private lemma stepHi_bound (ps hs : List ℕ) (a : ℕ)
    (h : stepHi a ps hs = true) (hge : ∀ p ∈ ps, 2 ≤ p) :
    (a : ℝ) * (ps.map rHi).prod ≤ (hs.getLastD a : ℝ) := by
  induction ps generalizing hs a with
  | nil =>
    cases hs with
    | nil => simp
    | cons _ _ => simp [stepHi] at h
  | cons p ps ih =>
    cases hs with
    | nil => simp [stepHi] at h
    | cons h1 hs =>
      simp only [stepHi, Bool.and_eq_true, decide_eq_true_eq] at h
      have hp2 : 2 ≤ p := hge p (by simp)
      have hden_pos : 0 < sHiDen p := by
        unfold sHiDen sLoDen
        split_ifs
        · exact pow_pos (by omega) 8
        · exact mul_pos (mul_pos (by omega) (by omega)) (pow_pos (by omega) 8)
      have hcast : ((p : ℝ) - 1) * (sHiNum p : ℝ) ^ 2 * (a : ℝ) ≤
          ((p : ℝ) + 1) * (sHiDen p : ℝ) ^ 2 * (h1 : ℝ) := by
        have hp1 : 1 ≤ p := by omega
        have hn : ((p - 1) * (sHiNum p) ^ 2 * a : ℝ) ≤ ((p + 1) * (sHiDen p) ^ 2 * h1 : ℝ) := by
          exact_mod_cast h.1
        exact hn
      have hstep : (a : ℝ) * rHi p ≤ (h1 : ℝ) := by
        have hpos1 : (0 : ℝ) < (p : ℝ) + 1 := by exact_mod_cast (by omega : 0 < p + 1)
        have hpos2 : (0 : ℝ) < (sHiDen p : ℝ) ^ 2 := by exact_mod_cast pow_pos hden_pos 2
        rw [show (a : ℝ) * rHi p =
            (((p : ℝ) - 1) * (sHiNum p : ℝ) ^ 2 * (a : ℝ)) / (((p : ℝ) + 1) * (sHiDen p : ℝ) ^ 2) by
          unfold rHi
          field_simp [hpos1.ne', show (sHiDen p : ℝ) ≠ 0 by positivity]]
        rw [div_le_iff₀ (mul_pos hpos1 hpos2)]
        linarith
      have hih := ih hs h1 h.2 (fun q hq => hge q (by simp [hq]))
      have hprod_nonneg : 0 ≤ (ps.map rHi).prod := by
        refine List.prod_nonneg ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hge q (by simp [hq])
        have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith
        unfold rHi
        positivity
      rw [List.getLastD_cons, List.map_cons, List.prod_cons, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hstep hprod_nonneg).trans hih

private lemma prod_list_le_prod_list (ps : List ℕ) (f g : ℕ → ℝ)
    (hf0 : ∀ p ∈ ps, 0 ≤ f p) (hfg : ∀ p ∈ ps, f p ≤ g p) :
    (ps.map f).prod ≤ (ps.map g).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 := hfg p (by simp)
    have hp0 := hf0 p (by simp)
    have h2 := ih (fun q hq => hf0 q (by simp [hq])) (fun q hq => hfg q (by simp [hq]))
    have hps0 : 0 ≤ (ps.map f).prod := List.prod_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
      exact hf0 q (by simp [hq])
    exact mul_le_mul h1 h2 hps0 (hp0.trans h1)

private lemma head_prod_bounds :
    (7496624214 : ℝ) / 10000000000 ≤ ∏ p ∈ Nat.primesBelow 150, R p ∧
      ∏ p ∈ Nat.primesBelow 150, R p ≤ (7496674146 : ℝ) / 10000000000 := by
  have hlo_b := stepLo_bound ps150 loVals 10000000000 stepLo_ok ps150_ge2
  have hhi_b := stepHi_bound ps150 hiVals 10000000000 stepHi_ok ps150_ge2
  have hlo_last : loVals.getLastD 10000000000 = 7496624214 := by decide
  have hhi_last : hiVals.getLastD 10000000000 = 7496674146 := by decide
  rw [hlo_last] at hlo_b
  rw [hhi_last] at hhi_b
  norm_num at hlo_b hhi_b
  have hprod_lo : (ps150.map rLo).prod ≤ ∏ p ∈ Nat.primesBelow 150, R p := by
    rw [primesBelow_150_eq, List.prod_toFinset _ ps150_nodup]
    refine prod_list_le_prod_list ps150 rLo R ?_ ?_
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast ps150_ge2 p hp
      have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith
      unfold rLo
      positivity
    · intro p hp
      have hlt := ps150_lt p hp
      have hpr : p.Prime := (ps150_mem hlt).mpr hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith
      unfold rLo R
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (sLo_le_S hpr) 2
  have hprod_hi : ∏ p ∈ Nat.primesBelow 150, R p ≤ (ps150.map rHi).prod := by
    rw [primesBelow_150_eq, List.prod_toFinset _ ps150_nodup]
    refine prod_list_le_prod_list ps150 R rHi ?_ ?_
    · intro p hp
      exact R_nonneg ((ps150_mem (ps150_lt p hp)).mpr hp)
    · intro p hp
      have hlt := ps150_lt p hp
      have hpr : p.Prime := (ps150_mem hlt).mpr hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith
      unfold R rHi
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hs0 : 0 ≤ S p := by unfold S; exact Finset.sum_nonneg fun _ _ => by positivity
      exact pow_le_pow_left₀ hs0 (S_le_sHi hpr) 2
  constructor
  · have h1 : (7496624214 : ℝ) / 10000000000 ≤ (ps150.map rLo).prod := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    exact h1.trans hprod_lo
  · have h2 : (ps150.map rHi).prod ≤ (7496674146 : ℝ) / 10000000000 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    exact hprod_hi.trans h2

theorem main_proof : type_of% @OMA.S_oeis_a182938.main := by
  let c : ℝ := (1 / 2 : ℝ) * ∑' d : ℕ, gTerm d
  refine ⟨c, ?_, tendsto_a_sum_div_sq⟩
  have hc_nonneg : 0 ≤ c := by
    refine ge_of_tendsto tendsto_a_sum_div_sq (Eventually.of_forall fun N => ?_)
    positivity
  have hc_sq : 4 * c ^ 2 = (∑' d : ℕ, gTerm d) ^ 2 := by
    simp only [c]; ring
  obtain ⟨ht_lo, ht_hi⟩ := tail_bounds_ratio
  obtain ⟨hh_lo, hh_hi⟩ := head_prod_bounds
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := by linarith
  have hratio_lo : (1 - 1 / (149 : ℝ) ^ 2) * ((7496624214 : ℝ) / 10000000000) ≤
      (∑' d : ℕ, gTerm d) ^ 2 / (6 / Real.pi ^ 2) := by
    refine le_trans ?_ ht_lo
    exact mul_le_mul_of_nonneg_left hh_lo (by norm_num)
  have hratio_hi : (∑' d : ℕ, gTerm d) ^ 2 / (6 / Real.pi ^ 2) ≤
      (7496674146 : ℝ) / 10000000000 := ht_hi.trans hh_hi
  rw [← hc_sq] at hratio_lo hratio_hi
  have hc2_gt : (0.33753 : ℝ) ^ 2 < c ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hratio_lo
    have hpi_sq_lt : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
    have hnum : (0.33753 : ℝ) ^ 2 * (4 * (3.141593 : ℝ) ^ 2 / 6) <
        (1 - 1 / (149 : ℝ) ^ 2) * ((7496624214 : ℝ) / 10000000000) := by norm_num
    nlinarith
  have hc2_lt : c ^ 2 < (0.33755 : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hratio_hi
    have hpi_sq_gt : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hnum : ((7496674146 : ℝ) / 10000000000) * (6 / (4 * (3.141592 : ℝ) ^ 2)) <
        (0.33755 : ℝ) ^ 2 := by norm_num
    have h1 : c ^ 2 ≤ ((7496674146 : ℝ) / 10000000000) * (6 / (4 * Real.pi ^ 2)) := by
      rw [show ((7496674146 : ℝ) / 10000000000 : ℝ) * (6 / (4 * Real.pi ^ 2)) =
          ((7496674146 : ℝ) / 10000000000 * (6 / Real.pi ^ 2)) / 4 by ring]
      linarith
    have h2 : ((7496674146 : ℝ) / 10000000000) * (6 / (4 * Real.pi ^ 2)) <
        ((7496674146 : ℝ) / 10000000000) * (6 / (4 * (3.141592 : ℝ) ^ 2)) := by
      refine mul_lt_mul_of_pos_left ?_ (by norm_num)
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    linarith
  have hc_gt : (0.33753 : ℝ) < c := by nlinarith
  have hc_lt : c < (0.33755 : ℝ) := by nlinarith
  rw [abs_lt]
  constructor <;> linarith

end OeisA182938Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a182938.main :=
  OeisA182938Proof.main_proof
