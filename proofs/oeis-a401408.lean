import OMAStatements.S_oeis_a401408
import Mathlib

/-!
# Disproof of OEIS A401408 (Cesaro mean of partial sums of A209661)

Let `f = OMA.S_oeis_a401408.f` and `a = OMA.S_oeis_a401408.a`. We prove unconditionally that
the Cesaro mean `(1 / N) * sum_{n=1..N} a n / sqrt n` does not converge to any complex limit `c`.

Credits:
- Analytic contradiction route (convolution + Abel/Euler-Maclaurin continuation + zero of L(s, chi4))
  and full formalization: gemini (2026-12-01).
- Subquadratic log-growth entire-zero lemma (`exists_zero_of_stationary_of_subquadratic_log_growth`)
  and right-half-strip reduction: codex-terra (2026-12-01).
- Real-zero allowance, completed Hurwitz/sine symmetry, C(3) vs C(5) nonconstancy, and elementary
  Gamma subquadratic bound: codex (2026-12-01).
-/

namespace OMA.GeminiA401408

open Complex Filter Metric MeasureTheory Set Topology
open scoped BigOperators

private abbrev f := OMA.S_oeis_a401408.f
private abbrev a := OMA.S_oeis_a401408.a
private noncomputable abbrev quarter : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)

/-! ## Part 1: Dirichlet convolution identity -/

private noncomputable def chi4 (n : ℕ) : ℂ :=
  ((Real.sin (2 * Real.pi * (1 / 4 : ℝ) * (n : ℝ)) : ℝ) : ℂ)

private lemma chi4_val (n : ℕ) :
    chi4 n = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  have hdiv : (n : ℝ) = (n % 4 : ℕ) + 4 * (n / 4 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n 4).symm
  have harg : 2 * Real.pi * (1 / 4 : ℝ) * (n : ℝ) =
      (n % 4 : ℕ) * (Real.pi / 2) + (n / 4 : ℕ) * (2 * Real.pi) := by
    rw [hdiv]; ring
  have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ) * (n : ℝ)) =
      Real.sin ((n % 4 : ℕ) * (Real.pi / 2)) := by
    rw [harg, Real.sin_add_nat_mul_two_pi]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  simp only [chi4, hsin]
  interval_cases h : n % 4
  · simp
  · simp [Real.sin_pi_div_two]
  · simp [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  · simp [show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]

private lemma chi4_zero : chi4 0 = 0 := by simp [chi4_val]

private lemma chi4_one : chi4 1 = 1 := by simp [chi4_val]

private lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  simp only [chi4_val]
  rw [Nat.mul_mod]
  have hm : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases h1 : m % 4 <;> interval_cases h2 : n % 4 <;> norm_num

private lemma f_one : f 1 = 1 := by
  simp [f, OMA.S_oeis_a401408.f]

private lemma f_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : f (m * n) = f m * f n := by
  simp only [f, OMA.S_oeis_a401408.f]
  have hperm := Nat.perm_primeFactorsList_mul hm hn
  have hlen : ((m * n).primeFactorsList.filter (fun p => p % 4 = 1)).length =
      (m.primeFactorsList.filter (fun p => p % 4 = 1)).length +
      (n.primeFactorsList.filter (fun p => p % 4 = 1)).length := by
    rw [(hperm.filter _).length_eq, List.filter_append, List.length_append]
  rw [hlen, pow_add]

private lemma f_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) : f (m ^ k) = (f m) ^ k := by
  induction k with
  | zero => simp [f_one]
  | succ k ih =>
    rw [pow_succ, f_mul (pow_ne_zero k hm) hm, ih, pow_succ]

private lemma f_prime {p : ℕ} (hp : p.Prime) :
    f p = if p % 4 = 1 then -1 else 1 := by
  simp only [f, OMA.S_oeis_a401408.f, Nat.primeFactorsList_prime hp]
  by_cases h : p % 4 = 1 <;> simp [h]

private lemma norm_f_cast (n : ℕ) : ‖(f n : ℂ)‖ = 1 := by
  simp [f, OMA.S_oeis_a401408.f]

private def fA : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else (f n : ℂ)
  map_zero' := rfl

private noncomputable def chi4A : ArithmeticFunction ℂ where
  toFun n := chi4 n
  map_zero' := chi4_zero

private lemma fA_isMult : fA.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [fA, f_one], ?_⟩
  intro m n hm hn _
  simp [fA, hm, hn, mul_ne_zero hm hn, f_mul hm hn]

private lemma chi4A_isMult : chi4A.IsMultiplicative := by
  refine ⟨chi4_one, fun {m n} _ => chi4_mul m n⟩

/-- Indicator of `{m^2 | m >= 1} union {2 * m^2 | m >= 1}` (equivalently, positive integers
whose odd part is a square). -/
private def indTwoSqPred (n : ℕ) : Prop :=
  n ≠ 0 ∧ (IsSquare n ∨ ∃ m : ℕ, n = 2 * m ^ 2)

private lemma indTwoSqPred_iff_odd_part {n : ℕ} (hn : n ≠ 0) :
    indTwoSqPred n ↔ ∀ p : ℕ, p.Prime → p ≠ 2 → Even (n.factorization p) := by
  constructor
  · rintro ⟨_, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩ p hp hp2
    · have hm : m ≠ 0 := by intro h; subst h; simp at hn
      rw [← sq, Nat.factorization_pow]
      simp
    · have hm : m ≠ 0 := by intro h; subst h; simp at hn
      rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hm), Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply,
        if_neg hp2.symm, zero_add, Nat.factorization_pow]
      simp
  · intro hev
    refine ⟨hn, ?_⟩
    -- Write n = 2^(v_2) * prod_{p != 2} p^(v_p); every odd v_p is even
    let m : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
    have hfact := Nat.prod_factorization_pow_eq_self hn
    have hprod_sq : ∀ p ∈ n.primeFactors,
        p ^ n.factorization p =
          (if p = 2 ∧ Odd (n.factorization 2) then 2 else 1) * (p ^ (n.factorization p / 2)) ^ 2 := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      by_cases hp2 : p = 2
      · subst hp2
        rcases Nat.even_or_odd (n.factorization 2) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hnot : ¬ Odd (n.factorization 2) := by
            rw [Nat.not_odd_iff_even]; exact ⟨k, hk⟩
          rw [if_neg (by tauto), one_mul, hk, show (k + k) / 2 = k by omega, ← pow_mul]
          congr 1; omega
        · have hodd : Odd (n.factorization 2) := ⟨k, hk⟩
          rw [if_pos ⟨rfl, hodd⟩, hk, show (2 * k + 1) / 2 = k by omega, ← pow_mul, ← pow_succ']
          congr 1; omega
      · simp only [hp2, false_and, ↓reduceIte, one_mul]
        obtain ⟨k, hk⟩ := hev p hpp hp2
        rw [hk, show (k + k) / 2 = k by omega, ← pow_mul]
        congr 1; omega
    have hsplit : n =
        (∏ p ∈ n.primeFactors, if p = 2 ∧ Odd (n.factorization 2) then 2 else 1) * m ^ 2 := by
      calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
            simpa [Finsupp.prod, Nat.support_factorization] using hfact.symm
        _ = ∏ p ∈ n.primeFactors,
              ((if p = 2 ∧ Odd (n.factorization 2) then 2 else 1) * (p ^ (n.factorization p / 2)) ^ 2) :=
            Finset.prod_congr rfl hprod_sq
        _ = (∏ p ∈ n.primeFactors, if p = 2 ∧ Odd (n.factorization 2) then 2 else 1) * m ^ 2 := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow]
    by_cases hodd2 : Odd (n.factorization 2)
    · right
      refine ⟨m, ?_⟩
      have h2mem : 2 ∈ n.primeFactors := by
        rw [Nat.mem_primeFactors]
        refine ⟨Nat.prime_two, ?_, hn⟩
        have hpos : n.factorization 2 ≠ 0 := by
          intro h0; rw [h0] at hodd2; exact (by decide : ¬ Odd 0) hodd2
        exact Nat.dvd_of_factorization_pos hpos
      have hprod2 : (∏ p ∈ n.primeFactors, if p = 2 ∧ Odd (n.factorization 2) then 2 else 1) = 2 := by
        rw [Finset.prod_eq_single 2]
        · simp [hodd2]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd h2mem h
      rw [hprod2] at hsplit
      exact hsplit
    · left
      have hprod1 : (∏ p ∈ n.primeFactors, if p = 2 ∧ Odd (n.factorization 2) then 2 else 1) = 1 :=
        Finset.prod_eq_one fun p _ => by simp [hodd2]
      rw [hprod1, one_mul] at hsplit
      exact ⟨m, by rw [← sq]; exact hsplit⟩

private noncomputable def indTwoSqA : ArithmeticFunction ℂ where
  toFun n := by classical exact if indTwoSqPred n then 1 else 0
  map_zero' := by classical simp [indTwoSqPred]

private lemma indTwoSqA_isMult : indTwoSqA.IsMultiplicative := by
  classical
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · have h1 : indTwoSqPred 1 := ⟨one_ne_zero, Or.inl ⟨1, by norm_num⟩⟩
    simp [indTwoSqA, h1]
  · intro m n hm hn hcop
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [indTwoSqA, ArithmeticFunction.coe_mk]
    have hiff : indTwoSqPred (m * n) ↔ indTwoSqPred m ∧ indTwoSqPred n := by
      rw [indTwoSqPred_iff_odd_part hmn, indTwoSqPred_iff_odd_part hm, indTwoSqPred_iff_odd_part hn]
      constructor
      · intro h
        refine ⟨fun p hp hp2 => ?_, fun p hp hp2 => ?_⟩
        · have hp_ev := h p hp hp2
          rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at hp_ev
          by_cases hd : p ∣ m
          · have hnd : ¬ p ∣ n := fun hdn => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd hdn)
            rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero] at hp_ev
            exact hp_ev
          · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Even.zero
        · have hp_ev := h p hp hp2
          rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at hp_ev
          by_cases hd : p ∣ n
          · have hnd : ¬ p ∣ m := fun hdm => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdm hd)
            rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hp_ev
            exact hp_ev
          · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Even.zero
      · rintro ⟨hm', hn'⟩ p hp hp2
        rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
        exact (hm' p hp hp2).add (hn' p hp hp2)
    by_cases h1 : indTwoSqPred m <;> by_cases h2 : indTwoSqPred n <;> simp [hiff, h1, h2]

private lemma conv_eq_indTwoSqA : fA * chi4A = indTwoSqA := by
  classical
  have hmult1 : (fA * chi4A).IsMultiplicative := fA_isMult.mul chi4A_isMult
  have hmult2 : indTwoSqA.IsMultiplicative := indTwoSqA_isMult
  ext n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp [hmult1.map_one, hmult2.map_one]
    | succ k =>
      set m := k + 1
      have hpm : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
      -- Compute (fA * chi4A) (p ^ m) using divisors of prime power
      have hconv : (fA * chi4A) (p ^ m) = ∑ j ∈ Finset.range (m + 1), fA (p ^ j) * chi4A (p ^ (m - j)) := by
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => fA d * chi4A e),
          Nat.divisors_prime_pow hp, Finset.sum_map]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [Function.Embedding.coeFn_mk]
        rw [Nat.pow_div hjle hp.pos]
      rw [hconv]
      have hpred : indTwoSqPred (p ^ m) ↔ p = 2 ∨ Even m := by
        rw [indTwoSqPred_iff_odd_part hpm]
        constructor
        · intro h
          by_cases hp2 : p = 2
          · exact Or.inl hp2
          · right
            have := h p hp hp2
            rwa [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at this
        · intro h q hq hq2
          rw [Nat.Prime.factorization_pow hp, Finsupp.single_apply]
          by_cases hqp : p = q
          · subst hqp
            simp only [↓reduceIte]
            exact h.resolve_left hq2
          · simp [hqp]
      have hsum_alt : ∀ r : ℕ,
          (∑ j ∈ Finset.range (r + 1), ((-1 : ℂ) ^ j)) = if Even r then 1 else 0 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih]
          rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hnot : ¬ Even (r + 1) := by rw [ht]; intro ⟨u, hu⟩; omega
            have hev : Even r := ⟨t, ht⟩
            rw [if_pos hev, if_neg hnot, ht, pow_succ, ← two_mul, pow_mul]
            norm_num
          · have hev1 : Even (r + 1) := ⟨t + 1, by omega⟩
            have hnot : ¬ Even r := Nat.not_even_iff_odd.mpr ⟨t, ht⟩
            rw [if_neg hnot, if_pos hev1, ht, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]
            norm_num
      by_cases hp2 : p = 2
      · subst hp2
        have hrhs : indTwoSqA (2 ^ m) = 1 := by
          simp [indTwoSqA, hpred]
        rw [hrhs, Finset.sum_eq_single m]
        · have hf2 : f 2 = 1 := by simp [f_prime Nat.prime_two]
          simp [fA, chi4A, f_pow (by norm_num : (2 : ℕ) ≠ 0), hf2, chi4_one]
        · intro j hj hjm
          have hjlt : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
          have h2dvd : 2 ∣ 2 ^ (m - j) := dvd_pow_self 2 (by omega)
          have hmod : 2 ^ (m - j) % 4 = 0 ∨ 2 ^ (m - j) % 4 = 2 := by
            obtain ⟨t, ht⟩ := h2dvd
            omega
          have hchi0 : chi4 (2 ^ (m - j)) = 0 := by
            rw [chi4_val]; rcases hmod with h | h <;> simp [h]
          simp [chi4A, hchi0]
        · intro hm_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not
      · have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
          have hodd := hp.eq_two_or_odd.resolve_left hp2
          omega
        have hrhs : indTwoSqA (p ^ m) = if Even m then 1 else 0 := by
          simp [indTwoSqA, hpred, hp2]
        rw [hrhs]
        rcases hmod4 with hp1 | hp3
        · have hfp : f p = -1 := by rw [f_prime hp, if_pos hp1]
          have hchip : chi4 p = 1 := by rw [chi4_val, if_pos hp1]
          have hterm : ∀ j ∈ Finset.range (m + 1),
              fA (p ^ j) * chi4A (p ^ (m - j)) = (-1 : ℂ) ^ j := by
            intro j _
            have hchi_pow : chi4 (p ^ (m - j)) = 1 := by
              induction (m - j) with
              | zero => simp [chi4_one]
              | succ t iht => rw [pow_succ, chi4_mul, iht, hchip, mul_one]
            simp [fA, chi4A, hp.ne_zero, f_pow hp.ne_zero, hfp, hchi_pow]
          rw [Finset.sum_congr rfl hterm, hsum_alt]
        · have hfp : f p = 1 := by rw [f_prime hp, if_neg (by omega)]
          have hchip : chi4 p = -1 := by rw [chi4_val, if_neg (by omega), if_pos hp3]
          have hterm : ∀ j ∈ Finset.range (m + 1),
              fA (p ^ j) * chi4A (p ^ (m - j)) = (-1 : ℂ) ^ (m - j) := by
            intro j _
            have hchi_pow : chi4 (p ^ (m - j)) = (-1 : ℂ) ^ (m - j) := by
              induction (m - j) with
              | zero => simp [chi4_one]
              | succ t iht => rw [pow_succ, chi4_mul, iht, hchip, pow_succ]
            simp [fA, chi4A, hp.ne_zero, f_pow hp.ne_zero, hfp, hchi_pow]
          rw [Finset.sum_congr rfl hterm]
          have hrev : (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (m - j)) =
              ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j := by
            simpa using Finset.sum_range_reflect (fun j => (-1 : ℂ) ^ j) (m + 1)
          rw [hrev, hsum_alt]
  | coprime a b ha hb hcop iha ihb =>
    rw [hmult1.map_mul_of_coprime hcop, hmult2.map_mul_of_coprime hcop, iha, ihb]

private lemma LSeriesHasSum_indTwoSqA {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => indTwoSqA n) s ((1 + (2 : ℂ) ^ (-s)) * riemannZeta (2 * s)) := by
  classical
  have h2s : 1 < (2 * s).re := by simp; linarith
  have hs_ne : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have h2s_ne : 2 * s ≠ 0 := by intro h; rw [h] at h2s; simp at h2s; linarith
  have hzeta_sq : HasSum (fun m : ℕ => 1 / ((m : ℂ) ^ 2) ^ s) (riemannZeta (2 * s)) := by
    have hsum : Summable (fun m : ℕ => 1 / (m : ℂ) ^ (2 * s)) := by
      have h1 := LSeriesSummable_one_iff.mpr h2s
      refine h1.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term, h2s_ne]
      · simp [LSeries.term_of_ne_zero hn]
    rw [zeta_eq_tsum_one_div_nat_cpow h2s]
    refine hsum.hasSum.congr_fun fun m => ?_
    by_cases hm : m = 0
    · subst hm; simp [hs_ne, h2s_ne]
    · congr 1
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [sq, show ((m : ℂ) * (m : ℂ)) = (((m : ℝ) : ℂ) * ((m : ℝ) : ℂ)) by norm_cast,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m),
        ← Complex.cpow_add _ _ (by exact_mod_cast hm0), two_mul]
      norm_cast
  let sqTerm : ℕ → ℂ := fun n => if n ≠ 0 ∧ IsSquare n then (n : ℂ) ^ (-s) else 0
  let twoSqTerm : ℕ → ℂ := fun n => if n ≠ 0 ∧ ∃ m : ℕ, n = 2 * m ^ 2 then (n : ℂ) ^ (-s) else 0
  have hdisj : ∀ n : ℕ, ¬ (n ≠ 0 ∧ IsSquare n ∧ ∃ m : ℕ, n = 2 * m ^ 2) := by
    rintro n ⟨hn, ⟨k, hk⟩, ⟨m, hm⟩⟩
    have hkm : k * k = 2 * m ^ 2 := hk.symm.trans hm
    have hk0 : k ≠ 0 := by intro h; subst h; simp at hk; exact hn hk
    have hm0 : m ≠ 0 := by intro h; subst h; simp at hm; exact hn hm
    have hv := congrArg (fun x => x.factorization 2) hkm
    rw [← sq, Nat.factorization_pow, Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hm0),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_same] at hv
    simp only [smul_eq_mul] at hv
    omega
  have hsum_sq : HasSum sqTerm (riemannZeta (2 * s)) := by
    have hinj : Function.Injective (fun m : ℕ => m ^ 2) := fun a b h => by
      dsimp at h
      nlinarith [sq_nonneg a, sq_nonneg b]
    have h1 : HasSum (fun m : ℕ => sqTerm (m ^ 2)) (riemannZeta (2 * s)) := by
      refine hzeta_sq.congr_fun fun m => ?_
      by_cases hm : m = 0
      · subst hm; simp [sqTerm, hs_ne]
      · have hsq : IsSquare (m ^ 2) := ⟨m, sq m⟩
        simp [sqTerm, hm, hsq, cpow_neg, one_div]
    rw [← Function.Injective.hasSum_iff hinj]
    · exact h1
    · intro n hn
      simp only [sqTerm, ite_eq_right_iff, and_imp]
      rintro _ ⟨k, rfl⟩
      exact absurd ⟨k, sq k⟩ hn
  have hsum_twoSq : HasSum twoSqTerm ((2 : ℂ) ^ (-s) * riemannZeta (2 * s)) := by
    have hinj : Function.Injective (fun m : ℕ => 2 * m ^ 2) := fun a b h => by
      dsimp at h
      have hsq : a ^ 2 = b ^ 2 := by omega
      nlinarith [sq_nonneg a, sq_nonneg b]
    have h1 : HasSum (fun m : ℕ => twoSqTerm (2 * m ^ 2)) ((2 : ℂ) ^ (-s) * riemannZeta (2 * s)) := by
      refine (hzeta_sq.mul_left ((2 : ℂ) ^ (-s))).congr_fun fun m => ?_
      by_cases hm : m = 0
      · subst hm; simp [twoSqTerm, hs_ne]
      · have hne : 2 * m ^ 2 ≠ 0 := by positivity
        have hex : ∃ k : ℕ, 2 * m ^ 2 = 2 * k ^ 2 := ⟨m, rfl⟩
        rw [show twoSqTerm (2 * m ^ 2) = ((2 * m ^ 2 : ℕ) : ℂ) ^ (-s) from if_pos ⟨hne, hex⟩]
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
          show ((2 : ℂ) * (m : ℂ) ^ 2) = (((2 : ℝ) : ℂ) * (((m : ℝ) ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)]
        simp [cpow_neg, one_div]
    rw [← Function.Injective.hasSum_iff hinj]
    · exact h1
    · intro n hn
      simp only [twoSqTerm, ite_eq_right_iff, and_imp]
      rintro _ ⟨m, rfl⟩
      exact absurd ⟨m, rfl⟩ hn
  have htot := hsum_sq.add hsum_twoSq
  rw [← one_add_mul] at htot
  refine htot.congr_fun fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term, sqTerm, twoSqTerm]
  · simp only [LSeries.term_of_ne_zero hn, indTwoSqA, ArithmeticFunction.coe_mk, indTwoSqPred,
      sqTerm, twoSqTerm, hn, true_and, ne_eq, not_false_eq_true]
    by_cases h1 : IsSquare n
    · have h2 : ¬ ∃ m : ℕ, n = 2 * m ^ 2 := fun h => hdisj n ⟨hn, h1, h⟩
      simp [h1, h2, cpow_neg, one_div]
    · by_cases h2 : ∃ m : ℕ, n = 2 * m ^ 2
      · simp [h1, h2, cpow_neg, one_div]
      · simp [h1, h2]

private lemma part1_dirichlet_identity {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (f n : ℂ)) s * HurwitzZeta.sinZeta quarter s =
      (1 + (2 : ℂ) ^ (-s)) * riemannZeta (2 * s) := by
  have hf_sum : LSeriesSummable (fun n => (f n : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by rw [norm_f_cast]) hs
  have hfA_has : LSeriesHasSum (fun n => fA n) s (LSeries (fun n => (f n : ℂ)) s) := by
    have h := hf_sum.LSeriesHasSum
    refine h.congr_fun fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp [fA, hn]
  have hchi_has : LSeriesHasSum (fun n => chi4A n) s (HurwitzZeta.sinZeta quarter s) := by
    simpa [chi4A, chi4, quarter] using HurwitzZeta.LSeriesHasSum_sin (1 / 4 : ℝ) hs
  have hmul : LSeriesHasSum (fun n => (fA * chi4A) n) s
      (LSeries (fun n => (f n : ℂ)) s * HurwitzZeta.sinZeta quarter s) :=
    ArithmeticFunction.LSeriesHasSum_mul hfA_has hchi_has
  rw [conv_eq_indTwoSqA] at hmul
  exact hmul.unique (LSeriesHasSum_indTwoSqA hs)

/-! ## Shared Abel summation and Dirichlet-difference helpers -/

private lemma abel_summation_eq (u U v : ℕ → ℂ) (hU0 : U 0 = 0)
    (hU : ∀ n, U (n + 1) = U n + u (n + 1)) (M : ℕ) :
    (∑ n ∈ Finset.range M, u (n + 1) * v (n + 1)) =
      U M * v (M + 1) + ∑ n ∈ Finset.range M, U (n + 1) * (v (n + 1) - v (n + 2)) := by
  induction M with
  | zero => simp [hU0]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hstep := hU M
    linear_combination -(v (M + 1)) * hstep

private lemma norm_cpow_neg_sub_le {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hderiv : ∀ t ∈ Set.Icc x (x + 1),
      HasDerivWithinAt g ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc x (x + 1)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
      have h := (hasDerivAt_id (t : ℂ)).cpow_const (c := -s)
        (Complex.ofReal_mem_slitPlane.mpr ht0)
      simpa using h
    exact h1.comp_ofReal.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc x (x + 1),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith)) (norm_nonneg s)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc x (x + 1)) (Set.left_mem_Icc.mpr (by linarith))
    (Set.right_mem_Icc.mpr (by linarith))
  rw [norm_sub_rev] at hmvt
  simpa [g] using hmvt

private lemma norm_nat_cpow_neg_sub_le (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  have h := norm_cpow_neg_sub_le (x := ((n + 1 : ℕ) : ℝ)) (by positivity) hs
  have h1 : ((((n + 1 : ℕ) : ℝ) : ℂ)) = ((n + 1 : ℕ) : ℂ) := by norm_cast
  have h2 : (((((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by
    push_cast; ring
  rw [h1, h2] at h
  exact h

private lemma summable_nat_succ_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-r)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.mpr hr
  have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ r)⁻¹) :=
    (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n => ?_
  rw [Real.rpow_neg (by positivity)]

/-! ## Part 2: Existence of a zero of sinZeta (1/4) with 1/2 <= Re rho -/

private lemma exists_zero_of_stationary_of_subquadratic_log_growth
    (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hstationary : deriv F 0 = 0)
    (hnonconst : ∃ z, F z ≠ F 0)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ z, Real.log ‖F z‖ ≤ C * (1 + ‖z‖ * Real.sqrt ‖z‖)) :
    ∃ z, F z = 0 := by
  by_contra! hne
  obtain ⟨C, hC, hbound⟩ := hbound
  have hD : Differentiable ℂ (fun z ↦ deriv F z / F z) :=
    hF.contDiff.differentiable_deriv_two.div hF hne
  obtain ⟨g, hg0, hg⟩ := hD.isExactOn_univ.with_val_at 0 0
  have hg' (z : ℂ) : HasDerivAt g (deriv F z / F z) z := hg z (mem_univ _)
  have hgDiff : Differentiable ℂ g := fun z ↦ (hg' z).differentiableAt
  have hconst (z : ℂ) :
      HasDerivAt (fun w ↦ F w * Complex.exp (-g w)) 0 z := by
    have H := (hF z).hasDerivAt.mul ((hg' z).neg.cexp)
    have Hzero :
        deriv F z * Complex.exp (-g z) +
          F z * (Complex.exp (-g z) * -(deriv F z / F z)) = 0 := by
      field_simp [hne z]
      ring
    change HasDerivAt (fun w ↦ F w * Complex.exp (-g w))
      (deriv F z * Complex.exp (-g z) +
        F z * (Complex.exp (-g z) * -(deriv F z / F z))) z at H
    rw [Hzero] at H
    exact H
  have hfactor (z : ℂ) : F z = F 0 * Complex.exp (g z) := by
    have hz := is_const_of_deriv_eq_zero (fun w ↦ (hconst w).differentiableAt)
      (fun w ↦ (hconst w).deriv) z 0
    simp only [hg0, neg_zero, Complex.exp_zero, mul_one] at hz
    calc
      F z = (F z * Complex.exp (-g z)) * Complex.exp (g z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = F 0 * Complex.exp (g z) := by rw [hz]
  have hre (z : ℂ) : (g z).re = Real.log ‖F z‖ - Real.log ‖F 0‖ := by
    rw [hfactor z, norm_mul, Complex.norm_exp,
      Real.log_mul (norm_ne_zero_iff.mpr (hne 0)) (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hsecond (c : ℂ) : iteratedDeriv 2 g c = 0 := by
    let B : ℝ := ‖c‖ + 2
    let K : ℝ := C * (1 + B * Real.sqrt B) + |Real.log ‖F 0‖| + |(g c).re| + 1
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hK : 0 < K := by dsimp [K]; positivity
    let f' : ℂ → ℂ := fun z ↦ g (c + z) - g c
    have hf : Differentiable ℂ f' := (hgDiff.comp ((differentiable_const _).add differentiable_id)).sub
      (differentiable_const _)
    have hrewrite : iteratedDeriv 2 f' 0 = iteratedDeriv 2 g c := by
      have hfirst : deriv f' = fun z ↦ deriv g (c + z) := by
        funext z
        change deriv (fun w ↦ g (c + w) - g c) z = _
        rw [deriv_sub_const, deriv_comp_const_add]
      have second_forms (w : ℂ → ℂ) : iteratedDeriv 2 w = deriv (deriv w) := by
        change iteratedDeriv (1 + 1) w = _
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [second_forms f', second_forms g, hfirst, deriv_comp_const_add, add_zero]
    by_contra H
    have hnorm : 0 < ‖iteratedDeriv 2 g c‖ := norm_pos_iff.mpr H
    let r : ℝ := max 1 (4 * K / ‖iteratedDeriv 2 g c‖ + 1)
    have hr : 1 ≤ r := le_max_left _ _
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hcube : 1 ≤ r ^ 3 := one_le_pow₀ hr
    have hrr : 0 < r ^ 2 := pow_pos hr0 2
    have hpre : MapsTo f' (ball 0 (2 * r ^ 2)) {z | z.re ≤ K * r ^ 3} := by
      intro z hz
      have hz' : ‖z‖ ≤ 2 * r ^ 2 := (mem_ball_zero_iff.mp hz).le
      have hsum : ‖c + z‖ ≤ B * r ^ 2 := by
        calc
          ‖c + z‖ ≤ ‖c‖ + ‖z‖ := norm_add_le _ _
          _ ≤ ‖c‖ + 2 * r ^ 2 := by gcongr
          _ ≤ B * r ^ 2 := by
            dsimp [B]
            nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.mpr (one_le_pow₀ hr (n := 2)))]
      have hsqrt : Real.sqrt ‖c + z‖ ≤ Real.sqrt B * r := by
        calc
          Real.sqrt ‖c + z‖ ≤ Real.sqrt (B * r ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt B * r := by rw [Real.sqrt_mul hB, Real.sqrt_sq hr0.le]
      have hprod : ‖c + z‖ * Real.sqrt ‖c + z‖ ≤ B * Real.sqrt B * r ^ 3 := by
        calc
          _ ≤ (B * r ^ 2) * (Real.sqrt B * r) :=
            mul_le_mul hsum hsqrt (Real.sqrt_nonneg _) (by positivity)
          _ = _ := by ring
      have hmargin : 0 ≤ |Real.log ‖F 0‖| + |(g c).re| + 1 := by positivity
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hcube hprod) hC.le
      have h2 := mul_le_mul_of_nonneg_left hcube hmargin
      change (g (c + z)).re - (g c).re ≤ _
      rw [hre]
      dsimp [K]
      nlinarith [hbound (c + z), neg_le_abs (Real.log ‖F 0‖), neg_le_abs (g c).re]
    have hnormf : ∀ z ∈ sphere (0 : ℂ) (r ^ 2), ‖f' z‖ ≤ 2 * (K * r ^ 3) := by
      intro z hz
      have heq : ‖z‖ = r ^ 2 := by simpa [mem_sphere, dist_zero_right] using hz
      have hzball : z ∈ ball (0 : ℂ) (2 * r ^ 2) :=
        mem_ball_zero_iff.mpr (by rw [heq]; linarith)
      have h := Complex.borelCaratheodory_zero (by positivity : 0 < K * r ^ 3)
        hf.differentiableOn hpre (by positivity) hzball (by simp [f'])
      rw [heq] at h
      rw [show 2 * r ^ 2 - r ^ 2 = r ^ 2 by ring, mul_div_cancel_right₀ _ hrr.ne'] at h
      exact h
    have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      2 hrr hf.diffContOnCl hnormf
    rw [hrewrite] at hCauchy
    norm_num at hCauchy
    have hfinal : ‖iteratedDeriv 2 g c‖ * r ≤ 4 * K := by
      have hraw := (le_div_iff₀ (pow_pos hrr 2)).mp hCauchy
      apply (mul_le_mul_iff_right₀ (pow_pos hr0 3)).mp
      convert hraw using 1 <;> ring
    have hrlarge : 4 * K / ‖iteratedDeriv 2 g c‖ < r :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hlt := (div_lt_iff₀ hnorm).mp hrlarge
    nlinarith
  have hderivg (z : ℂ) : deriv g z = deriv g 0 :=
    is_const_of_deriv_eq_zero hgDiff.contDiff.differentiable_deriv_two
      (fun w ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hsecond w) z 0
  have hderivF (z : ℂ) : deriv F z = 0 := by
    have hgz := hderivg z
    rw [(hg' z).deriv, (hg' 0).deriv, hstationary, zero_div] at hgz
    exact (div_eq_zero_iff.mp hgz).resolve_right (hne z)
  obtain ⟨z, hz⟩ := hnonconst
  exact hz (is_const_of_deriv_eq_zero hF hderivF z 0)

private lemma completedHurwitzZetaOdd_quarter_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HurwitzZeta.completedHurwitzZetaOdd quarter s =
      ((4 : ℂ) ^ s / 2) * HurwitzZeta.completedSinZeta quarter s := by
  have h1 := HurwitzZeta.hasSum_int_completedHurwitzZetaOdd (1 / 4 : ℝ) hs
  have h2 := (HurwitzZeta.hasSum_nat_completedSinZeta (1 / 4 : ℝ) hs).mul_left ((4 : ℂ) ^ s / 2)
  let φ : ℤ → ℕ := fun n =>
    match n with
    | Int.ofNat k => 4 * k + 1
    | Int.negSucc k => 4 * k + 3
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    cases a with
    | ofNat k1 =>
      cases b with
      | ofNat k2 => dsimp [φ] at hab; congr 1; omega
      | negSucc k2 => dsimp [φ] at hab; omega
    | negSucc k1 =>
      cases b with
      | ofNat k2 => dsimp [φ] at hab; omega
      | negSucc k2 => dsimp [φ] at hab; congr 1; omega
  let g : ℕ → ℂ := fun m =>
    ((4 : ℂ) ^ s / 2) *
      (Gammaℝ (s + 1) * (Real.sin (2 * Real.pi * (1 / 4 : ℝ) * (m : ℝ)) : ℂ) / (m : ℂ) ^ s)
  have h2_pull : HasSum (g ∘ φ) (((4 : ℂ) ^ s / 2) * HurwitzZeta.completedSinZeta quarter s) := by
    refine (Function.Injective.hasSum_iff hφ_inj ?_).mpr h2
    intro m hm
    have hmod : m % 4 = 0 ∨ m % 4 = 2 := by
      have hlt : m % 4 < 4 := Nat.mod_lt m (by norm_num)
      by_contra h
      have h13 : m % 4 = 1 ∨ m % 4 = 3 := by omega
      rcases h13 with h1' | h3'
      · exact hm ⟨Int.ofNat (m / 4), by change 4 * (m / 4) + 1 = m; omega⟩
      · exact hm ⟨Int.negSucc (m / 4), by change 4 * (m / 4) + 3 = m; omega⟩
    have hchi : chi4 m = 0 := by
      rw [chi4_val]
      rcases hmod with h0 | h2'
      · simp [h0]
      · simp [h2']
    have hsin0 : (Real.sin (2 * Real.pi * (1 / 4 : ℝ) * (m : ℝ)) : ℂ) = 0 := by
      simpa [chi4] using hchi
    dsimp [g]
    rw [hsin0, mul_zero, zero_div, mul_zero]
  have hdiv_cpow : ∀ a : ℝ, 0 < a →
      (((a / 4 : ℝ) : ℂ) ^ s) = (a : ℂ) ^ s / (4 : ℂ) ^ s := by
    intro a ha
    have h4ne : (4 : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; norm_num at h
    rw [eq_div_iff h4ne]
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      ← Complex.mul_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ a / 4) (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; push_cast; ring
  have hcongr : ∀ n : ℤ,
      Gammaℝ (s + 1) * (SignType.sign ((n : ℝ) + 1 / 4) : ℂ) /
          ((|(n : ℝ) + 1 / 4| : ℝ) : ℂ) ^ s / 2 =
      (g ∘ φ) n := by
    intro n
    simp only [Function.comp_apply, g]
    cases n with
    | ofNat k =>
      have hpos : (0 : ℝ) < (k : ℝ) + 1 / 4 := by positivity
      have hsign : (SignType.sign ((k : ℝ) + 1 / 4) : ℂ) = 1 := by
        rw [sign_pos hpos]; simp
      have habs : |(k : ℝ) + 1 / 4| = ((4 * k + 1 : ℕ) : ℝ) / 4 := by
        rw [abs_of_pos hpos]; push_cast; ring
      have hsin1 : (Real.sin (2 * Real.pi * (1 / 4 : ℝ) * ((4 * k + 1 : ℕ) : ℝ)) : ℂ) = 1 := by
        have h := chi4_val (4 * k + 1)
        have hm : (4 * k + 1) % 4 = 1 := by omega
        simpa [chi4, hm] using h
      have hcpow : ((((4 * k + 1 : ℕ) : ℝ) / 4 : ℝ) : ℂ) ^ s =
          ((4 * k + 1 : ℕ) : ℂ) ^ s / (4 : ℂ) ^ s := by
        simpa using hdiv_cpow ((4 * k + 1 : ℕ) : ℝ) (by positivity)
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, φ, hsign, habs, hsin1, hcpow]
      rw [div_div_eq_mul_div]
      ring
    | negSucc k =>
      have hneg : ((Int.negSucc k : ℤ) : ℝ) + 1 / 4 = -(((4 * k + 3 : ℕ) : ℝ) / 4) := by
        simp only [Int.cast_negSucc]; push_cast; ring
      have hlt0 : ((Int.negSucc k : ℤ) : ℝ) + 1 / 4 < 0 := by
        rw [hneg]
        linarith [show (0 : ℝ) < ((4 * k + 3 : ℕ) : ℝ) / 4 by positivity]
      have hsign : (SignType.sign (((Int.negSucc k : ℤ) : ℝ) + 1 / 4) : ℂ) = -1 := by
        rw [sign_neg hlt0]; simp
      have habs : |((Int.negSucc k : ℤ) : ℝ) + 1 / 4| = ((4 * k + 3 : ℕ) : ℝ) / 4 := by
        rw [hneg, abs_neg, abs_of_pos (by positivity)]
      have hsinm1 : (Real.sin (2 * Real.pi * (1 / 4 : ℝ) * ((4 * k + 3 : ℕ) : ℝ)) : ℂ) = -1 := by
        have h := chi4_val (4 * k + 3)
        have hm : (4 * k + 3) % 4 = 3 := by omega
        simpa [chi4, hm] using h
      have hcpow : ((((4 * k + 3 : ℕ) : ℝ) / 4 : ℝ) : ℂ) ^ s =
          ((4 * k + 3 : ℕ) : ℂ) ^ s / (4 : ℂ) ^ s := by
        simpa using hdiv_cpow ((4 * k + 3 : ℕ) : ℝ) (by positivity)
      simp only [φ, hsign, habs, hsinm1, hcpow]
      rw [div_div_eq_mul_div]
      ring
  exact (h1.congr_fun (fun n => (hcongr n).symm)).unique h2_pull

private lemma completedHurwitzZetaOdd_quarter_eq (s : ℂ) :
    HurwitzZeta.completedHurwitzZetaOdd quarter s =
      ((4 : ℂ) ^ s / 2) * HurwitzZeta.completedSinZeta quarter s := by
  have h1 : Differentiable ℂ (HurwitzZeta.completedHurwitzZetaOdd quarter) :=
    HurwitzZeta.differentiable_completedHurwitzZetaOdd quarter
  have h2 : Differentiable ℂ (fun z : ℂ => ((4 : ℂ) ^ z / 2) * HurwitzZeta.completedSinZeta quarter z) :=
    (((differentiable_const _).cpow differentiable_id (fun _ => Or.inl (by norm_num))).div_const 2).mul
      (HurwitzZeta.differentiable_completedSinZeta quarter)
  have h_ev : HurwitzZeta.completedHurwitzZetaOdd quarter =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => ((4 : ℂ) ^ z / 2) * HurwitzZeta.completedSinZeta quarter z) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact completedHurwitzZetaOdd_quarter_eq_of_one_lt_re hz
  have hEq := (h1.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (h2.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (2 : ℂ)) h_ev
  exact hEq (mem_univ s)

private noncomputable def Cfun (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * HurwitzZeta.completedSinZeta quarter s

private noncomputable def Ffun (z : ℂ) : ℂ :=
  Cfun (1 / 2 + z)

private lemma Cfun_one_sub (s : ℂ) : Cfun (1 - s) = Cfun s := by
  simp only [Cfun]
  rw [HurwitzZeta.completedSinZeta_one_sub, completedHurwitzZetaOdd_quarter_eq]
  rw [← mul_assoc]
  congr 1
  have h4 : (4 : ℂ) ^ s = (2 : ℂ) ^ (2 * s) := by
    rw [show (4 : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) by norm_num,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) (by norm_num),
      ← Complex.cpow_add _ _ (by norm_num), two_mul]
    norm_cast
  rw [h4, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_one]
  have h2ne : (2 : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; norm_num at h
  have h2s : (2 : ℂ) ^ (2 * s) = (2 : ℂ) ^ s * (2 : ℂ) ^ s := by
    rw [two_mul, Complex.cpow_add _ _ (by norm_num)]
  rw [h2s]
  field_simp [h2ne]

private lemma Ffun_neg (z : ℂ) : Ffun (-z) = Ffun z := by
  simp only [Ffun]
  rw [show (1 / 2 : ℂ) + -z = 1 - (1 / 2 + z) by ring, Cfun_one_sub]

private lemma Ffun_diff : Differentiable ℂ Ffun := by
  have hC : Differentiable ℂ Cfun :=
    ((differentiable_const _).cpow differentiable_id (fun _ => Or.inl (by norm_num))).mul
      (HurwitzZeta.differentiable_completedSinZeta quarter)
  exact hC.comp ((differentiable_const _).add differentiable_id)

private lemma deriv_Ffun_zero : deriv Ffun 0 = 0 := by
  have h1 : HasDerivAt (fun z => Ffun (-z)) (deriv Ffun 0 * (-1)) 0 := by
    have h := (Ffun_diff (-0)).hasDerivAt
    have hcomp : HasDerivAt (Ffun ∘ Neg.neg) (deriv Ffun (-0) * (-1)) 0 :=
      HasDerivAt.comp (0 : ℂ) h (hasDerivAt_neg (0 : ℂ))
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun z => Ffun (-z)) (deriv Ffun 0) 0 := by
    have heq : (fun z => Ffun (-z)) = Ffun := funext Ffun_neg
    rw [heq]
    exact (Ffun_diff 0).hasDerivAt
  have hEq := h1.unique h2
  linear_combination -hEq / 2

private lemma sinZeta_quarter_three_le :
    (HurwitzZeta.sinZeta quarter 3).re ≤ 1 ∧ (HurwitzZeta.sinZeta quarter 3).im = 0 := by
  have hsum := HurwitzZeta.hasSum_nat_sinZeta (1 / 4 : ℝ) (show (1 : ℝ) < (3 : ℂ).re by norm_num)
  have hre : HasSum (fun n : ℕ => ((chi4 n).re) / (n : ℝ) ^ (3 : ℕ))
      (HurwitzZeta.sinZeta quarter 3).re := by
    have h := Complex.hasSum_re hsum
    refine h.congr_fun fun n => ?_
    have hcast : ((n : ℂ) ^ (3 : ℂ)) = (((n : ℝ) ^ (3 : ℕ) : ℝ) : ℂ) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_cast
    rw [hcast, Complex.div_ofReal_re]
    simp [chi4]
  have him : HasSum (fun _ : ℕ => (0 : ℝ)) (HurwitzZeta.sinZeta quarter 3).im := by
    have h := Complex.hasSum_im hsum
    refine h.congr_fun fun n => ?_
    have hcast : ((n : ℂ) ^ (3 : ℂ)) = (((n : ℝ) ^ (3 : ℕ) : ℝ) : ℂ) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_cast
    rw [hcast, Complex.div_ofReal_im, Complex.ofReal_im, zero_div]
  refine ⟨?_, him.unique hasSum_zero⟩
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (4 * N + 2), (chi4 n).re / (n : ℝ) ^ (3 : ℕ))
      atTop (𝓝 (HurwitzZeta.sinZeta quarter 3).re) :=
    hre.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun N : ℕ => (by omega : N ≤ 4 * N + 2)) tendsto_id)
  refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  induction N with
  | zero =>
    simp [Finset.sum_range_succ, chi4_val]
  | succ N ih =>
    have hstep : ∑ n ∈ Finset.range (4 * (N + 1) + 2), (chi4 n).re / (n : ℝ) ^ (3 : ℕ) =
        (∑ n ∈ Finset.range (4 * N + 2), (chi4 n).re / (n : ℝ) ^ (3 : ℕ)) +
        ((chi4 (4 * N + 2)).re / ((4 * N + 2 : ℕ) : ℝ) ^ (3 : ℕ) +
         (chi4 (4 * N + 3)).re / ((4 * N + 3 : ℕ) : ℝ) ^ (3 : ℕ) +
         (chi4 (4 * N + 4)).re / ((4 * N + 4 : ℕ) : ℝ) ^ (3 : ℕ) +
         (chi4 (4 * N + 5)).re / ((4 * N + 5 : ℕ) : ℝ) ^ (3 : ℕ)) := by
      rw [show 4 * (N + 1) + 2 = ((((4 * N + 2) + 1) + 1) + 1) + 1 by omega]
      simp only [Finset.sum_range_succ]
      ring
    rw [hstep]
    have h2 : (chi4 (4 * N + 2)).re = 0 := by rw [chi4_val]; simp [show (4 * N + 2) % 4 = 2 by omega]
    have h3 : (chi4 (4 * N + 3)).re = -1 := by rw [chi4_val]; simp [show (4 * N + 3) % 4 = 3 by omega]
    have h4 : (chi4 (4 * N + 4)).re = 0 := by rw [chi4_val]; simp [show (4 * N + 4) % 4 = 0 by omega]
    have h5 : (chi4 (4 * N + 5)).re = 1 := by rw [chi4_val]; simp [show (4 * N + 5) % 4 = 1 by omega]
    rw [h2, h3, h4, h5]
    simp only [zero_div, zero_add, add_zero, neg_div]
    have hle : (1 : ℝ) / ((4 * N + 5 : ℕ) : ℝ) ^ (3 : ℕ) ≤ 1 / ((4 * N + 3 : ℕ) : ℝ) ^ (3 : ℕ) := by
      gcongr; norm_num
    linarith

private lemma sinZeta_quarter_five_ge :
    (1 / 2 : ℝ) ≤ (HurwitzZeta.sinZeta quarter 5).re ∧ (HurwitzZeta.sinZeta quarter 5).im = 0 := by
  have hsum := HurwitzZeta.hasSum_nat_sinZeta (1 / 4 : ℝ) (show (1 : ℝ) < (5 : ℂ).re by norm_num)
  have hre : HasSum (fun n : ℕ => ((chi4 n).re) / (n : ℝ) ^ (5 : ℕ))
      (HurwitzZeta.sinZeta quarter 5).re := by
    have h := Complex.hasSum_re hsum
    refine h.congr_fun fun n => ?_
    have hcast : ((n : ℂ) ^ (5 : ℂ)) = (((n : ℝ) ^ (5 : ℕ) : ℝ) : ℂ) := by
      rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_cast
    rw [hcast, Complex.div_ofReal_re]
    simp [chi4]
  have him : HasSum (fun _ : ℕ => (0 : ℝ)) (HurwitzZeta.sinZeta quarter 5).im := by
    have h := Complex.hasSum_im hsum
    refine h.congr_fun fun n => ?_
    have hcast : ((n : ℂ) ^ (5 : ℂ)) = (((n : ℝ) ^ (5 : ℕ) : ℝ) : ℂ) := by
      rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_cast
    rw [hcast, Complex.div_ofReal_im, Complex.ofReal_im, zero_div]
  refine ⟨?_, him.unique hasSum_zero⟩
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (4 * (N + 1)), (chi4 n).re / (n : ℝ) ^ (5 : ℕ))
      atTop (𝓝 (HurwitzZeta.sinZeta quarter 5).re) :=
    hre.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun N : ℕ => (by omega : N ≤ 4 * (N + 1))) tendsto_id)
  refine ge_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  induction N with
  | zero =>
    simp [Finset.sum_range_succ, chi4_val]
    norm_num
  | succ N ih =>
    have hstep : ∑ n ∈ Finset.range (4 * (N + 1 + 1)), (chi4 n).re / (n : ℝ) ^ (5 : ℕ) =
        (∑ n ∈ Finset.range (4 * (N + 1)), (chi4 n).re / (n : ℝ) ^ (5 : ℕ)) +
        ((chi4 (4 * (N + 1))).re / ((4 * (N + 1) : ℕ) : ℝ) ^ (5 : ℕ) +
         (chi4 (4 * (N + 1) + 1)).re / ((4 * (N + 1) + 1 : ℕ) : ℝ) ^ (5 : ℕ) +
         (chi4 (4 * (N + 1) + 2)).re / ((4 * (N + 1) + 2 : ℕ) : ℝ) ^ (5 : ℕ) +
         (chi4 (4 * (N + 1) + 3)).re / ((4 * (N + 1) + 3 : ℕ) : ℝ) ^ (5 : ℕ)) := by
      rw [show 4 * (N + 1 + 1) = ((((4 * (N + 1)) + 1) + 1) + 1) + 1 by omega]
      simp only [Finset.sum_range_succ]
      ring
    rw [hstep]
    have h0 : (chi4 (4 * (N + 1))).re = 0 := by rw [chi4_val]; simp [show (4 * (N + 1)) % 4 = 0 by omega]
    have h1 : (chi4 (4 * (N + 1) + 1)).re = 1 := by rw [chi4_val]; simp [show (4 * (N + 1) + 1) % 4 = 1 by omega]
    have h2 : (chi4 (4 * (N + 1) + 2)).re = 0 := by rw [chi4_val]; simp [show (4 * (N + 1) + 2) % 4 = 2 by omega]
    have h3 : (chi4 (4 * (N + 1) + 3)).re = -1 := by rw [chi4_val]; simp [show (4 * (N + 1) + 3) % 4 = 3 by omega]
    rw [h0, h1, h2, h3]
    simp only [zero_div, zero_add, add_zero, neg_div]
    have hle : (1 : ℝ) / ((4 * (N + 1) + 3 : ℕ) : ℝ) ^ (5 : ℕ) ≤
        1 / ((4 * (N + 1) + 1 : ℕ) : ℝ) ^ (5 : ℕ) := by
      gcongr; norm_num
    linarith

private lemma Ffun_nonconst : ∃ z, Ffun z ≠ Ffun 0 := by
  have hC3_C5 : Cfun 3 ≠ Cfun 5 := by
    have hG4 : Gammaℝ (3 + 1 : ℂ) = (((Real.pi ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [show (3 + 1 : ℂ) = 4 by norm_num, Gammaℝ_def]
      rw [show -(4 : ℂ) / 2 = -((2 : ℕ) : ℂ) by norm_num,
        show (4 : ℂ) / 2 = ((1 : ℕ) : ℂ) + 1 by norm_num,
        Complex.Gamma_nat_eq_factorial, Complex.cpow_neg, Complex.cpow_natCast]
      push_cast; simp
    have hG6 : Gammaℝ (5 + 1 : ℂ) = ((2 * (Real.pi ^ 3)⁻¹ : ℝ) : ℂ) := by
      rw [show (5 + 1 : ℂ) = 6 by norm_num, Gammaℝ_def]
      rw [show -(6 : ℂ) / 2 = -((3 : ℕ) : ℂ) by norm_num,
        show (6 : ℂ) / 2 = ((2 : ℕ) : ℂ) + 1 by norm_num,
        Complex.Gamma_nat_eq_factorial, Complex.cpow_neg, Complex.cpow_natCast]
      push_cast; ring
    have hcomp : ∀ s : ℂ, 0 < (s + 1).re →
        HurwitzZeta.completedSinZeta quarter s = Gammaℝ (s + 1) * HurwitzZeta.sinZeta quarter s := by
      intro s hs
      rw [HurwitzZeta.sinZeta, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)]
    have hC3 : (Cfun 3).re = 8 / Real.pi ^ 2 * (HurwitzZeta.sinZeta quarter 3).re := by
      rw [Cfun, hcomp 3 (by norm_num), hG4]
      rw [show (2 : ℂ) ^ (3 : ℂ) = ((8 : ℝ) : ℂ) by
        rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num]
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hC5 : (Cfun 5).re = 64 / Real.pi ^ 3 * (HurwitzZeta.sinZeta quarter 5).re := by
      rw [Cfun, hcomp 5 (by norm_num), hG6]
      rw [show (2 : ℂ) ^ (5 : ℂ) = ((32 : ℝ) : ℂ) by
        rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num]
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h3le := sinZeta_quarter_three_le.1
    have h5ge := sinZeta_quarter_five_ge.1
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hlt : (Cfun 3).re < (Cfun 5).re := by
      rw [hC3, hC5]
      have h1 : 8 / Real.pi ^ 2 * (HurwitzZeta.sinZeta quarter 3).re ≤ 8 / Real.pi ^ 2 := by
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) (pow_pos hpi0 2)]
      have h2 : 32 / Real.pi ^ 3 ≤ 64 / Real.pi ^ 3 * (HurwitzZeta.sinZeta quarter 5).re := by
        have hhalf : 64 / Real.pi ^ 3 * (1 / 2) = 32 / Real.pi ^ 3 := by ring
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 64) (pow_pos hpi0 3), hhalf]
      have h3 : 8 / Real.pi ^ 2 < 32 / Real.pi ^ 3 := by
        rw [div_lt_div_iff₀ (pow_pos hpi0 2) (pow_pos hpi0 3)]
        nlinarith [sq_pos_of_pos hpi0]
      linarith
    intro heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  by_cases h : Ffun (5 / 2 : ℂ) = Ffun 0
  · refine ⟨(9 / 2 : ℂ), fun h' => hC3_C5 ?_⟩
    have h1 : Ffun (5 / 2 : ℂ) = Cfun 3 := by simp [Ffun]; congr 1; ring
    have h2 : Ffun (9 / 2 : ℂ) = Cfun 5 := by simp [Ffun]; congr 1; ring
    rw [← h1, ← h2, h, h']
  · exact ⟨(5 / 2 : ℂ), h⟩

private noncomputable def chi4Partial (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 N, chi4 k

private lemma chi4Partial_val (N : ℕ) :
    chi4Partial N = if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
  induction N with
  | zero => simp [chi4Partial]
  | succ N ih =>
    have hstep : chi4Partial (N + 1) = chi4Partial N + chi4 (N + 1) := by
      simp only [chi4Partial]
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
    rw [hstep, ih, chi4_val]
    have hlt : N % 4 < 4 := Nat.mod_lt N (by norm_num)
    interval_cases h : N % 4 <;>
      simp [show (N + 1) % 4 = (N % 4 + 1) % 4 by omega, h]

private lemma norm_chi4Partial_le (N : ℕ) : ‖chi4Partial N‖ ≤ 1 := by
  rw [chi4Partial_val]
  split_ifs <;> simp

private lemma norm_sinZeta_quarter_le {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖HurwitzZeta.sinZeta quarter s‖ ≤
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) * ‖s‖ := by
  let L_abel : ℂ → ℂ := fun w =>
    ∑' n : ℕ, chi4Partial (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))
  have hL_diff : DifferentiableOn ℂ L_abel {w : ℂ | 0 < w.re} := by
    intro w0 hw0
    have hr : 0 < w0.re / 2 := half_pos hw0
    let B := ball w0 (w0.re / 2)
    have hB_open : IsOpen B := isOpen_ball
    have hw0_B : w0 ∈ B := mem_ball_self hr
    let u : ℕ → ℝ := fun n => (‖w0‖ + w0.re / 2) * ((n + 1 : ℕ) : ℝ) ^ (-(w0.re / 2 + 1))
    have hu : Summable u :=
      (summable_nat_succ_rpow_neg (by linarith : 1 < w0.re / 2 + 1)).mul_left _
    have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ
        (fun w : ℂ => chi4Partial (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))) B := by
      intro n
      refine (differentiable_const _).differentiableOn.mul ?_
      refine ((differentiable_const _).cpow differentiable_id.neg
        (fun _ => Or.inl (by simp; positivity))).differentiableOn.sub ?_
      exact ((differentiable_const _).cpow differentiable_id.neg
        (fun _ => Or.inl (by simp; positivity))).differentiableOn
    have hterm_le : ∀ (n : ℕ) (w : ℂ), w ∈ B →
        ‖chi4Partial (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))‖ ≤ u n := by
      intro n w hw
      have hdist : ‖w - w0‖ < w0.re / 2 := by simpa [B, dist_eq_norm] using hw
      have hw_re : w0.re / 2 ≤ w.re := by
        have h1 : |w.re - w0.re| ≤ ‖w - w0‖ := by
          simpa using Complex.abs_re_le_norm (w - w0)
        linarith [(abs_le.mp h1).1]
      have hw_norm : ‖w‖ ≤ ‖w0‖ + w0.re / 2 := by
        have := norm_sub_norm_le w w0
        linarith
      calc ‖chi4Partial (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))‖
          = ‖chi4Partial (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)‖ :=
            norm_mul _ _
        _ ≤ 1 * (‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1)) := by
            gcongr
            · exact norm_chi4Partial_le _
            · exact norm_nat_cpow_neg_sub_le n (by linarith)
        _ ≤ (‖w0‖ + w0.re / 2) * ((n + 1 : ℕ) : ℝ) ^ (-(w0.re / 2 + 1)) := by
            rw [one_mul]
            exact mul_le_mul hw_norm
              (Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith))
              (by positivity) (by positivity)
    exact ((differentiableOn_tsum_of_summable_norm hu hterm_diff hB_open hterm_le).differentiableAt
      (hB_open.mem_nhds hw0_B)).differentiableWithinAt
  have hEq_gt : ∀ w : ℂ, 1 < w.re → HurwitzZeta.sinZeta quarter w = L_abel w := by
    intro w hw
    have hsum_sin : HasSum (fun n : ℕ => chi4 (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-w))
        (HurwitzZeta.sinZeta quarter w) := by
      have h := HurwitzZeta.hasSum_nat_sinZeta (1 / 4 : ℝ) hw
      have hshift := (hasSum_nat_add_iff' 1).mpr h
      simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, Real.sin_zero,
        Complex.ofReal_zero, zero_div, sub_zero] at hshift
      refine hshift.congr_fun fun n => ?_
      simp [chi4, cpow_neg, div_eq_mul_inv]
    have hsum_abel : Summable (fun n : ℕ =>
        chi4Partial (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1))
        ((summable_nat_succ_rpow_neg (by linarith : 1 < w.re + 1)).mul_left _ |>.congr fun n => by
          congr 2; ring) (fun n => ?_)
      rw [norm_mul]
      calc ‖chi4Partial (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)‖
          ≤ 1 * (‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1)) := by
            gcongr
            · exact norm_chi4Partial_le _
            · exact norm_nat_cpow_neg_sub_le n (by linarith)
        _ = ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) := one_mul _
    have hbdry : Tendsto (fun M : ℕ => chi4Partial M * ((M + 1 : ℕ) : ℂ) ^ (-w)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-w.re))
        (fun _ => norm_nonneg _) (fun M => ?_) ?_
      · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos M)]
        calc ‖chi4Partial M‖ * ((M + 1 : ℕ) : ℝ) ^ (-w).re
            ≤ 1 * ((M + 1 : ℕ) : ℝ) ^ (-w.re) := by
              rw [neg_re]; gcongr; exact norm_chi4Partial_le M
          _ = ((M + 1 : ℕ) : ℝ) ^ (-w.re) := one_mul _
      · have h1 := tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < w.re)
        exact h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hlim_rhs : Tendsto (fun M : ℕ =>
        chi4Partial M * ((M + 1 : ℕ) : ℂ) ^ (-w) +
        ∑ n ∈ Finset.range M,
          chi4Partial (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)))
        atTop (𝓝 (L_abel w)) := by
      simpa [L_abel] using hbdry.add hsum_abel.hasSum.tendsto_sum_nat
    have hlim_lhs : Tendsto (fun M : ℕ =>
        ∑ n ∈ Finset.range M, chi4 (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-w))
        atTop (𝓝 (HurwitzZeta.sinZeta quarter w)) := hsum_sin.tendsto_sum_nat
    have hcongr_M : ∀ M : ℕ,
        (∑ n ∈ Finset.range M, chi4 (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-w)) =
        chi4Partial M * ((M + 1 : ℕ) : ℂ) ^ (-w) +
        ∑ n ∈ Finset.range M,
          chi4Partial (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)) := fun M =>
      abel_summation_eq chi4 chi4Partial (fun n => (n : ℂ) ^ (-w))
        (by simp [chi4Partial])
        (fun n => by
          simp only [chi4Partial]
          rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp)]
          ring) M
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr (fun M => (hcongr_M M).symm))
  have hEq_pos : ∀ w : ℂ, 0 < w.re → HurwitzZeta.sinZeta quarter w = L_abel w := by
    let V : Set ℂ := {w : ℂ | 0 < w.re}
    have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hV_conn : IsPreconnected V := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
    have h_ev : HurwitzZeta.sinZeta quarter =ᶠ[𝓝 (2 : ℂ)] L_abel := by
      have hopen1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen1.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
      exact hEq_gt w hw
    have hEq := ((HurwitzZeta.differentiableAt_sinZeta quarter).differentiableOn.analyticOnNhd hV_open).eqOn_of_preconnected_of_eventuallyEq
      (hL_diff.analyticOnNhd hV_open) hV_conn (show (2 : ℂ) ∈ V by show (0 : ℝ) < (2 : ℂ).re; norm_num) h_ev
    intro w hw
    exact hEq hw
  rw [hEq_pos s (by linarith)]
  have hmaj : Summable (fun n : ℕ => ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_succ_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  have hle_term : ∀ n : ℕ,
      ‖chi4Partial (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
        ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro n
    rw [norm_mul]
    calc ‖chi4Partial (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
        ≤ 1 * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
          gcongr
          · exact norm_chi4Partial_le _
          · exact norm_nat_cpow_neg_sub_le n (by linarith)
      _ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith))
            (norm_nonneg s)
  calc ‖L_abel s‖
      ≤ ∑' n : ℕ, ‖chi4Partial (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term)
    _ ≤ ∑' n : ℕ, ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Summable.tsum_le_tsum hle_term (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term) hmaj
    _ = (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) * ‖s‖ := by
        rw [tsum_mul_left, mul_comm]

private lemma norm_Gamma_le_subquad {w : ℂ} (hw : (3 / 4 : ℝ) ≤ w.re) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma (3 / 4) + 2 * Real.exp ((2 * w.re) * Real.sqrt (2 * w.re)) := by
  have hw0 : 0 < w.re := by linarith
  rw [Complex.Gamma_eq_integral hw0, Complex.GammaIntegral]
  let u : ℝ := w.re
  let M : ℝ := Real.exp ((2 * u) * Real.sqrt (2 * u))
  have h1 : ‖∫ t : ℝ in Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (w - 1)‖ ≤
      ∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-t) * t ^ (u - 1) := by
    calc ‖∫ t : ℝ in Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (w - 1)‖
        ≤ ∫ t : ℝ in Ioi (0 : ℝ), ‖((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (w - 1)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-t) * t ^ (u - 1) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_cpow_eq_rpow_re_of_pos ht]
          simp [u]
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-t) * t ^ (u - 1) ≤
        Real.exp (-t) * t ^ ((3 / 4 : ℝ) - 1) + M * Real.exp (-(1 / 2 : ℝ) * t) := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases ht1 : t ≤ 1
    · have hle : t ^ (u - 1) ≤ t ^ ((3 / 4 : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      have hpos : 0 ≤ M * Real.exp (-(1 / 2 : ℝ) * t) := by positivity
      nlinarith [Real.exp_pos (-t)]
    · push Not at ht1
      have hle1 : t ^ (u - 1) ≤ t ^ u :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      let x : ℝ := t ^ ((1 / 3 : ℝ))
      have hx0 : 0 < x := Real.rpow_pos_of_pos ht0 _
      have hx3 : x ^ 3 = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        norm_num
      have hlog : Real.log t ≤ 3 * x := by
        rw [← hx3, Real.log_pow]
        have := Real.log_le_sub_one_of_pos hx0
        push_cast; linarith
      let a : ℝ := Real.sqrt (2 * u)
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have ha2 : a ^ 2 = 2 * u := Real.sq_sqrt (by linarith)
      have ha3 : a ^ 3 = (2 * u) * a := by rw [pow_succ', ha2]; ring
      have hpoly : 3 * u * x - x ^ 3 / 2 ≤ (2 * u) * a := by
        have hsq : 0 ≤ (x - a) ^ 2 * (x + 2 * a) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith [ha2, ha3]
      have hexp : Real.exp (-t) * t ^ u ≤ M * Real.exp (-(1 / 2 : ℝ) * t) := by
        rw [Real.rpow_def_of_pos ht0, ← Real.exp_add, show M = Real.exp ((2 * u) * a) from rfl,
          ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [hx3] at hpoly
        nlinarith [hw0]
      have hpos : 0 ≤ Real.exp (-t) * t ^ ((3 / 4 : ℝ) - 1) := by positivity
      nlinarith [Real.exp_pos (-t)]
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (u - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hw0
  have hint2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((3 / 4 : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num)
  have hint3 : IntegrableOn (fun t : ℝ => M * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul M
  have h2 : ∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-t) * t ^ (u - 1) ≤
      (∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((3 / 4 : ℝ) - 1)) +
      (∫ t : ℝ in Ioi (0 : ℝ), M * Real.exp (-(1 / 2 : ℝ) * t)) := by
    rw [← integral_add hint2 hint3]
    exact setIntegral_mono_on hint1 (hint2.add hint3) measurableSet_Ioi hpt
  have hG34 : ∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((3 / 4 : ℝ) - 1) = Real.Gamma (3 / 4) :=
    (Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 3 / 4)).symm
  have hExp : ∫ t : ℝ in Ioi (0 : ℝ), M * Real.exp (-(1 / 2 : ℝ) * t) = 2 * M := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]
    norm_num; ring
  linarith [h1, h2, hG34, hExp]

private lemma Ffun_subquadratic_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, Real.log ‖Ffun z‖ ≤ K * (1 + ‖z‖ * Real.sqrt ‖z‖) := by
  let C0 : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  have hC0_nonneg : 0 ≤ C0 := tsum_nonneg fun n => by positivity
  have hG34_nonneg : 0 ≤ Real.Gamma (3 / 4) :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).le
  let M0 : ℝ := (Real.Gamma (3 / 4) + 2) * (C0 + 1)
  have hM0 : 1 ≤ M0 := by
    dsimp [M0]
    nlinarith
  let K : ℝ := Real.log M0 + 20
  have hK : 0 < K := by
    have : 0 ≤ Real.log M0 := Real.log_nonneg hM0
    dsimp [K]; linarith
  refine ⟨K, hK, ?_⟩
  have hhalf : ∀ z : ℂ, 0 ≤ z.re → Real.log ‖Ffun z‖ ≤ K * (1 + ‖z‖ * Real.sqrt ‖z‖) := by
    intro z hz
    let s : ℂ := 1 / 2 + z
    have hs_re : (1 / 2 : ℝ) ≤ s.re := by simp [s]; linarith
    have hs_norm : ‖s‖ ≤ ‖z‖ + 1 := by
      calc ‖(1 / 2 : ℂ) + z‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 + ‖z‖ := by norm_num
        _ = ‖z‖ + 1 := add_comm _ _
    have hcomp : HurwitzZeta.completedSinZeta quarter s =
        Gammaℝ (s + 1) * HurwitzZeta.sinZeta quarter s := by
      rw [HurwitzZeta.sinZeta, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by simp [s]; linarith))]
    have hF_eq : Ffun z = (2 : ℂ) ^ s * ((Real.pi : ℂ) ^ (-(s + 1) / 2) *
        Complex.Gamma ((s + 1) / 2)) * HurwitzZeta.sinZeta quarter s := by
      simp only [Ffun, Cfun, s, hcomp, Gammaℝ_def]
      ring
    have h2_norm : ‖(2 : ℂ) ^ s‖ ≤ Real.exp (‖z‖ + 1) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hsre_le : s.re ≤ ‖z‖ + 1 := (Complex.re_le_norm s).trans hs_norm
      have hsre_pos : 0 ≤ s.re := by linarith
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hpi_norm : ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-(s + 1) / 2).re ≤ 0 := by simp [s]; linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) hre
    let u : ℝ := ((s + 1) / 2).re
    have hu_ge : (3 / 4 : ℝ) ≤ u := by simp [u, s]; linarith
    have hG_norm : ‖Complex.Gamma ((s + 1) / 2)‖ ≤
        (Real.Gamma (3 / 4) + 2) * Real.exp ((2 * u) * Real.sqrt (2 * u)) := by
      have h1 := norm_Gamma_le_subquad hu_ge
      have hexp1 : 1 ≤ Real.exp ((2 * u) * Real.sqrt (2 * u)) :=
        Real.one_le_exp (by positivity)
      nlinarith [hG34_nonneg]
    have hsin_norm : ‖HurwitzZeta.sinZeta quarter s‖ ≤ (C0 + 1) * Real.exp (‖z‖ + 1) := by
      have h1 := norm_sinZeta_quarter_le hs_re
      have h2 : ‖s‖ ≤ Real.exp (‖z‖ + 1) :=
        hs_norm.trans (by linarith [Real.add_one_le_exp (‖z‖ + 1)])
      nlinarith [norm_nonneg s, Real.exp_pos (‖z‖ + 1)]
    have hprod : ‖Ffun z‖ ≤ M0 * Real.exp (2 * (‖z‖ + 1) + (2 * u) * Real.sqrt (2 * u)) := by
      rw [hF_eq, norm_mul, norm_mul, norm_mul]
      calc ‖(2 : ℂ) ^ s‖ * (‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ * ‖Complex.Gamma ((s + 1) / 2)‖) *
            ‖HurwitzZeta.sinZeta quarter s‖
          ≤ Real.exp (‖z‖ + 1) * (1 * ((Real.Gamma (3 / 4) + 2) *
              Real.exp ((2 * u) * Real.sqrt (2 * u)))) * ((C0 + 1) * Real.exp (‖z‖ + 1)) := by
            gcongr
        _ = M0 * (Real.exp (‖z‖ + 1) * Real.exp (‖z‖ + 1) *
              Real.exp ((2 * u) * Real.sqrt (2 * u))) := by
            dsimp [M0]; ring
        _ = M0 * Real.exp (2 * (‖z‖ + 1) + (2 * u) * Real.sqrt (2 * u)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2; ring
    have hE_pos : 0 ≤ Real.log M0 + 2 * (‖z‖ + 1) + (2 * u) * Real.sqrt (2 * u) := by
      have : 0 ≤ Real.log M0 := Real.log_nonneg hM0
      positivity
    have hlog_le : Real.log ‖Ffun z‖ ≤ Real.log M0 + 2 * (‖z‖ + 1) + (2 * u) * Real.sqrt (2 * u) := by
      by_cases h0 : ‖Ffun z‖ = 0
      · rw [h0, Real.log_zero]; exact hE_pos
      · have hpos : 0 < ‖Ffun z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        calc Real.log ‖Ffun z‖
            ≤ Real.log (M0 * Real.exp (2 * (‖z‖ + 1) + (2 * u) * Real.sqrt (2 * u))) :=
              Real.log_le_log hpos hprod
          _ = Real.log M0 + (2 * (‖z‖ + 1) + (2 * u) * Real.sqrt (2 * u)) := by
              rw [Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp]
          _ = Real.log M0 + 2 * (‖z‖ + 1) + (2 * u) * Real.sqrt (2 * u) := by ring
    have hzn : ‖z‖ ≤ 1 + ‖z‖ * Real.sqrt ‖z‖ := by
      by_cases h1 : ‖z‖ ≤ 1
      · nlinarith [mul_nonneg (norm_nonneg z) (Real.sqrt_nonneg ‖z‖)]
      · push Not at h1
        have hsq : 1 ≤ Real.sqrt ‖z‖ := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1.le
        nlinarith [norm_nonneg z]
    have h2u_le : 2 * u ≤ ‖z‖ + 2 := by
      have hre : 2 * u = z.re + 3 / 2 := by simp [u, s]; ring
      have := Complex.re_le_norm z
      linarith
    have h2u_term : (2 * u) * Real.sqrt (2 * u) ≤ 8 + 4 * (‖z‖ * Real.sqrt ‖z‖) := by
      by_cases h2 : ‖z‖ ≤ 2
      · have hle4 : 2 * u ≤ 4 := by linarith
        have hsq : Real.sqrt (2 * u) ≤ 2 := by
          calc Real.sqrt (2 * u) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hle4
            _ = 2 := by norm_num
        have hnonneg : 0 ≤ ‖z‖ * Real.sqrt ‖z‖ := by positivity
        nlinarith [Real.sqrt_nonneg (2 * u)]
      · push Not at h2
        have hle2z : 2 * u ≤ 2 * ‖z‖ := by linarith
        have hsq : Real.sqrt (2 * u) ≤ 2 * Real.sqrt ‖z‖ := by
          calc Real.sqrt (2 * u) ≤ Real.sqrt (2 * ‖z‖) := Real.sqrt_le_sqrt hle2z
            _ = Real.sqrt 2 * Real.sqrt ‖z‖ := Real.sqrt_mul (by norm_num) _
            _ ≤ 2 * Real.sqrt ‖z‖ := by
                gcongr
                calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
                  _ = 2 := by norm_num
        have hprod2 : (2 * u) * Real.sqrt (2 * u) ≤ (2 * ‖z‖) * (2 * Real.sqrt ‖z‖) :=
          mul_le_mul hle2z hsq (Real.sqrt_nonneg _) (by positivity)
        linarith
    have hlogM0 : 0 ≤ Real.log M0 := Real.log_nonneg hM0
    have hzn_nonneg : 0 ≤ ‖z‖ * Real.sqrt ‖z‖ := by positivity
    dsimp [K]
    nlinarith
  intro z
  by_cases hz : 0 ≤ z.re
  · exact hhalf z hz
  · have hneg : 0 ≤ (-z).re := by simp; linarith
    have h := hhalf (-z) hneg
    simpa [Ffun_neg] using h

private lemma part2_exists_zero_sinZeta :
    ∃ ρ : ℂ, (1 / 2 : ℝ) ≤ ρ.re ∧ HurwitzZeta.sinZeta quarter ρ = 0 := by
  obtain ⟨z, hz⟩ := exists_zero_of_stationary_of_subquadratic_log_growth
    Ffun Ffun_diff deriv_Ffun_zero Ffun_nonconst Ffun_subquadratic_bound
  let w : ℂ := if 0 ≤ z.re then z else -z
  have hw_re : 0 ≤ w.re := by
    dsimp [w]; split_ifs with h
    · exact h
    · simp; linarith
  have hw_zero : Ffun w = 0 := by
    dsimp [w]; split_ifs
    · exact hz
    · rw [Ffun_neg]; exact hz
  refine ⟨1 / 2 + w, by simp; linarith, ?_⟩
  have hC0 : (2 : ℂ) ^ ((1 / 2 : ℂ) + w) * HurwitzZeta.completedSinZeta quarter (1 / 2 + w) = 0 :=
    hw_zero
  have h2ne : (2 : ℂ) ^ ((1 / 2 : ℂ) + w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; norm_num at h
  have hcomp0 : HurwitzZeta.completedSinZeta quarter (1 / 2 + w) = 0 :=
    (mul_eq_zero.mp hC0).resolve_left h2ne
  rw [HurwitzZeta.sinZeta, hcomp0, zero_div]

/-! ## Part 3: Abel summation and Euler-Maclaurin continuation -/

private lemma norm_a_le (n : ℕ) : ‖(a n : ℂ)‖ ≤ (n : ℝ) := by
  have hdef : (a n : ℂ) = ∑ m ∈ Finset.Icc 1 n, (f m : ℂ) := by
    simp [a, f, OMA.S_oeis_a401408.a]
  rw [hdef]
  calc ‖∑ m ∈ Finset.Icc 1 n, (f m : ℂ)‖
      ≤ ∑ m ∈ Finset.Icc 1 n, ‖(f m : ℂ)‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_congr rfl fun m _ => norm_f_cast m
    _ = ((Finset.Icc 1 n).card : ℝ) := by simp
    _ = (n : ℝ) := by rw [Nat.card_Icc]; simp

private noncomputable def emDiff (n : ℕ) (s : ℂ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (-(s + 1 / 2)) -
    (((n + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) - ((n + 2 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s)) / (s - 1 / 2)

private lemma norm_emDiff_le (n : ℕ) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    ‖emDiff n s‖ ≤ ‖s + 1 / 2‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 3 / 2) := by
  let x : ℝ := ((n + 1 : ℕ) : ℝ)
  have hx : 0 < x := by positivity
  have hs_ne : s - 1 / 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  let F : ℝ → ℂ := fun t => -((t : ℂ) ^ ((1 / 2 : ℂ) - s)) / (s - 1 / 2)
  have hF_deriv : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt F ((t : ℂ) ^ (-(s + 1 / 2))) t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : x ≤ x + 1)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ ((1 / 2 : ℂ) - s))
        (((1 / 2 : ℂ) - s) * (t : ℂ) ^ (((1 / 2 : ℂ) - s) - 1)) t := by
      have h := ((hasDerivAt_id (t : ℂ)).cpow_const (c := (1 / 2 : ℂ) - s)
        (Complex.ofReal_mem_slitPlane.mpr ht0)).comp_ofReal
      simpa using h
    have h2 : HasDerivAt F (-(((1 / 2 : ℂ) - s) * (t : ℂ) ^ (((1 / 2 : ℂ) - s) - 1)) / (s - 1 / 2)) t :=
      h1.neg.div_const (s - 1 / 2)
    have hsimp : -(((1 / 2 : ℂ) - s) * (t : ℂ) ^ (((1 / 2 : ℂ) - s) - 1)) / (s - 1 / 2) =
        (t : ℂ) ^ (-(s + 1 / 2)) := by
      have hexp : ((1 / 2 : ℂ) - s) - 1 = -(s + 1 / 2) := by ring
      rw [hexp]
      have hneg : -((1 / 2 : ℂ) - s) = s - 1 / 2 := by ring
      rw [← neg_mul, hneg, mul_div_cancel_left₀ _ hs_ne]
    rwa [hsimp] at h2
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1 / 2))) (Set.uIcc x (x + 1)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : x ≤ x + 1)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    exact ((Complex.continuousAt_ofReal_cpow_const t (-(s + 1 / 2))
      (Or.inr ht0.ne')).continuousWithinAt)
  have hint_ftc : ∫ t in x..(x + 1), (t : ℂ) ^ (-(s + 1 / 2)) = F (x + 1) - F x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable
  have hF_diff : F (x + 1) - F x =
      (((n + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) - ((n + 2 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s)) / (s - 1 / 2) := by
    have hx1 : (x : ℂ) = ((n + 1 : ℕ) : ℂ) := by simp [x]
    have hx2 : ((x + 1 : ℝ) : ℂ) = ((n + 2 : ℕ) : ℂ) := by dsimp [x]; push_cast; ring
    simp only [F, hx1, hx2]
    ring
  have hint_const : ∫ _t in x..(x + 1), ((n + 1 : ℕ) : ℂ) ^ (-(s + 1 / 2)) =
      ((n + 1 : ℕ) : ℂ) ^ (-(s + 1 / 2)) := by
    rw [intervalIntegral.integral_const]
    simp
  have hem_eq : emDiff n s =
      ∫ t in x..(x + 1), (((n + 1 : ℕ) : ℂ) ^ (-(s + 1 / 2)) - (t : ℂ) ^ (-(s + 1 / 2))) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable,
      hint_const, hint_ftc, hF_diff, emDiff]
  rw [hem_eq]
  have hbound_pt : ∀ t ∈ Set.uIoc x (x + 1),
      ‖((n + 1 : ℕ) : ℂ) ^ (-(s + 1 / 2)) - (t : ℂ) ^ (-(s + 1 / 2))‖ ≤
        ‖s + 1 / 2‖ * x ^ (-s.re - 3 / 2) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith : x ≤ x + 1)] at ht
    let g : ℝ → ℂ := fun u => (u : ℂ) ^ (-(s + 1 / 2))
    have hg_deriv : ∀ u ∈ Set.Icc x (x + 1),
        HasDerivWithinAt g (-(s + 1 / 2) * (u : ℂ) ^ (-(s + 1 / 2) - 1)) (Set.Icc x (x + 1)) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
      have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -(s + 1 / 2))
        (Complex.ofReal_mem_slitPlane.mpr hu0)).comp_ofReal
      have h' : HasDerivAt g (-(s + 1 / 2) * (u : ℂ) ^ (-(s + 1 / 2) - 1)) u := by
        simpa [g] using h
      exact h'.hasDerivWithinAt
    have hg_bound : ∀ u ∈ Set.Icc x (x + 1),
        ‖-(s + 1 / 2) * (u : ℂ) ^ (-(s + 1 / 2) - 1)‖ ≤ ‖s + 1 / 2‖ * x ^ (-s.re - 3 / 2) := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : (-(s + 1 / 2) - 1).re = -s.re - 3 / 2 := by simp; ring
      rw [hre]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx hu.1 (by linarith)) (norm_nonneg _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
      (convex_Icc x (x + 1)) (Set.left_mem_Icc.mpr (by linarith)) ⟨ht.1.le, ht.2⟩
    rw [norm_sub_rev] at hmvt
    have hnorm_le : ‖t - x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    have hx1 : (x : ℂ) = ((n + 1 : ℕ) : ℂ) := by simp [x]
    calc ‖((n + 1 : ℕ) : ℂ) ^ (-(s + 1 / 2)) - (t : ℂ) ^ (-(s + 1 / 2))‖
        = ‖g x - g t‖ := by simp [g, hx1]
      _ ≤ (‖s + 1 / 2‖ * x ^ (-s.re - 3 / 2)) * ‖t - x‖ := hmvt
      _ ≤ (‖s + 1 / 2‖ * x ^ (-s.re - 3 / 2)) * 1 :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = ‖s + 1 / 2‖ * x ^ (-s.re - 3 / 2) := mul_one _
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_pt
  simpa [x] using hint_le

private lemma tendsto_mul_tsum_rpow_neg_one :
    Tendsto (fun σ : ℝ => (σ - 1) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  have hofReal_lim : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hofReal_ne1 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hofReal_lim, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [Set.mem_Ioi.mp hσ]
  have hres : Tendsto (fun σ : ℝ => (((σ : ℂ) - 1) * riemannZeta (σ : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have h := (Complex.continuous_re.tendsto (1 : ℂ)).comp (riemannZeta_residue_one.comp hofReal_ne1)
    rw [Complex.one_re] at h
    exact h
  refine hres.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ1 : (1 : ℝ) < σ := Set.mem_Ioi.mp hσ
  have hσ_ne : (σ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ ≠ 0)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    have hsum : Summable (fun m : ℕ => 1 / (m : ℂ) ^ (σ : ℂ)) := by
      have h1 := LSeriesSummable_one_iff.mpr (show (1 : ℝ) < (σ : ℂ).re by simpa using hσ1)
      refine h1.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term, hσ_ne]
      · simp [LSeries.term_of_ne_zero hn]
    have hhas : HasSum (fun m : ℕ => 1 / (m : ℂ) ^ (σ : ℂ)) (riemannZeta (σ : ℂ)) := by
      rw [zeta_eq_tsum_one_div_nat_cpow (show (1 : ℝ) < (σ : ℂ).re by simpa using hσ1)]
      exact hsum.hasSum
    have hshift := (hasSum_nat_add_iff' 1).mpr hhas
    simp only [Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow hσ_ne, div_zero,
      sub_zero] at hshift
    have hre := Complex.hasSum_re hshift
    have hcongr : ∀ n : ℕ, (1 / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ)).re = ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
      intro n
      have hcast : ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ) = ((((n + 1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (by positivity)]
      rw [hcast, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, Real.rpow_neg (by positivity)]
    exact (hre.congr_fun fun n => (hcongr n).symm).tsum_eq.symm
  rw [show ((σ : ℂ) - 1) = (((σ - 1 : ℝ) : ℂ)) by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hzeta_re]

private lemma part3_abel_continuation (c : ℂ)
    (hlim : Tendsto
      (fun N : ℕ => (((1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / Real.sqrt n : ℝ) : ℂ))
      atTop (𝓝 c)) :
    ∃ (G H : ℂ → ℂ),
      DifferentiableOn ℂ G {s : ℂ | 1 < s.re} ∧
      (∀ t : ℝ, Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * G ((σ : ℂ) + (t : ℂ) * I))
        (𝓝[>] (1 : ℝ)) (𝓝 0)) ∧
      DifferentiableOn ℂ H {s : ℂ | (3 / 4 : ℝ) < s.re} ∧
      (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        G s + c * riemannZeta s - H s =
          LSeries (fun n => (f n : ℂ)) (s - 1 / 2) / (s - 1 / 2)) := by
  let u_seq : ℕ → ℂ := fun n => ((((a n : ℝ) / Real.sqrt n : ℝ) : ℂ) - c)
  let U_seq : ℕ → ℂ := fun N => ∑ n ∈ Finset.Icc 1 N, u_seq n
  have hU_zero : U_seq 0 = 0 := by simp [U_seq]
  have hU_succ : ∀ n : ℕ, U_seq (n + 1) = U_seq n + u_seq (n + 1) := by
    intro n
    simp only [U_seq]
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    ring
  have hU_div : Tendsto (fun N : ℕ => U_seq N / (N : ℂ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ =>
        (((1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / Real.sqrt n : ℝ) : ℂ) - c)
        atTop (𝓝 0) := by
      simpa using hlim.sub (tendsto_const_nhds (x := c))
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [U_seq, u_seq, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_natCast]
    field_simp [hN0]
  have hU_small : ∀ ε : ℝ, 0 < ε →
      ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ‖U_seq (n + 1)‖ ≤ ε * ((n + 1 : ℕ) : ℝ) := by
    intro ε hε
    have hnorm : Tendsto (fun N : ℕ => ‖U_seq N / (N : ℂ)‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hU_div
    have hev := (Metric.tendsto_atTop.mp hnorm) ε hε
    obtain ⟨N0, hN0⟩ := hev
    refine ⟨N0, fun n hn => ?_⟩
    have h1 := hN0 (n + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_div, Complex.norm_natCast] at h1
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact ((div_lt_iff₀ hpos).mp h1).le
  obtain ⟨N1, hN1⟩ := hU_small 1 one_pos
  let M_U : ℝ := max 1 (∑ k ∈ Finset.range N1, ‖U_seq (k + 1)‖)
  have hM_U_pos : 0 < M_U := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hU_bound : ∀ n : ℕ, ‖U_seq (n + 1)‖ ≤ M_U * ((n + 1 : ℕ) : ℝ) := by
    intro n
    by_cases hn : N1 ≤ n
    · calc ‖U_seq (n + 1)‖ ≤ 1 * ((n + 1 : ℕ) : ℝ) := hN1 n hn
        _ ≤ M_U * ((n + 1 : ℕ) : ℝ) := by gcongr; exact le_max_left _ _
    · push Not at hn
      have hle_sum : ‖U_seq (n + 1)‖ ≤ ∑ k ∈ Finset.range N1, ‖U_seq (k + 1)‖ :=
        Finset.single_le_sum (f := fun k => ‖U_seq (k + 1)‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.mpr hn)
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      calc ‖U_seq (n + 1)‖ ≤ ∑ k ∈ Finset.range N1, ‖U_seq (k + 1)‖ := hle_sum
        _ ≤ M_U := le_max_right _ _
        _ ≤ M_U * ((n + 1 : ℕ) : ℝ) := by nlinarith
  let G : ℂ → ℂ := fun s =>
    ∑' n : ℕ, U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))
  let H : ℂ → ℂ := fun s => ∑' n : ℕ, (a (n + 1) : ℂ) * emDiff n s
  have hG_term_bound : ∀ (n : ℕ) {w : ℂ}, 0 ≤ w.re →
      ‖U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))‖ ≤
        M_U * ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re) := by
    intro n w hw
    rw [norm_mul]
    calc ‖U_seq (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)‖
        ≤ (M_U * ((n + 1 : ℕ) : ℝ)) * (‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1)) := by
          gcongr
          · exact hU_bound n
          · exact norm_nat_cpow_neg_sub_le n hw
      _ = M_U * ‖w‖ * (((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1)) := by
          rw [Real.rpow_one]; ring
      _ = M_U * ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
          congr 2; ring
  have hG_summable : ∀ {w : ℂ}, 1 < w.re →
      Summable (fun n : ℕ => U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))) := by
    intro w hw
    exact Summable.of_norm_bounded
      (g := fun n : ℕ => M_U * ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re))
      ((summable_nat_succ_rpow_neg hw).mul_left _) (fun n => hG_term_bound n (by linarith))
  refine ⟨G, H, ?_, ?_, ?_, ?_⟩
  · -- Goal 1: DifferentiableOn ℂ G {s | 1 < s.re}
    intro w0 hw0
    have hw0_gt : (1 : ℝ) < w0.re := hw0
    let r : ℝ := (w0.re - 1) / 2
    have hr_eq : r = (w0.re - 1) / 2 := rfl
    have hr : 0 < r := by linarith
    let B := ball w0 r
    have hB_open : IsOpen B := isOpen_ball
    let u : ℕ → ℝ := fun n => M_U * (‖w0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(1 + r))
    have hu : Summable u :=
      (summable_nat_succ_rpow_neg (by linarith : 1 < 1 + r)).mul_left _
    have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ
        (fun w : ℂ => U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))) B := by
      intro n
      refine (differentiable_const _).differentiableOn.mul ?_
      refine ((differentiable_const _).cpow differentiable_id.neg
        (fun _ => Or.inl (by simp; positivity))).differentiableOn.sub ?_
      exact ((differentiable_const _).cpow differentiable_id.neg
        (fun _ => Or.inl (by simp; positivity))).differentiableOn
    have hterm_le : ∀ (n : ℕ) (w : ℂ), w ∈ B →
        ‖U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))‖ ≤ u n := by
      intro n w hw
      have hdist : ‖w - w0‖ < r := by simpa [B, dist_eq_norm] using hw
      have hw_re : 1 + r ≤ w.re := by
        have h1 : |w.re - w0.re| ≤ ‖w - w0‖ := by simpa using Complex.abs_re_le_norm (w - w0)
        linarith [(abs_le.mp h1).1]
      have hw_norm : ‖w‖ ≤ ‖w0‖ + r := by
        have := norm_sub_norm_le w w0
        linarith
      calc ‖U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))‖
          ≤ M_U * ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re) := hG_term_bound n (by linarith)
        _ ≤ M_U * (‖w0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(1 + r)) := by
            have h1 : M_U * ‖w‖ ≤ M_U * (‖w0‖ + r) := mul_le_mul_of_nonneg_left hw_norm hM_U_pos.le
            have h2 : ((n + 1 : ℕ) : ℝ) ^ (-w.re) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 + r)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact ((differentiableOn_tsum_of_summable_norm hu hterm_diff hB_open hterm_le).differentiableAt
      (hB_open.mem_nhds (mem_ball_self hr))).differentiableWithinAt
  · -- Goal 2: Boundary limit (σ - 1) * G (σ + t * I) -> 0 as σ -> 1+
    intro t
    rw [Metric.tendsto_nhds]
    intro ε hε
    let Ct : ℝ := 2 + |t|
    have hCt : 0 < Ct := by dsimp [Ct]; positivity
    let η : ℝ := ε / (4 * Ct)
    have hη : 0 < η := by positivity
    obtain ⟨N0, hN0⟩ := hU_small η hη
    let K_head : ℝ := (N0 : ℝ) * (M_U * Ct) + 1
    have hK_head : 0 < K_head := by dsimp [K_head]; positivity
    have h_ev_gt : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), 1 < σ := self_mem_nhdsWithin
    have h_ev_lt2 : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), σ < 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    have h_ev_small : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), σ - 1 < ε / (2 * K_head) := by
      have h1 : (1 : ℝ) < 1 + ε / (2 * K_head) := by linarith [div_pos hε (by linarith : 0 < 2 * K_head)]
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with σ hσ
      linarith [Set.mem_Iio.mp hσ]
    have h_ev_zeta : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
        (σ - 1) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) < 2 :=
      tendsto_mul_tsum_rpow_neg_one.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [h_ev_gt, h_ev_lt2, h_ev_small, h_ev_zeta] with σ hσ1 hσ2 hσ_small hσ_zeta
    rw [dist_zero_right]
    let w : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hw_re : w.re = σ := by simp [w]
    have hw_norm : ‖w‖ ≤ Ct := by
      calc ‖(σ : ℂ) + (t : ℂ) * I‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = |σ| + |t| := by simp [Complex.norm_real]
        _ ≤ 2 + |t| := by rw [abs_of_pos (by linarith)]; linarith
    have hsum_w := hG_summable (w := w) (by linarith)
    have hsplit : G w =
        (∑ n ∈ Finset.range N0, U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))) +
        (∑' n : ℕ, U_seq (n + N0 + 1) * (((n + N0 + 1 : ℕ) : ℂ) ^ (-w) - ((n + N0 + 2 : ℕ) : ℂ) ^ (-w))) := by
      have h := (hsum_w.sum_add_tsum_nat_add N0).symm
      simpa [G, Nat.add_assoc] using h
    have hhead : ‖∑ n ∈ Finset.range N0,
        U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))‖ ≤ K_head := by
      calc ‖∑ n ∈ Finset.range N0,
              U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))‖
          ≤ ∑ n ∈ Finset.range N0,
              ‖U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range N0, (M_U * Ct) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have h1 := hG_term_bound n (w := w) (by linarith)
            have h2 : ((n + 1 : ℕ) : ℝ) ^ (-w.re) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by norm_cast; omega) (by linarith)
            have h3 : M_U * ‖w‖ ≤ M_U * Ct := mul_le_mul_of_nonneg_left hw_norm hM_U_pos.le
            calc ‖U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))‖
                ≤ M_U * ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re) := h1
              _ ≤ (M_U * Ct) * 1 := mul_le_mul h3 h2 (by positivity) (by positivity)
              _ = M_U * Ct := mul_one _
        _ = (N0 : ℝ) * (M_U * Ct) := by simp
        _ ≤ K_head := by dsimp [K_head]; linarith
    have htail_term : ∀ n : ℕ,
        ‖U_seq (n + N0 + 1) * (((n + N0 + 1 : ℕ) : ℂ) ^ (-w) - ((n + N0 + 2 : ℕ) : ℂ) ^ (-w))‖ ≤
          (η * Ct) * ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
      intro n
      rw [norm_mul]
      have hU_n : ‖U_seq (n + N0 + 1)‖ ≤ η * ((n + N0 + 1 : ℕ) : ℝ) := hN0 (n + N0) (by omega)
      have hdiff_n := norm_nat_cpow_neg_sub_le (n + N0) (s := w) (by linarith)
      have hpow_le : ((n + N0 + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by norm_cast; omega) (by linarith)
      calc ‖U_seq (n + N0 + 1)‖ * ‖((n + N0 + 1 : ℕ) : ℂ) ^ (-w) - ((n + N0 + 2 : ℕ) : ℂ) ^ (-w)‖
          ≤ (η * ((n + N0 + 1 : ℕ) : ℝ)) * (‖w‖ * ((n + N0 + 1 : ℕ) : ℝ) ^ (-w.re - 1)) := by
            gcongr
        _ = (η * ‖w‖) * (((n + N0 + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((n + N0 + 1 : ℕ) : ℝ) ^ (-σ - 1)) := by
            rw [Real.rpow_one, hw_re]; ring
        _ = (η * ‖w‖) * ((n + N0 + 1 : ℕ) : ℝ) ^ (-σ) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((n + N0 + 1 : ℕ) : ℝ))]
            congr 2; ring
        _ ≤ (η * Ct) * ((n + 1 : ℕ) : ℝ) ^ (-σ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_norm hη.le) hpow_le (by positivity) (by positivity)
    have hmaj_tail : Summable (fun n : ℕ => (η * Ct) * ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
      (summable_nat_succ_rpow_neg hσ1).mul_left _
    have htail : ‖∑' n : ℕ,
        U_seq (n + N0 + 1) * (((n + N0 + 1 : ℕ) : ℂ) ^ (-w) - ((n + N0 + 2 : ℕ) : ℂ) ^ (-w))‖ ≤
        (η * Ct) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
      calc _ ≤ ∑' n : ℕ, ‖U_seq (n + N0 + 1) *
              (((n + N0 + 1 : ℕ) : ℂ) ^ (-w) - ((n + N0 + 2 : ℕ) : ℂ) ^ (-w))‖ :=
            norm_tsum_le_tsum_norm (hmaj_tail.of_nonneg_of_le (fun _ => norm_nonneg _) htail_term)
        _ ≤ ∑' n : ℕ, (η * Ct) * ((n + 1 : ℕ) : ℝ) ^ (-σ) :=
            Summable.tsum_le_tsum htail_term
              (hmaj_tail.of_nonneg_of_le (fun _ => norm_nonneg _) htail_term) hmaj_tail
        _ = (η * Ct) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := tsum_mul_left
    have hG_norm : ‖G w‖ ≤ K_head + (η * Ct) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hhead htail)
    have hσ_norm : ‖((σ : ℂ) - 1)‖ = σ - 1 := by
      rw [show ((σ : ℂ) - 1) = (((σ - 1 : ℝ) : ℂ)) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [norm_mul, hσ_norm]
    have h1 : (σ - 1) * K_head < ε / 2 := by
      have := (lt_div_iff₀ (by linarith : 0 < 2 * K_head)).mp hσ_small
      linarith
    have h2 : (σ - 1) * ((η * Ct) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤ ε / 2 := by
      have hηCt : η * Ct = ε / 4 := by dsimp [η]; field_simp [hCt.ne']
      rw [show (σ - 1) * ((η * Ct) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ)) =
        (η * Ct) * ((σ - 1) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ)) by ring, hηCt]
      nlinarith
    have h3 : (σ - 1) * ‖G w‖ ≤ (σ - 1) * K_head +
        (σ - 1) * ((η * Ct) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
      nlinarith [hG_norm]
    linarith
  · -- Goal 3: DifferentiableOn ℂ H {s | 3 / 4 < s.re}
    intro w0 hw0
    have hw0_gt : (3 / 4 : ℝ) < w0.re := hw0
    let r : ℝ := (w0.re - 3 / 4) / 2
    have hr_eq : r = (w0.re - 3 / 4) / 2 := rfl
    have hr : 0 < r := by linarith
    let B := ball w0 r
    have hB_open : IsOpen B := isOpen_ball
    let u : ℕ → ℝ := fun n => (‖w0 + 1 / 2‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 + r))
    have hu : Summable u :=
      (summable_nat_succ_rpow_neg (by linarith : 1 < 5 / 4 + r)).mul_left _
    have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun w : ℂ => (a (n + 1) : ℂ) * emDiff n w) B := by
      intro n w hw
      have hdist : ‖w - w0‖ < r := by simpa [B, dist_eq_norm] using hw
      have hw_re : 3 / 4 + r ≤ w.re := by
        have h1 : |w.re - w0.re| ≤ ‖w - w0‖ := by simpa using Complex.abs_re_le_norm (w - w0)
        linarith [(abs_le.mp h1).1]
      have hw_ne : w - 1 / 2 ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hd1 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-(z + 1 / 2))) w :=
        (differentiableAt_const _).cpow (differentiableAt_id.add (differentiableAt_const _)).neg
          (Or.inl (by simp; positivity))
      have hd2 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - z)) w :=
        (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
          (Or.inl (by simp; positivity))
      have hd3 : DifferentiableAt ℂ (fun z : ℂ => ((n + 2 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - z)) w :=
        (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
          (Or.inl (by simp; positivity))
      have hd_em : DifferentiableAt ℂ (emDiff n) w :=
        hd1.sub ((hd2.sub hd3).div (differentiableAt_id.sub (differentiableAt_const _)) hw_ne)
      exact ((differentiableAt_const _).mul hd_em).differentiableWithinAt
    have hterm_le : ∀ (n : ℕ) (w : ℂ), w ∈ B →
        ‖(a (n + 1) : ℂ) * emDiff n w‖ ≤ u n := by
      intro n w hw
      have hdist : ‖w - w0‖ < r := by simpa [B, dist_eq_norm] using hw
      have hw_re : 3 / 4 + r ≤ w.re := by
        have h1 : |w.re - w0.re| ≤ ‖w - w0‖ := by simpa using Complex.abs_re_le_norm (w - w0)
        linarith [(abs_le.mp h1).1]
      have hw_norm : ‖w + 1 / 2‖ ≤ ‖w0 + 1 / 2‖ + r := by
        have h1 : (w + 1 / 2) - (w0 + 1 / 2) = w - w0 := by ring
        have h2 := norm_sub_norm_le (w + 1 / 2) (w0 + 1 / 2)
        rw [h1] at h2
        linarith
      rw [norm_mul]
      calc ‖(a (n + 1) : ℂ)‖ * ‖emDiff n w‖
          ≤ ((n + 1 : ℕ) : ℝ) * (‖w + 1 / 2‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 3 / 2)) := by
            gcongr
            · exact norm_a_le (n + 1)
            · exact norm_emDiff_le n (by linarith)
        _ = ‖w + 1 / 2‖ * (((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 3 / 2)) := by
            rw [Real.rpow_one]; ring
        _ = ‖w + 1 / 2‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1 / 2) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
            congr 2; ring
        _ ≤ (‖w0 + 1 / 2‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 + r)) :=
            mul_le_mul hw_norm
              (Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith))
              (by positivity) (by positivity)
    exact ((differentiableOn_tsum_of_summable_norm hu hterm_diff hB_open hterm_le).differentiableAt
      (hB_open.mem_nhds (mem_ball_self hr))).differentiableWithinAt
  · -- Goal 4: Identity G s + c * riemannZeta s - H s = LSeries f (s - 1/2) / (s - 1/2) for 3/2 < Re s
    intro s hs
    have hs1 : (1 : ℝ) < s.re := by linarith
    have hs_ne : s ≠ 0 := by intro h; subst h; simp at hs; linarith
    have hs_half_ne : s - 1 / 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    -- Series A: a(n+1) * (n+1)^(-(s+1/2))
    let termA : ℕ → ℂ := fun n => (a (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(s + 1 / 2))
    have hsumA : Summable termA := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1 / 2)))
        (summable_nat_succ_rpow_neg (by linarith : 1 < s.re - 1 / 2)) (fun n => ?_)
      simp only [termA, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
      have hre : (-(s + 1 / 2)).re = -s.re - 1 / 2 := by simp; ring
      rw [hre]
      calc ‖(a (n + 1) : ℂ)‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1 / 2)
          ≤ ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1 / 2) := by
            rw [Real.rpow_one]; gcongr; exact norm_a_le (n + 1)
        _ = ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1 / 2)) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
            congr 1; ring
    -- Series B: a(n+1) * ((n+1)^(1/2-s) - (n+2)^(1/2-s)) / (s - 1/2)
    let termB : ℕ → ℂ := fun n =>
      (a (n + 1) : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) -
        ((n + 2 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s)) / (s - 1 / 2))
    have hsumB : Summable termB := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1 / 2)))
        (summable_nat_succ_rpow_neg (by linarith : 1 < s.re - 1 / 2)) (fun n => ?_)
      simp only [termB, norm_mul, norm_div]
      have hdiff := norm_nat_cpow_neg_sub_le n (s := s - 1 / 2) (by simp; linarith)
      have hneg_eq : -(s - 1 / 2) = (1 / 2 : ℂ) - s := by ring
      rw [hneg_eq] at hdiff
      have hre : -(s - 1 / 2).re - 1 = -s.re - 1 / 2 := by simp; ring
      rw [hre] at hdiff
      have hdiv_le : ‖((n + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) - ((n + 2 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s)‖ /
          ‖s - 1 / 2‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1 / 2) := by
        rw [div_le_iff₀ (norm_pos_iff.mpr hs_half_ne)]
        linarith
      calc ‖(a (n + 1) : ℂ)‖ *
            (‖((n + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) - ((n + 2 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s)‖ /
              ‖s - 1 / 2‖)
          ≤ ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1 / 2) := by
            rw [Real.rpow_one]
            exact mul_le_mul (norm_a_le (n + 1)) hdiv_le (by positivity) (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1 / 2)) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
            congr 1; ring
    -- H s = (∑' n, termA n) - (∑' n, termB n)
    have hH_split : H s = (∑' n : ℕ, termA n) - (∑' n : ℕ, termB n) := by
      rw [← hsumA.tsum_sub hsumB]
      refine tsum_congr fun n => ?_
      simp only [termA, termB, emDiff]
      ring
    -- Identity A: G s + c * riemannZeta s = ∑' n, termA n
    have hIdA : G s + c * riemannZeta s = ∑' n : ℕ, termA n := by
      have hzeta_sum : HasSum (fun n : ℕ => c * ((n + 1 : ℕ) : ℂ) ^ (-s)) (c * riemannZeta s) := by
        have hsum1 : Summable (fun m : ℕ => 1 / (m : ℂ) ^ s) := by
          have h1 := LSeriesSummable_one_iff.mpr hs1
          refine h1.congr fun n => ?_
          by_cases hn : n = 0
          · subst hn; simp [LSeries.term, hs_ne]
          · simp [LSeries.term_of_ne_zero hn]
        have hhas : HasSum (fun m : ℕ => 1 / (m : ℂ) ^ s) (riemannZeta s) := by
          rw [zeta_eq_tsum_one_div_nat_cpow hs1]; exact hsum1.hasSum
        have hshift := (hasSum_nat_add_iff' 1).mpr hhas
        simp only [Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow hs_ne, div_zero,
          sub_zero] at hshift
        refine (hshift.mul_left c).congr_fun fun n => ?_
        simp [cpow_neg, one_div]
      have hterm_u : ∀ n : ℕ, u_seq (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) =
          termA n - c * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
        intro n
        simp only [u_seq, termA, sub_mul]
        congr 1
        have hx0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hxne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hsqrt : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) ^ (1 / 2 : ℂ) := by
          rw [Real.sqrt_eq_rpow, ← Complex.ofReal_natCast,
            Complex.ofReal_cpow hx0.le, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
        rw [Complex.ofReal_div, Complex.ofReal_intCast, hsqrt, div_eq_mul_inv,
          ← Complex.cpow_neg, mul_assoc, ← Complex.cpow_add _ _ hxne]
        congr 2; ring
      have hlhs_lim : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, u_seq (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s))
          atTop (𝓝 ((∑' n : ℕ, termA n) - c * riemannZeta s)) := by
        have h := (hsumA.hasSum.sub hzeta_sum).tendsto_sum_nat
        refine h.congr fun M => Finset.sum_congr rfl fun n _ => (hterm_u n).symm
      have hbdry : Tendsto (fun M : ℕ => U_seq M * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun M : ℕ => M_U * ((M + 1 : ℕ) : ℝ) ^ (1 - s.re))
          (fun _ => norm_nonneg _) (fun M => ?_) ?_
        · cases M with
          | zero => simp [hU_zero]; positivity
          | succ M =>
            rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _), neg_re]
            have hle : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 + 1 : ℕ) : ℝ) := by norm_cast; omega
            calc ‖U_seq (M + 1)‖ * ((M + 1 + 1 : ℕ) : ℝ) ^ (-s.re)
                ≤ (M_U * ((M + 1 + 1 : ℕ) : ℝ)) * ((M + 1 + 1 : ℕ) : ℝ) ^ (-s.re) := by
                  have hUle : ‖U_seq (M + 1)‖ ≤ M_U * ((M + 1 + 1 : ℕ) : ℝ) :=
                    (hU_bound M).trans (mul_le_mul_of_nonneg_left hle hM_U_pos.le)
                  exact mul_le_mul_of_nonneg_right hUle
                    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ((M + 1 + 1 : ℕ) : ℝ)) (-s.re)).le
              _ = M_U * (((M + 1 + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((M + 1 + 1 : ℕ) : ℝ) ^ (-s.re)) := by
                  rw [Real.rpow_one]; ring
              _ = M_U * ((M + 1 + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
                  rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((M + 1 + 1 : ℕ) : ℝ)),
                    ← sub_eq_add_neg]
        · have h1 := tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < s.re - 1)
          have h2 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
            refine (h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun M => ?_
            simp only [Function.comp_apply]
            congr 1; ring
          simpa using h2.const_mul M_U
      have hrhs_lim : Tendsto (fun M : ℕ =>
          U_seq M * ((M + 1 : ℕ) : ℂ) ^ (-s) +
          ∑ n ∈ Finset.range M, U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)))
          atTop (𝓝 (G s)) := by
        simpa [G] using hbdry.add (hG_summable hs1).hasSum.tendsto_sum_nat
      have hcongr_M : ∀ M : ℕ,
          (∑ n ∈ Finset.range M, u_seq (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)) =
          U_seq M * ((M + 1 : ℕ) : ℂ) ^ (-s) +
          ∑ n ∈ Finset.range M, U_seq (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) :=
        fun M => abel_summation_eq u_seq U_seq (fun n => (n : ℂ) ^ (-s)) hU_zero hU_succ M
      have hEq := tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun M => (hcongr_M M).symm)
      linear_combination -hEq
    -- Identity B: ∑' n, termB n = LSeries f (s - 1/2) / (s - 1/2)
    have hIdB : ∑' n : ℕ, termB n = LSeries (fun n => (f n : ℂ)) (s - 1 / 2) / (s - 1 / 2) := by
      have hf_sum : LSeriesSummable (fun n => (f n : ℂ)) (s - 1 / 2) :=
        LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by rw [norm_f_cast])
          (by simp; linarith)
      have hL_has : HasSum
          (fun n : ℕ => (f (n + 1) : ℂ) * (((n + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2)))
          (LSeries (fun n => (f n : ℂ)) (s - 1 / 2) / (s - 1 / 2)) := by
        have hshift := (hasSum_nat_add_iff' 1).mpr hf_sum.LSeriesHasSum
        simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero] at hshift
        refine (hshift.div_const (s - 1 / 2)).congr_fun fun n => ?_
        rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
        have hexp : -(s - 1 / 2) = (1 / 2 : ℂ) - s := by ring
        rw [show n.succ = n + 1 from rfl, ← hexp, Complex.cpow_neg]
        ring
      have hbdry : Tendsto (fun M : ℕ => (a M : ℂ) * (((M + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (3 / 2 - s.re) / ‖s - 1 / 2‖)
          (fun _ => norm_nonneg _) (fun M => ?_) ?_
        · rw [norm_mul, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos M)]
          have hre : ((1 / 2 : ℂ) - s).re = 1 / 2 - s.re := by simp
          rw [hre]
          have ha_le : ‖(a M : ℂ)‖ ≤ ((M + 1 : ℕ) : ℝ) :=
            (norm_a_le M).trans (by norm_cast; omega)
          have hpos : 0 < ‖s - 1 / 2‖ := norm_pos_iff.mpr hs_half_ne
          rw [mul_div_assoc']
          gcongr
          calc ‖(a M : ℂ)‖ * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 - s.re)
              ≤ ((M + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (1 / 2 - s.re) := by
                rw [Real.rpow_one]; gcongr
            _ = ((M + 1 : ℕ) : ℝ) ^ (3 / 2 - s.re) := by
                rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ))]
                congr 1; ring
        · have h1 := tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < s.re - 3 / 2)
          have h2 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (3 / 2 - s.re)) atTop (𝓝 0) := by
            refine (h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun M => ?_
            simp only [Function.comp_apply]
            congr 1; ring
          simpa using h2.div_const ‖s - 1 / 2‖
      have hrhs_lim : Tendsto (fun M : ℕ =>
          (a M : ℂ) * (((M + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2)) +
          ∑ n ∈ Finset.range M, termB n) atTop (𝓝 (∑' n : ℕ, termB n)) := by
        simpa using hbdry.add hsumB.hasSum.tendsto_sum_nat
      have hcongr_M : ∀ M : ℕ,
          (∑ n ∈ Finset.range M, (f (n + 1) : ℂ) * (((n + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2))) =
          (a M : ℂ) * (((M + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2)) +
          ∑ n ∈ Finset.range M, termB n := by
        intro M
        have h := abel_summation_eq (fun n => (f n : ℂ)) (fun n => (a n : ℂ))
          (fun n => (n : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2))
          (by simp [a, OMA.S_oeis_a401408.a])
          (fun n => by
            simp only [a, f, OMA.S_oeis_a401408.a]
            rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp)]
            push_cast; ring) M
        refine h.trans ?_
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [termB]
        ring
      exact (tendsto_nhds_unique hL_has.tendsto_sum_nat (hrhs_lim.congr fun M => (hcongr_M M).symm)).symm
    rw [hIdA, hH_split, hIdB]
    ring

/-! ## Part 4: Analytic continuation and contradiction at rho + 1/2 -/

private lemma one_add_two_cpow_ne_zero {ρ : ℂ} (hρ : 0 < ρ.re) :
    (1 : ℂ) + (2 : ℂ) ^ (-ρ) ≠ 0 := by
  intro h
  have h1 : (2 : ℂ) ^ (-ρ) = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖(2 : ℂ) ^ (-ρ)‖ = 1 := by
    rw [h1, norm_neg, norm_one]
  have h2 : ‖(2 : ℂ) ^ (-ρ)‖ = (2 : ℝ) ^ (-ρ.re) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), neg_re]
  rw [h2] at hnorm
  have hlt : (2 : ℝ) ^ (-ρ.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  linarith

private lemma not_tendsto_cesaro (c : ℂ)
    (hlim : Tendsto
      (fun N : ℕ => (((1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / Real.sqrt n : ℝ) : ℂ))
      atTop (𝓝 c)) : False := by
  obtain ⟨ρ, hρre, hzero⟩ := part2_exists_zero_sinZeta
  have hρ_ne0 : ρ ≠ 0 := by
    intro h; subst h; simp at hρre; linarith
  obtain ⟨G, H, hGdiff, hGlim, hHdiff, hGH_eq⟩ := part3_abel_continuation c hlim
  let U : Set ℂ := {s : ℂ | 1 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected
  let LHS : ℂ → ℂ := fun s =>
    HurwitzZeta.sinZeta quarter (s - 1 / 2) * (G s + c * riemannZeta s - H s)
  let RHS : ℂ → ℂ := fun s =>
    (1 + (2 : ℂ) ^ ((1 / 2 : ℂ) - s)) * riemannZeta (2 * s - 1) / (s - 1 / 2)
  have hLHS_diff : DifferentiableOn ℂ LHS U := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h; subst h; simp [U] at hs
    have hsH : (3 / 4 : ℝ) < s.re := by
      have : (1 : ℝ) < s.re := hs; linarith
    have hsin : DifferentiableAt ℂ (fun z => HurwitzZeta.sinZeta quarter (z - 1 / 2)) s :=
      (HurwitzZeta.differentiableAt_sinZeta quarter (s - 1 / 2)).comp s
        (differentiableAt_id.sub (differentiableAt_const _))
    have hZ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
    have hH_at : DifferentiableAt ℂ H s :=
      hHdiff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsH)
    have hG_at : DifferentiableAt ℂ G s := hGdiff.differentiableAt (hU_open.mem_nhds hs)
    exact (hsin.mul ((hG_at.add (hZ.const_mul c)).sub hH_at)).differentiableWithinAt
  have hRHS_diff : DifferentiableOn ℂ RHS U := by
    intro s hs
    have hsre : (1 : ℝ) < s.re := hs
    have hs_half : s - 1 / 2 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have h2s1 : 2 * s - 1 ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hcpow : DifferentiableAt ℂ (fun z => (1 : ℂ) + (2 : ℂ) ^ ((1 / 2 : ℂ) - z)) s :=
      (differentiableAt_const _).add
        ((differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
          (Or.inl (by norm_num)))
    have hZ2 : DifferentiableAt ℂ (fun z => riemannZeta (2 * z - 1)) s :=
      (differentiableAt_riemannZeta h2s1).comp s
        (((differentiableAt_const _).mul differentiableAt_id).sub (differentiableAt_const _))
    exact ((hcpow.mul hZ2).div (differentiableAt_id.sub (differentiableAt_const _))
      hs_half).differentiableWithinAt
  have hLHS_an : AnalyticOnNhd ℂ LHS U := hLHS_diff.analyticOnNhd hU_open
  have hRHS_an : AnalyticOnNhd ℂ RHS U := hRHS_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by simp [U]
  have h_ev : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    have hopen32 : IsOpen {s : ℂ | (3 / 2 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2_32 : (2 : ℂ) ∈ {s : ℂ | (3 / 2 : ℝ) < s.re} := by
      show (3 / 2 : ℝ) < (2 : ℂ).re; norm_num
    filter_upwards [hopen32.mem_nhds h2_32] with s hs
    have hs_sub : 1 < (s - 1 / 2).re := by
      have : (3 / 2 : ℝ) < s.re := hs
      simp; linarith
    have hconv := part1_dirichlet_identity hs_sub
    have hGH := hGH_eq s hs
    simp only [LHS, RHS]
    rw [hGH, mul_div_left_comm, mul_div_assoc', hconv]
    congr 2
    · congr 1; ring
    · congr 1; ring
  have hEqOn : EqOn LHS RHS U :=
    hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hU_conn h2_mem h_ev
  have hRHS_ne_at : ∀ s₁ : ℂ, s₁ - 1 / 2 = ρ → RHS s₁ ≠ 0 := by
    intro s₁ hs₁
    have h2s : 2 * s₁ - 1 = 2 * ρ := by linear_combination 2 * hs₁
    have hsub : (1 / 2 : ℂ) - s₁ = -ρ := by linear_combination -hs₁
    simp only [RHS, hs₁, h2s, hsub]
    have hnum1 : (1 : ℂ) + (2 : ℂ) ^ (-ρ) ≠ 0 :=
      one_add_two_cpow_ne_zero (by linarith)
    have hnum2 : riemannZeta (2 * ρ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    exact div_ne_zero (mul_ne_zero hnum1 hnum2) hρ_ne0
  rcases lt_or_eq_of_le hρre with hρgt | hρeq
  · -- Case 1: 1/2 < Re rho, plug s₁ = rho + 1/2 directly into hEqOn
    let s₁ : ℂ := ρ + 1 / 2
    have hs₁U : s₁ ∈ U := by
      show (1 : ℝ) < (ρ + 1 / 2).re
      simp; linarith
    have hsub : s₁ - 1 / 2 = ρ := by simp [s₁]
    have hL0 : LHS s₁ = 0 := by
      show HurwitzZeta.sinZeta quarter (s₁ - 1 / 2) * (G s₁ + c * riemannZeta s₁ - H s₁) = 0
      rw [hsub, hzero, zero_mul]
    have hEq := hEqOn hs₁U
    rw [hL0] at hEq
    exact hRHS_ne_at s₁ hsub hEq.symm
  · -- Case 2: Re rho = 1/2
    by_cases hρim : ρ.im = 0
    · -- Subcase 2a: rho = 1/2 (real central zero); multiply LHS = RHS by (sigma - 1) as sigma -> 1+
      have hρ_half : ρ = (1 / 2 : ℂ) := by
        apply Complex.ext
        · simp [← hρeq]
        · simp [hρim]
      have hofReal_lim : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      have hofReal_ne1 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hofReal_lim, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith [Set.mem_Ioi.mp hσ]
      have hsin_lim : Tendsto (fun σ : ℝ => HurwitzZeta.sinZeta quarter ((σ : ℂ) - 1 / 2))
          (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        have h1 : (1 : ℂ) - 1 / 2 = ρ := by rw [hρ_half]; ring
        rw [← hzero, ← h1]
        exact ((HurwitzZeta.differentiableAt_sinZeta quarter _).continuousAt.tendsto).comp
          (hofReal_lim.sub tendsto_const_nhds)
      have hG0 : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * G (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        simpa using hGlim 0
      have hZ_res : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * riemannZeta (σ : ℂ))
          (𝓝[>] (1 : ℝ)) (𝓝 1) :=
        riemannZeta_residue_one.comp hofReal_ne1
      have hH_cont : ContinuousAt H (1 : ℂ) :=
        (hHdiff.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (show (3 / 4 : ℝ) < (1 : ℂ).re by norm_num))).continuousAt
      have hH_lim : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * H (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        have hsub : Tendsto (fun σ : ℝ => (σ : ℂ) - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          simpa using hofReal_lim.sub (tendsto_const_nhds (x := (1 : ℂ)))
        simpa using hsub.mul (hH_cont.tendsto.comp hofReal_lim)
      have hLHS_lim : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * LHS (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        have hprod := hsin_lim.mul ((hG0.add (hZ_res.const_mul c)).sub hH_lim)
        rw [zero_mul] at hprod
        refine hprod.congr fun σ => ?_
        simp only [LHS]
        ring
      have h2_ne1 : Tendsto (fun σ : ℝ => 2 * (σ : ℂ) - 1) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h := (hofReal_lim.const_mul (2 : ℂ)).sub (tendsto_const_nhds (x := (1 : ℂ)))
          rw [show (2 : ℂ) * 1 - 1 = 1 by norm_num] at h
          exact h
        · filter_upwards [self_mem_nhdsWithin] with σ hσ
          intro h
          have := congrArg Complex.re h
          simp at this
          linarith [Set.mem_Ioi.mp hσ]
      have hZ2_res : Tendsto (fun σ : ℝ => (2 * (σ : ℂ) - 1 - 1) * riemannZeta (2 * (σ : ℂ) - 1))
          (𝓝[>] (1 : ℝ)) (𝓝 1) :=
        riemannZeta_residue_one.comp h2_ne1
      have hpref_cont : ContinuousAt
          (fun z : ℂ => ((1 : ℂ) + (2 : ℂ) ^ ((1 / 2 : ℂ) - z)) / (z - 1 / 2)) (1 : ℂ) := by
        have hcpow : DifferentiableAt ℂ (fun z => (1 : ℂ) + (2 : ℂ) ^ ((1 / 2 : ℂ) - z)) (1 : ℂ) :=
          (differentiableAt_const _).add
            ((differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
              (Or.inl (by norm_num)))
        exact (hcpow.div (differentiableAt_id.sub (differentiableAt_const _))
          (by norm_num)).continuousAt
      have hRHS_lim : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * RHS (σ : ℂ))
          (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℂ) + (2 : ℂ) ^ (-(1 / 2 : ℂ)))) := by
        have h1 : (((1 : ℂ) + (2 : ℂ) ^ ((1 / 2 : ℂ) - 1)) / ((1 : ℂ) - 1 / 2)) * ((1 / 2 : ℂ) * 1) =
            (1 : ℂ) + (2 : ℂ) ^ (-(1 / 2 : ℂ)) := by
          have hexp : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by ring
          rw [hexp]
          ring
        rw [← h1]
        have hprod := (hpref_cont.tendsto.comp hofReal_lim).mul (hZ2_res.const_mul (1 / 2 : ℂ))
        refine hprod.congr fun σ => ?_
        simp only [RHS, Function.comp_apply]
        ring
      have hLHS_eq_RHS : (fun σ : ℝ => ((σ : ℂ) - 1) * LHS (σ : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
          (fun σ : ℝ => ((σ : ℂ) - 1) * RHS (σ : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        rw [hEqOn (show (1 : ℝ) < (σ : ℂ).re by simpa using Set.mem_Ioi.mp hσ)]
      have h0_eq : (0 : ℂ) = (1 : ℂ) + (2 : ℂ) ^ (-(1 / 2 : ℂ)) :=
        tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hLHS_eq_RHS.symm)
      exact one_add_two_cpow_ne_zero (ρ := (1 / 2 : ℂ)) (by norm_num) h0_eq.symm
    · -- Subcase 2b: Re rho = 1/2 and Im rho != 0, horizontal limit along sigma + rho.im * I as sigma -> 1+
      let γ : ℝ := ρ.im
      let φ : ℝ → ℂ := fun σ => (σ : ℂ) + (γ : ℂ) * I
      let s₁ : ℂ := (1 : ℂ) + (γ : ℂ) * I
      have hρ_eq : ρ = (1 / 2 : ℂ) + (γ : ℂ) * I := by
        apply Complex.ext
        · simp [← hρeq]
        · simp [γ]
      have hs₁_sub : s₁ - 1 / 2 = ρ := by
        rw [hρ_eq]; simp [s₁]; ring
      have hφ_lim : Tendsto φ (𝓝[>] (1 : ℝ)) (𝓝 s₁) := by
        have hc : Continuous φ := Complex.continuous_ofReal.add continuous_const
        exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      have hLHS_lim : Tendsto (fun σ => LHS (φ σ)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        have hsin_at : HasDerivAt (HurwitzZeta.sinZeta quarter)
            (deriv (HurwitzZeta.sinZeta quarter) ρ) ρ :=
          (HurwitzZeta.differentiableAt_sinZeta quarter ρ).hasDerivAt
        have hslope_c : Tendsto (fun w : ℂ => (w - ρ)⁻¹ * HurwitzZeta.sinZeta quarter w)
            (𝓝[≠] ρ) (𝓝 (deriv (HurwitzZeta.sinZeta quarter) ρ)) := by
          have hs := hasDerivAt_iff_tendsto_slope.mp hsin_at
          refine hs.congr fun w => ?_
          simp [slope_def_field, hzero, div_eq_inv_mul]
        have hφ_sub : Tendsto (fun σ : ℝ => φ σ - 1 / 2) (𝓝[>] (1 : ℝ)) (𝓝[≠] ρ) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · rw [← hs₁_sub]
            exact hφ_lim.sub tendsto_const_nhds
          · filter_upwards [self_mem_nhdsWithin] with σ hσ
            intro heq
            have := congrArg Complex.re heq
            simp [φ, ← hρeq] at this
            linarith [Set.mem_Ioi.mp hσ]
        have hslope : Tendsto
            (fun σ : ℝ => ((σ : ℂ) - 1)⁻¹ * HurwitzZeta.sinZeta quarter (φ σ - 1 / 2))
            (𝓝[>] (1 : ℝ)) (𝓝 (deriv (HurwitzZeta.sinZeta quarter) ρ)) := by
          refine (hslope_c.comp hφ_sub).congr fun σ => ?_
          have hdiff : φ σ - 1 / 2 - ρ = (σ : ℂ) - 1 := by
            rw [hρ_eq]; simp [φ]; ring
          simp only [Function.comp_apply, hdiff]
        have hterm1 : Tendsto
            (fun σ : ℝ => (((σ : ℂ) - 1)⁻¹ * HurwitzZeta.sinZeta quarter (φ σ - 1 / 2)) *
              (((σ : ℂ) - 1) * G (φ σ)))
            (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          simpa using hslope.mul (hGlim γ)
        have hs₁_ne1 : s₁ ≠ 1 := by
          intro h
          have := congrArg Complex.im h
          simp [s₁, γ] at this
          exact hρim this
        have hs₁_H : (3 / 4 : ℝ) < s₁.re := by simp [s₁]; norm_num
        have hZ_cont : ContinuousAt riemannZeta s₁ :=
          (differentiableAt_riemannZeta hs₁_ne1).continuousAt
        have hH_cont : ContinuousAt H s₁ :=
          (hHdiff.differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₁_H)).continuousAt
        have hsin_lim : Tendsto (fun σ : ℝ => HurwitzZeta.sinZeta quarter (φ σ - 1 / 2))
            (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          rw [← hzero, ← hs₁_sub]
          exact ((HurwitzZeta.differentiableAt_sinZeta quarter _).continuousAt.tendsto).comp
            (hφ_lim.sub tendsto_const_nhds)
        have hterm2 : Tendsto
            (fun σ : ℝ => HurwitzZeta.sinZeta quarter (φ σ - 1 / 2) *
              (c * riemannZeta (φ σ) - H (φ σ)))
            (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          simpa using hsin_lim.mul
            (((hZ_cont.tendsto.comp hφ_lim).const_mul c).sub (hH_cont.tendsto.comp hφ_lim))
        have hsum := hterm1.add hterm2
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        have hσne : (σ : ℂ) - 1 ≠ 0 := by
          intro h
          have := congrArg Complex.re h
          simp at this
          linarith [Set.mem_Ioi.mp hσ]
        simp only [LHS]
        have hcancel : ((σ : ℂ) - 1)⁻¹ * HurwitzZeta.sinZeta quarter (φ σ - 1 / 2) *
            (((σ : ℂ) - 1) * G (φ σ)) =
            HurwitzZeta.sinZeta quarter (φ σ - 1 / 2) * G (φ σ) := by
          field_simp [hσne]
        rw [hcancel]
        ring
      have hRHS_lim : Tendsto (fun σ => RHS (φ σ)) (𝓝[>] (1 : ℝ)) (𝓝 (RHS s₁)) := by
        have h2s₁_ne1 : 2 * s₁ - 1 ≠ 1 := by
          intro h
          have := congrArg Complex.im h
          simp [s₁, γ] at this
          exact hρim this
        have hs₁_half : s₁ - 1 / 2 ≠ 0 := by
          rw [hs₁_sub]
          exact hρ_ne0
        have hRHS_cont : ContinuousAt RHS s₁ := by
          have hcpow : DifferentiableAt ℂ (fun z => (1 : ℂ) + (2 : ℂ) ^ ((1 / 2 : ℂ) - z)) s₁ :=
            (differentiableAt_const _).add
              ((differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
                (Or.inl (by norm_num)))
          have hZ2 : DifferentiableAt ℂ (fun z => riemannZeta (2 * z - 1)) s₁ :=
            (differentiableAt_riemannZeta h2s₁_ne1).comp s₁
              (((differentiableAt_const _).mul differentiableAt_id).sub (differentiableAt_const _))
          exact ((hcpow.mul hZ2).div (differentiableAt_id.sub (differentiableAt_const _))
            hs₁_half).continuousAt
        exact hRHS_cont.tendsto.comp hφ_lim
      have hLHS_eq_RHS : (fun σ => LHS (φ σ)) =ᶠ[𝓝[>] (1 : ℝ)] (fun σ => RHS (φ σ)) := by
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact hEqOn (show (1 : ℝ) < (φ σ).re by simpa [φ] using Set.mem_Ioi.mp hσ)
      have h0_eq : (0 : ℂ) = RHS s₁ :=
        tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hLHS_eq_RHS.symm)
      exact hRHS_ne_at s₁ hs₁_sub h0_eq.symm

end OMA.GeminiA401408

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a401408.main) :=
  fun h => OMA.GeminiA401408.not_tendsto_cesaro _ h
