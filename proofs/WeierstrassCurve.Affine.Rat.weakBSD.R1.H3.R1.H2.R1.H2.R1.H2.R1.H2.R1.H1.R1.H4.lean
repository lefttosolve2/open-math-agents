import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Multiply the prime-power bounds over the factorization, then compare with the
Dirichlet series of the divisor count. -/

open LSeries

namespace OMA.SumThreeHalves

theorem coeff_bound (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hb : ∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * Real.sqrt p ^ k)
    (n : ℕ) (hn : 0 < n) :
    |(f n : ℝ)| ≤ (n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hcard : (n.divisorsAntidiagonal.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [← Nat.map_div_right_divisors, Finset.card_map, Nat.card_divisors hn0, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  have hpow : ∀ p k : ℕ, Real.sqrt ((p : ℝ) ^ k) = Real.sqrt p ^ k := by
    intro p k
    rw [show ((p : ℝ)) ^ k = (Real.sqrt p ^ k) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]]
    exact Real.sqrt_sq (by positivity)
  have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) =
      ∏ p ∈ n.primeFactors, Real.sqrt p ^ n.factorization p := by
    have hn' : (n : ℝ) = ((n.factorization.prod fun p k => p ^ k : ℕ) : ℝ) := by
      rw [Nat.factorization_prod_pow_eq_self hn0]
    rw [← Real.sqrt_eq_rpow, hn', Finsupp.prod, Nat.support_factorization, Nat.cast_prod,
      Real.sqrt_prod _ (fun i _ => by positivity)]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [Nat.cast_pow, hpow]
  rw [hcard, hsqrt, ← Finset.prod_mul_distrib,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf hn0,
    Finsupp.prod, Nat.support_factorization, Int.cast_prod, Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    (fun p hp => hb p _ (Nat.prime_of_mem_primeFactors hp))

theorem summable_of_bound (a : ℕ → ℂ) (s : ℂ) (hs : 3 / 2 < s.re)
    (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤
      (n.divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) :
    LSeriesSummable a s := by
  let t : ℂ := ((s.re - 1 / 2 : ℝ) : ℂ)
  let c := LSeries.convolution (1 : ℕ → ℂ) 1
  have ht : 1 < t.re := by
    simp only [t, Complex.ofReal_re]
    linarith
  have hconst := LSeriesSummable_one_iff.mpr ht
  have hc : Summable (LSeries.term c t) := hconst.convolution hconst
  refine Summable.of_norm (hc.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcard : c n = (n.divisorsAntidiagonal.card : ℂ) := by
    simp [c, LSeries.convolution_def]
  simp only [LSeries.norm_term_eq, hn, if_false, hcard, Complex.norm_natCast]
  have hpow : (n : ℝ) ^ (s.re - 1 / 2) =
      (n : ℝ) ^ s.re / (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_sub hn' _ _
  rw [show t.re = s.re - 1 / 2 by simp [t], hpow, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (ha n (Nat.pos_of_ne_zero hn)) (by positivity)

end OMA.SumThreeHalves

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro f hf hb s hs
  refine OMA.SumThreeHalves.summable_of_bound _ s hs fun n hn ↦ ?_
  rw [Complex.norm_intCast]
  exact OMA.SumThreeHalves.coeff_bound f hf hb n hn
