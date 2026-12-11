import OMAReductions.R_OeisA117545_conjecture_R1_H2_R2

/-!
Step OeisA117545.conjecture.R1.H2.R2.H1: for n at least 5 and k positive,
3 n^phi(k) <= 4 |Phi_k(n)| and 3 |Phi_k(n)| <= 4 n^phi(k).

Put x = n and r = 1/x, so 0 < r <= 1/5. Let f(m) = Phi_m(x) / x^phi(m) and g(m) = 1 - r^m.
Since the product of Phi_d over the divisors d of m is X^m - 1 and the totients of those
divisors sum to m, the product of f(d) over the divisors of m is g(m). Multiplicative
Moebius inversion (Mathlib) gives f(k) as the product over pairs (a, b) with a b = k of
(1 - r^b)^mu(a). Each factor lies between 1 - r^b and (1 - r^b)^(-1) because mu(a) is
-1, 0 or 1. With P the product of the 1 - r^b, the Weierstrass inequality gives
P >= 1 - (sum over divisors b of r^b) >= 1 - r/(1 - r) >= 3/4, hence 3/4 <= f(k) <= 1/P <= 4/3.
Phi_k(n) is a positive integer for n > 1, so the bounds transfer to natAbs.
-/

open Polynomial

namespace OMA.P_OeisA117545_R1_H2_R2_H1

/-- The Weierstrass product inequality for factors in [0, 1]. -/
theorem one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ t i) → (∀ i ∈ s, t i ≤ 1) →
    1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 - t i) := by
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    simp
  · intro a s ha ih h0 h1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ta0 := h0 a (Finset.mem_insert_self a s)
    have ta1 := h1 a (Finset.mem_insert_self a s)
    have hS : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    nlinarith [mul_nonneg (sub_nonneg.mpr ta1) (sub_nonneg.mpr ih'), mul_nonneg ta0 hS]

/-- A factor raised to a Moebius value lies between the factor and its inverse. -/
theorem zpow_moebius_bounds (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (e : ℤ)
    (he : e = 0 ∨ e = 1 ∨ e = -1) :
    1 - t ≤ (1 - t) ^ e ∧ (1 - t) ^ e ≤ (1 - t)⁻¹ := by
  have hpos : 0 < 1 - t := by linarith
  have hy0 : 0 < (1 - t)⁻¹ := inv_pos.mpr hpos
  have hyy : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have hge : 1 ≤ (1 - t)⁻¹ := by nlinarith [mul_nonneg ht0 hy0.le]
  rcases he with rfl | rfl | rfl
  · simp only [zpow_zero]
    constructor <;> linarith
  · simp only [zpow_one]
    constructor <;> linarith
  · simp only [zpow_neg, zpow_one]
    constructor <;> linarith

theorem bound_real (n k : ℕ) (hn : 5 ≤ n) (hk : 0 < k) :
    (3 / 4 : ℝ) ≤ eval (n : ℝ) (cyclotomic k ℝ) / (n : ℝ) ^ k.totient ∧
      eval (n : ℝ) (cyclotomic k ℝ) / (n : ℝ) ^ k.totient ≤ 4 / 3 := by
  have hx5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hr0 : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hxpos
  have hxr : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hxpos.ne'
  have hr5 : (n : ℝ)⁻¹ ≤ 1 / 5 := by nlinarith
  have hr1 : (n : ℝ)⁻¹ < 1 := by linarith
  -- the multiplicative Moebius inversion
  have hf : ∀ m : ℕ, 0 < m →
      eval (n : ℝ) (cyclotomic m ℝ) / (n : ℝ) ^ m.totient ≠ 0 := fun m _ =>
    div_ne_zero (cyclotomic_pos' m hx1).ne' (pow_ne_zero _ hxpos.ne')
  have hg : ∀ m : ℕ, 0 < m → (1 : ℝ) - (n : ℝ)⁻¹ ^ m ≠ 0 := fun m hm => by
    have := pow_lt_one₀ hr0.le hr1 hm.ne'
    linarith
  have hprod : ∀ m > 0, ∏ i ∈ m.divisors,
      eval (n : ℝ) (cyclotomic i ℝ) / (n : ℝ) ^ i.totient = 1 - (n : ℝ)⁻¹ ^ m := by
    intro m hm
    have hev : ∏ i ∈ m.divisors, eval (n : ℝ) (cyclotomic i ℝ) = (n : ℝ) ^ m - 1 := by
      have h := congrArg (eval (n : ℝ)) (prod_cyclotomic_eq_X_pow_sub_one hm ℝ)
      rw [Polynomial.eval_prod] at h
      simpa using h
    rw [Finset.prod_div_distrib, hev, Finset.prod_pow_eq_pow_sum, Nat.sum_totient, inv_pow,
      sub_div, div_self (pow_ne_zero _ hxpos.ne'), one_div]
  have hmob := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f := fun m => eval (n : ℝ) (cyclotomic m ℝ) / (n : ℝ) ^ m.totient)
    (g := fun m => (1 : ℝ) - (n : ℝ)⁻¹ ^ m) hf hg).mp hprod k hk
  rw [← hmob]
  -- facts about the pairs (a, b) with a b = k
  set D := k.divisorsAntidiagonal with hD
  have hb : ∀ i ∈ D, i.2 ≠ 0 := by
    intro i hi
    rw [hD, Nat.mem_divisorsAntidiagonal] at hi
    intro h0
    rw [h0, mul_zero] at hi
    exact hi.2 hi.1.symm
  have ht0 : ∀ i ∈ D, (0 : ℝ) ≤ (n : ℝ)⁻¹ ^ i.2 := fun i _ => pow_nonneg hr0.le _
  have ht1 : ∀ i ∈ D, (n : ℝ)⁻¹ ^ i.2 < 1 := fun i hi => pow_lt_one₀ hr0.le hr1 (hb i hi)
  -- the sum of r^b over divisors b is at most r / (1 - r) <= 1/4
  have hsum : ∑ i ∈ D, (n : ℝ)⁻¹ ^ i.2 ≤ 1 / 4 := by
    have h1 : ∑ i ∈ D, (n : ℝ)⁻¹ ^ i.2 = ∑ d ∈ k.divisors, (n : ℝ)⁻¹ ^ d := by
      rw [hD]
      exact Nat.sum_divisorsAntidiagonal' (fun _ b => (n : ℝ)⁻¹ ^ b)
    have h2 : ∑ d ∈ k.divisors, (n : ℝ)⁻¹ ^ d ≤ ∑ d ∈ Finset.Ico 1 (k + 1), (n : ℝ)⁻¹ ^ d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        rw [Nat.mem_divisors] at hd
        rw [Finset.mem_Ico]
        have := Nat.le_of_dvd hk hd.1
        have := Nat.pos_of_dvd_of_pos hd.1 hk
        omega
      · intro d _ _
        exact pow_nonneg hr0.le _
    have h3 := geom_sum_Ico_le_of_lt_one (m := 1) (n := k + 1) hr0.le hr1
    have h4 : (n : ℝ)⁻¹ ^ 1 / (1 - (n : ℝ)⁻¹) ≤ 1 / 4 := by
      rw [pow_one, div_le_iff₀ (by linarith)]
      linarith
    linarith
  -- the product P of the factors 1 - r^b is at least 3/4
  have hP : 3 / 4 ≤ ∏ i ∈ D, (1 - (n : ℝ)⁻¹ ^ i.2) := by
    have := one_sub_sum_le_prod D (fun i => (n : ℝ)⁻¹ ^ i.2) ht0 (fun i hi => (ht1 i hi).le)
    linarith
  have hPpos : 0 < ∏ i ∈ D, (1 - (n : ℝ)⁻¹ ^ i.2) := by linarith
  have hfac : ∀ i ∈ D, 1 - (n : ℝ)⁻¹ ^ i.2 ≤ (1 - (n : ℝ)⁻¹ ^ i.2) ^ (ArithmeticFunction.moebius i.1) ∧
      (1 - (n : ℝ)⁻¹ ^ i.2) ^ (ArithmeticFunction.moebius i.1) ≤ (1 - (n : ℝ)⁻¹ ^ i.2)⁻¹ :=
    fun i hi => zpow_moebius_bounds _ (ht0 i hi) (ht1 i hi) _ (ArithmeticFunction.moebius_eq_or i.1)
  have hlow : ∏ i ∈ D, (1 - (n : ℝ)⁻¹ ^ i.2) ≤
      ∏ i ∈ D, (1 - (n : ℝ)⁻¹ ^ i.2) ^ (ArithmeticFunction.moebius i.1) := by
    apply Finset.prod_le_prod
    · intro i hi
      have := ht1 i hi
      linarith
    · intro i hi
      exact (hfac i hi).1
  have hupp : ∏ i ∈ D, (1 - (n : ℝ)⁻¹ ^ i.2) ^ (ArithmeticFunction.moebius i.1) ≤
      ∏ i ∈ D, (1 - (n : ℝ)⁻¹ ^ i.2)⁻¹ := by
    apply Finset.prod_le_prod
    · intro i hi
      have := ht1 i hi
      exact zpow_nonneg (by linarith) _
    · intro i hi
      exact (hfac i hi).2
  have hinv : ∏ i ∈ D, (1 - (n : ℝ)⁻¹ ^ i.2)⁻¹ = (∏ i ∈ D, (1 - (n : ℝ)⁻¹ ^ i.2))⁻¹ :=
    Finset.prod_inv_distrib _
  have hPinv : (∏ i ∈ D, (1 - (n : ℝ)⁻¹ ^ i.2))⁻¹ ≤ 4 / 3 := by
    have hPP := mul_inv_cancel₀ hPpos.ne'
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (inv_pos.mpr hPpos).le]
  constructor
  · linarith
  · linarith

end OMA.P_OeisA117545_R1_H2_R2_H1

theorem OMA.solution : OMA.R_OeisA117545_conjecture_R1_H2_R2.H1 := by
  intro n k hn hk
  obtain ⟨hlo, hhi⟩ := OMA.P_OeisA117545_R1_H2_R2_H1.bound_real n k hn hk
  have hx1 : (1 : ℤ) < (n : ℤ) := by omega
  have hv : 0 < eval (n : ℤ) (cyclotomic k ℤ) := cyclotomic_pos' k hx1
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hv.le
  have hE : eval (n : ℝ) (cyclotomic k ℝ) = (m : ℝ) := by
    have h := cyclotomic.eval_apply (n : ℤ) k (Int.castRingHom ℝ)
    simp only [eq_intCast, Int.cast_natCast] at h
    rw [h, hm, Int.cast_natCast]
  have hnat : (eval (n : ℤ) (cyclotomic k ℤ)).natAbs = m := by
    rw [hm, Int.natAbs_natCast]
  rw [hnat]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : (0 : ℝ) < (n : ℝ) ^ k.totient := pow_pos hn0 _
  rw [hE, le_div_iff₀ hpow] at hlo
  rw [hE, div_le_iff₀ hpow] at hhi
  constructor
  · exact_mod_cast (by linarith : (3 : ℝ) * (n : ℝ) ^ k.totient ≤ 4 * (m : ℝ))
  · exact_mod_cast (by linarith : (3 : ℝ) * (m : ℝ) ≤ 4 * (n : ℝ) ^ k.totient)
