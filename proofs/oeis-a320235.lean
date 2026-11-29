import OMAStatements.S_oeis_a320235
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Proof of OEIS A320235 Asymptotic

We prove that `log(a(n)) ~ pi * sqrt(n * log(n) / 3)` as `n -> infinity`, where `a(n)` is the
coefficient of `x^n` in `Prod_{m=1}^n (1 + x^m)^(2 * d(m))`.

The proof is completely elementary and real-analytic:
1. We establish tight bounds on the divisor-weighted Lambert sums
   `L(s) = sum_{m >= 1} d(m) * exp(-s * m)` and `L1(s) = sum_{m >= 1} m * d(m) * exp(-s * m)`.
2. Using alternating series bracketing and `sum (-1)^(j-1) / j^2 = pi^2 / 12`, we deduce the
   asymptotics of `F(t) = sum_{m >= 1} 2 * d(m) * log(1 + exp(-t * m))` and
   `G(t) = sum_{m >= 1} 2 * m * d(m) / (1 + exp(t * m))` as `t -> 0+`.
3. Rankin's upper bound `log(a(n)) <= t * n + F(t)` at `t = pi * sqrt(log(n) / (12 * n))` gives
   the upper bound `limsup log(a(n)) / g(n) <= 1`.
4. A single-term binomial-mode lower bound `a(n) >= Prod_{m=1}^M choose(2 * d(m), k_m)` at
   `t = (1 + eps) * pi * sqrt(log(n) / (12 * n))` gives `liminf log(a(n)) / g(n) >= 1`.
-/

namespace OMA.P_oeis_a320235

open Polynomial Filter Topology Real

/-! ### Section 1: Elementary Real, Harmonic, and Divisor Inequalities -/

private lemma inv_exp_sub_one_le {u : ℝ} (hu : 0 < u) :
    1 / (Real.exp u - 1) ≤ 1 / u := by
  have h1 : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  exact one_div_le_one_div_of_le hu h1

private lemma inv_exp_sub_one_le_two_exp {u : ℝ} (hu : 1 ≤ u) :
    1 / (Real.exp u - 1) ≤ 2 * Real.exp (-u) := by
  have he : 2 ≤ Real.exp u := by
    have h1 : (2 : ℝ) ≤ u + 1 := by linarith
    linarith [Real.add_one_le_exp u]
  have hpos : 0 < Real.exp u - 1 := by linarith
  rw [div_le_iff₀ hpos, Real.exp_neg]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hmul : 2 * (Real.exp u)⁻¹ * (Real.exp u - 1) = 2 * (1 - (Real.exp u)⁻¹) := by
    field_simp
  rw [hmul]
  have hinv : (Real.exp u)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  linarith

private lemma inv_exp_sub_one_ge {u : ℝ} (hu : 0 < u) :
    1 / u - 1 ≤ 1 / (Real.exp u - 1) := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hmul : Real.exp u - 1 ≤ u * Real.exp u := by
    have h2 : 1 - Real.exp (-u) ≤ u := by linarith
    have h3 : Real.exp u * (1 - Real.exp (-u)) ≤ Real.exp u * u :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    linarith
  have hdiv : Real.exp (-u) / u ≤ 1 / (Real.exp u - 1) := by
    rw [div_le_div_iff₀ hu hpos, one_mul, Real.exp_neg]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have : (Real.exp u)⁻¹ * (Real.exp u - 1) ≤ (Real.exp u)⁻¹ * (u * Real.exp u) :=
      mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hexp_pos).le
    have hsimp : (Real.exp u)⁻¹ * (u * Real.exp u) = u := by field_simp
    linarith
  have hsub : 1 / u - 1 ≤ Real.exp (-u) / u := by
    have : 1 / u - 1 = (1 - u) / u := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right h1 hu.le
  linarith

private lemma exp_half_sub_exp_neg_half_ge {u : ℝ} (hu : 0 ≤ u) :
    u ≤ Real.exp (u / 2) - Real.exp (-(u / 2)) := by
  let f : ℝ → ℝ := fun x => Real.exp (x / 2) - Real.exp (-(x / 2)) - x
  have hderiv : ∀ x : ℝ, HasDerivAt f ((Real.exp (x / 2) + Real.exp (-(x / 2))) / 2 - 1) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t / 2)) (Real.exp (x / 2) * (1 / 2)) x := by
      have h := HasDerivAt.exp ((hasDerivAt_id x).div_const 2)
      simpa [mul_comm] using h
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t / 2)))
        (Real.exp (-(x / 2)) * (-(1 / 2))) x := by
      have h := HasDerivAt.exp (((hasDerivAt_id x).div_const 2).neg)
      simpa [mul_comm] using h
    have h3 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h4 := (h1.sub h2).sub h3
    have heq : Real.exp (x / 2) * (1 / 2) - Real.exp (-(x / 2)) * -(1 / 2) - 1 =
        (Real.exp (x / 2) + Real.exp (-(x / 2))) / 2 - 1 := by ring
    rwa [heq] at h4
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hderiv x).differentiableAt
    · intro x
      rw [(hderiv x).deriv]
      have hsq : 0 ≤ (Real.exp (x / 4) - Real.exp (-(x / 4))) ^ 2 := sq_nonneg _
      have heq : (Real.exp (x / 2) + Real.exp (-(x / 2))) / 2 - 1 =
          (Real.exp (x / 4) - Real.exp (-(x / 4))) ^ 2 / 2 := by
        have h1 : Real.exp (x / 4) ^ 2 = Real.exp (x / 2) := by
          rw [sq, ← Real.exp_add]; ring_nf
        have h2 : Real.exp (-(x / 4)) ^ 2 = Real.exp (-(x / 2)) := by
          rw [sq, ← Real.exp_add]; ring_nf
        have h3 : Real.exp (x / 4) * Real.exp (-(x / 4)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
      linarith
  have h0 : f 0 ≤ f u := hmono hu
  have hf0 : f 0 = 0 := by simp [f]
  linarith

private lemma exp_div_sq_exp_sub_one_le {u : ℝ} (hu : 0 < u) :
    Real.exp u / (Real.exp u - 1) ^ 2 ≤ 1 / u ^ 2 := by
  have hpos : 0 < Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  rw [div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_pos hu), one_mul]
  have h1 := exp_half_sub_exp_neg_half_ge hu.le
  have hsq : u ^ 2 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 :=
    pow_le_pow_left₀ hu.le h1 2
  have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos u).le
  have heq : Real.exp u * (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 = (Real.exp u - 1) ^ 2 := by
    have h2 : Real.exp u * Real.exp (-(u / 2)) = Real.exp (u / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Real.exp u * Real.exp (-(u / 2)) ^ 2 = 1 := by
      rw [sq, ← mul_assoc, h2, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h5 : Real.exp u * Real.exp (u / 2) ^ 2 = Real.exp u ^ 2 := by
      rw [sq, h3, sq]
    have h6 : Real.exp u * (Real.exp (u / 2) * Real.exp (-(u / 2))) = Real.exp u := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    nlinarith
  linarith

private lemma exp_div_sq_exp_sub_one_le_four_exp {u : ℝ} (hu : 1 ≤ u) :
    Real.exp u / (Real.exp u - 1) ^ 2 ≤ 4 * Real.exp (-u) := by
  have h1 := inv_exp_sub_one_le_two_exp hu
  have hpos : 0 < Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hsq : (1 / (Real.exp u - 1)) ^ 2 ≤ (2 * Real.exp (-u)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos u).le
  have hlhs : Real.exp u * (1 / (Real.exp u - 1)) ^ 2 = Real.exp u / (Real.exp u - 1) ^ 2 := by
    rw [div_pow, one_pow, mul_one_div]
  have hrhs : Real.exp u * (2 * Real.exp (-u)) ^ 2 = 4 * Real.exp (-u) := by
    have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [sq (Real.exp (-u))]
  linarith

private lemma exp_div_sq_exp_sub_one_ge {u : ℝ} (hu : 0 < u) :
    1 / u ^ 2 - 1 / u ≤ Real.exp u / (Real.exp u - 1) ^ 2 := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hmul : Real.exp u - 1 ≤ u * Real.exp u := by
    have h2 : 1 - Real.exp (-u) ≤ u := by linarith
    have h3 : Real.exp u * (1 - Real.exp (-u)) ≤ Real.exp u * u :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    linarith
  have hsq : (Real.exp u - 1) ^ 2 ≤ (u * Real.exp u) ^ 2 :=
    pow_le_pow_left₀ hpos.le hmul 2
  have hdiv : Real.exp (-u) / u ^ 2 ≤ Real.exp u / (Real.exp u - 1) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hu) (sq_pos_of_pos hpos)]
    have h3 : Real.exp (-u) * (Real.exp u - 1) ^ 2 ≤ Real.exp (-u) * (u * Real.exp u) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-u)).le
    have h4 : Real.exp (-u) * (u * Real.exp u) ^ 2 = Real.exp u * u ^ 2 := by
      have : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [sq (Real.exp u)]
    linarith
  have hsub : 1 / u ^ 2 - 1 / u ≤ Real.exp (-u) / u ^ 2 := by
    have : 1 / u ^ 2 - 1 / u = (1 - u) / u ^ 2 := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg u)
  linarith

private lemma harmonic_ge_log (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : Real.log ((N : ℝ) + 2) - Real.log ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      rw [← Real.log_div hpos2.ne' hpos1.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have heq : ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 = 1 / ((N : ℝ) + 1) := by field_simp; ring
      linarith
    have hcast : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    push_cast
    linarith

private lemma harmonic_le_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : 1 / ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) := by
        have hpos1 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        have hpos2 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
        have heq : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by field_simp; ring
        linarith
      have hih := ih hN1
      push_cast
      linarith

private lemma sum_divisors_card_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℕ) : ℝ) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hnat : ∑ m ∈ Finset.Icc 1 M, m.divisors.card = ∑ a ∈ Finset.Icc 1 M, M / a := by
    have h1 : ∀ m ∈ Finset.Icc 1 M,
        m.divisors.card = ∑ a ∈ Finset.Icc 1 M, if a ∣ m then 1 else 0 := by
      intro m hm
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext a
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      constructor
      · rintro ⟨hdvd, hm0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm.1, le_trans (Nat.le_of_dvd hm.1 hdvd) hm.2⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    have hbij : (Finset.Icc 1 M).filter (fun m => a ∣ m) =
        (Finset.Icc 1 (M / a)).image (fun b => a * b) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
      constructor
      · rintro ⟨⟨hm1, hmM⟩, ⟨b, rfl⟩⟩
        refine ⟨b, ⟨?_, ?_⟩, rfl⟩
        · by_contra hb
          have hb0 : b = 0 := by omega
          subst hb0
          simp at hm1
        · exact (Nat.le_div_iff_mul_le ha_pos).mpr (by linarith)
      · rintro ⟨b, ⟨hb1, hbM⟩, rfl⟩
        refine ⟨⟨by nlinarith, ?_⟩, ⟨b, rfl⟩⟩
        have := (Nat.le_div_iff_mul_le ha_pos).mp hbM
        linarith
    rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ (by
      have := (Finset.mem_Icc.mp ha).1; omega))]
    simp
  have hreal : ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℕ) : ℝ) =
      ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hreal]
  calc ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) / (a : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
        rw [le_div_iff₀ ha_pos]
        exact_mod_cast Nat.div_mul_le_self M a
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_log M hM) (Nat.cast_nonneg M)

private lemma sum_log_two_divisors_add_one_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, Real.log (2 * (m.divisors.card : ℝ) + 1) ≤
      (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 2) := by
  set A : ℝ := Real.log (M : ℝ) + 2
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hA : 0 < A := by linarith
  have hpt : ∀ m ∈ Finset.Icc 1 M,
      Real.log (2 * (m.divisors.card : ℝ) + 1) ≤
        Real.log A + (2 * (m.divisors.card : ℝ) + 1) / A := by
    intro m _
    have hy : 0 < 2 * (m.divisors.card : ℝ) + 1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hA)
    rw [Real.log_div hy.ne' hA.ne'] at h1
    linarith
  calc ∑ m ∈ Finset.Icc 1 M, Real.log (2 * (m.divisors.card : ℝ) + 1)
      ≤ ∑ m ∈ Finset.Icc 1 M, (Real.log A + (2 * (m.divisors.card : ℝ) + 1) / A) :=
        Finset.sum_le_sum hpt
    _ = (M : ℝ) * Real.log A +
        (2 * (∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℕ) : ℝ)) + (M : ℝ)) / A := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          show M + 1 - 1 = M by omega, nsmul_eq_mul, ← Finset.sum_div,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
          show M + 1 - 1 = M by omega, nsmul_eq_mul, mul_one]
    _ ≤ (M : ℝ) * Real.log A + (2 * ((M : ℝ) * (1 + Real.log (M : ℝ))) + (M : ℝ)) / A := by
        gcongr
        exact sum_divisors_card_le M hM
    _ ≤ (M : ℝ) * Real.log A + 2 * (M : ℝ) := by
        have hnum : 2 * ((M : ℝ) * (1 + Real.log (M : ℝ))) + (M : ℝ) ≤ 2 * (M : ℝ) * A := by
          dsimp [A]
          have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
          nlinarith
        have hdiv : (2 * ((M : ℝ) * (1 + Real.log (M : ℝ))) + (M : ℝ)) / A ≤ 2 * (M : ℝ) := by
          rw [div_le_iff₀ hA]; linarith
        linarith
    _ = (M : ℝ) * (Real.log A + 2) := by ring

/-! ### Section 2: Alternating Series Bracketing and Dirichlet Eta(2) -/

private lemma log_one_add_alternating_bound (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    (Even N → ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ) ≤ Real.log (1 + x)) ∧
    (Odd N → Real.log (1 + x) ≤ ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)) := by
  let g : ℝ → ℝ := fun t =>
    Real.log (1 + t) - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * t ^ (j + 1) / (j + 1 : ℝ)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g ((-t) ^ N / (1 + t)) t := by
    intro t ht
    have ht1 : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_id t).const_add 1).log ht1
      simpa [one_div] using h
    have hsum : HasDerivAt
        (fun s : ℝ => ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * s ^ (j + 1) / (j + 1 : ℝ))
        (∑ j ∈ Finset.range N, (-t) ^ j) t := by
      have hterm : ∀ j ∈ Finset.range N,
          HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ j * s ^ (j + 1) / (j + 1 : ℝ)) ((-t) ^ j) t := by
        intro j _
        have hpow : HasDerivAt (fun s : ℝ => s ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * t ^ j) t := by
          simpa using hasDerivAt_pow (j + 1) t
        have hmul := (hpow.const_mul ((-1 : ℝ) ^ j)).div_const ((j + 1 : ℝ))
        have hne : ((j : ℝ) + 1) ≠ 0 := by positivity
        have heq : (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) * t ^ j) / ((j : ℝ) + 1) = (-t) ^ j := by
          have h1 : (-1 : ℝ) ^ j * t ^ j = (-t) ^ j := by
            rw [← mul_pow]; congr 1; ring
          push_cast
          field_simp [hne]
          exact h1
        rwa [heq] at hmul
      exact HasDerivAt.fun_sum hterm
    have hsub := hlog.sub hsum
    have hgeom : (∑ j ∈ Finset.range N, (-t) ^ j) * (1 + t) = 1 - (-t) ^ N := by
      have := geom_sum_mul (-t) N
      linarith
    have heq : 1 / (1 + t) - ∑ j ∈ Finset.range N, (-t) ^ j = (-t) ^ N / (1 + t) := by
      rw [div_sub' ht1]
      congr 1
      linarith
    rwa [heq] at hsub
  have hg0 : g 0 = 0 := by simp [g]
  constructor
  · intro hEven
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        rw [(hderiv t (interior_subset ht)).deriv]
        have hnum : 0 ≤ (-t) ^ N := by
          rcases hEven with ⟨k, rfl⟩
          rw [← two_mul, pow_mul]
          exact pow_nonneg (sq_nonneg _) k
        exact div_nonneg hnum (by linarith)
    have := hmono Set.self_mem_Ici hx hx
    linarith
  · intro hOdd
    have hanti : AntitoneOn g (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        rw [(hderiv t (interior_subset ht)).deriv]
        have hnum : (-t) ^ N ≤ 0 := by
          rcases hOdd with ⟨k, rfl⟩
          rw [pow_succ, pow_mul]
          have : 0 ≤ ((-t) ^ 2) ^ k := pow_nonneg (sq_nonneg _) k
          nlinarith
        exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
    have := hanti Set.self_mem_Ici hx hx
    linarith

private lemma div_one_add_alternating_bound (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    (Even N → ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) ≤ x / (1 + x)) ∧
    (Odd N → x / (1 + x) ≤ ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1)) := by
  have hx1 : 0 < 1 + x := by linarith
  have hid : x / (1 + x) - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) =
      (-1 : ℝ) ^ N * x ^ (N + 1) / (1 + x) := by
    have hsum : ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) =
        x * ∑ j ∈ Finset.range N, (-x) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ, neg_eq_neg_one_mul, mul_pow]
      ring
    have hgeom : (∑ j ∈ Finset.range N, (-x) ^ j) * (1 + x) = 1 - (-x) ^ N := by
      have := geom_sum_mul (-x) N
      linarith
    rw [hsum]
    have hpow : (-1 : ℝ) ^ N * x ^ (N + 1) = x * (-x) ^ N := by
      rw [pow_succ, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [div_sub' hx1.ne']
    congr 1
    nlinarith
  constructor
  · intro hEven
    have hnonneg : 0 ≤ (-1 : ℝ) ^ N * x ^ (N + 1) / (1 + x) := by
      rw [hEven.neg_one_pow, one_mul]
      exact div_nonneg (pow_nonneg hx _) hx1.le
    linarith
  · intro hOdd
    have hnonpos : (-1 : ℝ) ^ N * x ^ (N + 1) / (1 + x) ≤ 0 := by
      rw [hOdd.neg_one_pow]
      have : 0 ≤ x ^ (N + 1) := pow_nonneg hx _
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hx1.le
    linarith

private lemma tendsto_alt_inv_sq :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))
      atTop (nhds (Real.pi ^ 2 / 12)) := by
  have hzeta : HasSum (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
    have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  have htend := hzeta.tendsto_sum_nat
  have heven : ∀ k : ℕ,
      ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2) =
      (∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j + 1 : ℝ) ^ 2)) -
      (1 / 2 : ℝ) * (∑ i ∈ Finset.range k, (1 : ℝ) / ((i + 1 : ℝ) ^ 2)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : (-1 : ℝ) ^ (2 * k) = 1 := (even_two_mul k).neg_one_pow
      have h2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := (Odd.neg_one_pow ⟨k, rfl⟩)
      rw [h1, h2]
      have hne1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hne1, hne2]
      ring
  have h_even_tend : Tendsto
      (fun k : ℕ => ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))
      atTop (nhds (Real.pi ^ 2 / 12)) := by
    simp_rw [heven]
    have h1 : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j + 1 : ℝ) ^ 2))
        atTop (nhds (Real.pi ^ 2 / 6)) :=
      htend.comp (tendsto_atTop_mono (fun k : ℕ => show k ≤ 2 * k by omega) tendsto_id)
    have h2 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) * ∑ i ∈ Finset.range k, (1 : ℝ) / ((i + 1 : ℝ) ^ 2))
        atTop (nhds ((1 / 2 : ℝ) * (Real.pi ^ 2 / 6))) :=
      htend.const_mul (1 / 2)
    convert h1.sub h2 using 1
    ring
  have h_odd_tend : Tendsto
      (fun k : ℕ => ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))
      atTop (nhds (Real.pi ^ 2 / 12)) := by
    have hterm : Tendsto (fun k : ℕ => (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) + 1 : ℝ) ^ 2))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) atTop (nhds 0) := by
        apply tendsto_const_nhds.div_atTop
        have hlin : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 1) atTop atTop :=
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
            tendsto_const_nhds)
        exact tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp hlin
      refine h0.congr fun k => ?_
      rw [(even_two_mul k).neg_one_pow]
      push_cast; rfl
    have := h_even_tend.add hterm
    rw [add_zero] at this
    refine this.congr fun k => ?_
    rw [Finset.sum_range_succ]
  rw [Metric.tendsto_atTop] at h_even_tend h_odd_tend ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := h_even_tend ε hε
  obtain ⟨N2, hN2⟩ := h_odd_tend ε hε
  refine ⟨2 * max N1 N2, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    exact hN1 k (by omega)
  · exact hN2 k (by omega)

/-! ### Section 3: Divisor-Weighted Lambert Sums L(s) and L1(s) -/

private lemma hasSum_nat_succ_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun b : ℕ => ((b + 1 : ℕ) : ℝ) * r ^ (b + 1)) (r / (1 - r) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun b => by positivity)]
  have h1r : 1 - r ≠ 0 := by linarith
  have hpart : ∀ N : ℕ,
      ∑ b ∈ Finset.range N, ((b + 1 : ℕ) : ℝ) * r ^ (b + 1) =
        (r - ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) + (N : ℝ) * r ^ (N + 2)) / (1 - r) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp [h1r]
      ring
  simp_rw [hpart]
  have hlim_nr : Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) atTop (nhds 0) := by
    rcases hr0.eq_or_lt with rfl | hrpos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      simp [zero_pow (by omega : N ≠ 0)]
    · have hinv : 1 < r⁻¹ := one_lt_inv₀ hrpos |>.mpr hr1
      have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hinv
      refine h.congr fun N => ?_
      rw [pow_one, inv_pow, div_inv_eq_mul]
  have hlim1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * r ^ (N + 1)) atTop (nhds 0) :=
    hlim_nr.comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 2)) atTop (nhds 0) := by
    have h := hlim_nr.mul_const (r ^ 2)
    rw [zero_mul] at h
    refine h.congr fun N => ?_
    rw [pow_add]; ring
  have hnum : Tendsto (fun N : ℕ => r - ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) + (N : ℝ) * r ^ (N + 2))
      atTop (nhds r) := by
    simpa using (tendsto_const_nhds.sub hlim1).add hlim2
  exact hnum.div_const ((1 - r) ^ 2)

private lemma hasSum_exp_geom {u : ℝ} (hu : 0 < u) :
    HasSum (fun b : ℕ => Real.exp (-u * ((b + 1 : ℕ) : ℝ))) (1 / (Real.exp u - 1)) := by
  set r : ℝ := Real.exp (-u)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have hval : r * (1 - r)⁻¹ = 1 / (Real.exp u - 1) := by
    have hpos : 0 < Real.exp u := Real.exp_pos u
    have hsub : Real.exp u - 1 ≠ 0 := by linarith [Real.add_one_le_exp u]
    dsimp [r]
    rw [Real.exp_neg]
    field_simp [hpos.ne', hsub]
  rw [hval] at hgeom
  refine hgeom.congr_fun fun b => ?_
  dsimp [r]
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; push_cast; ring

private lemma hasSum_nat_mul_exp_geom {u : ℝ} (hu : 0 < u) :
    HasSum (fun b : ℕ => ((b + 1 : ℕ) : ℝ) * Real.exp (-u * ((b + 1 : ℕ) : ℝ)))
      (Real.exp u / (Real.exp u - 1) ^ 2) := by
  set r : ℝ := Real.exp (-u)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := hasSum_nat_succ_mul_geometric hr0 hr1
  have hval : r / (1 - r) ^ 2 = Real.exp u / (Real.exp u - 1) ^ 2 := by
    have hpos : 0 < Real.exp u := Real.exp_pos u
    have hsub : Real.exp u - 1 ≠ 0 := by linarith [Real.add_one_le_exp u]
    dsimp [r]
    rw [Real.exp_neg]
    field_simp [hpos.ne', hsub]
  rw [hval] at hgeom
  refine hgeom.congr_fun fun b => ?_
  dsimp [r]
  rw [← Real.exp_nat_mul]
  congr 2; push_cast; ring

private lemma tsum_divisors_mul_eq_tsum_prod {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hsum : Summable (fun p : ℕ × ℕ => f ((p.1 + 1) * (p.2 + 1)))) :
    Summable (fun m : ℕ => ((m + 1).divisors.card : ℝ) * f (m + 1)) ∧
    (∑' m : ℕ, ((m + 1).divisors.card : ℝ) * f (m + 1)) =
      ∑' a : ℕ, ∑' b : ℕ, f ((a + 1) * (b + 1)) := by
  let φ : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
  have hfiber : ∀ m : ℕ,
      (∑' x : {p : ℕ × ℕ // φ p = m}, f ((x.1.1 + 1) * (x.1.2 + 1))) =
        ((m + 1).divisors.card : ℝ) * f (m + 1) := by
    intro m
    let e : (m + 1).divisors ≃ {p : ℕ × ℕ // φ p = m} :=
      { toFun := fun d => ⟨(d.1 - 1, (m + 1) / d.1 - 1), by
          have hd := Nat.mem_divisors.mp d.2
          have hd_pos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos m)
          have hq_pos : 0 < (m + 1) / d.1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hd.1) hd_pos
          dsimp [φ]
          rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hd.1]
          omega⟩
        invFun := fun x => ⟨x.1.1 + 1, by
          have hx : (x.1.1 + 1) * (x.1.2 + 1) - 1 = m := x.2
          have hmul : (x.1.1 + 1) * (x.1.2 + 1) = m + 1 := by
            have : 1 ≤ (x.1.1 + 1) * (x.1.2 + 1) := by nlinarith
            omega
          exact Nat.mem_divisors.mpr ⟨⟨x.1.2 + 1, hmul.symm⟩, Nat.succ_ne_zero m⟩⟩
        left_inv := fun d => by
          ext
          have hd := Nat.mem_divisors.mp d.2
          have hd_pos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos m)
          exact Nat.sub_add_cancel hd_pos
        right_inv := fun x => by
          ext
          · simp
          · simp only
            have hx : (x.1.1 + 1) * (x.1.2 + 1) - 1 = m := x.2
            have hmul : (x.1.1 + 1) * (x.1.2 + 1) = m + 1 := by
              have : 1 ≤ (x.1.1 + 1) * (x.1.2 + 1) := by nlinarith
              omega
            rw [← hmul, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
            omega }
    have hval : ∀ x : {p : ℕ × ℕ // φ p = m}, f ((x.1.1 + 1) * (x.1.2 + 1)) = f (m + 1) := by
      intro x
      have hx : (x.1.1 + 1) * (x.1.2 + 1) - 1 = m := x.2
      have hmul : (x.1.1 + 1) * (x.1.2 + 1) = m + 1 := by
        have : 1 ≤ (x.1.1 + 1) * (x.1.2 + 1) := by nlinarith
        omega
      rw [hmul]
    simp_rw [hval]
    rw [← Equiv.tsum_eq e]
    simp [tsum_fintype]
  let g_sig : (Σ m : ℕ, {p : ℕ × ℕ // φ p = m}) → ℝ :=
    fun x => f ((x.2.1.1 + 1) * (x.2.1.2 + 1))
  have hsum_sig : Summable g_sig :=
    (Equiv.sigmaFiberEquiv φ).summable_iff.mpr hsum
  have hsig_split := (summable_sigma_of_nonneg (f := g_sig) (fun x => hf _)).mp hsum_sig
  have h1 : Summable (fun m : ℕ => ((m + 1).divisors.card : ℝ) * f (m + 1)) := by
    simpa only [g_sig, hfiber] using hsig_split.2
  have h2 : (∑' m : ℕ, ((m + 1).divisors.card : ℝ) * f (m + 1)) =
      ∑' p : ℕ × ℕ, f ((p.1 + 1) * (p.2 + 1)) := by
    have hsig_eq : (∑' x, g_sig x) = ∑' m, ∑' x, g_sig ⟨m, x⟩ :=
      hsum_sig.tsum_sigma' hsig_split.1
    calc (∑' m : ℕ, ((m + 1).divisors.card : ℝ) * f (m + 1))
        = ∑' m : ℕ, ∑' x : {p : ℕ × ℕ // φ p = m}, g_sig ⟨m, x⟩ := by
          refine tsum_congr fun m => (hfiber m).symm
      _ = ∑' x, g_sig x := hsig_eq.symm
      _ = ∑' p : ℕ × ℕ, f ((p.1 + 1) * (p.2 + 1)) :=
          (Equiv.sigmaFiberEquiv φ).tsum_eq (fun p => f ((p.1 + 1) * (p.2 + 1)))
  have hprod_inner : ∀ a : ℕ, Summable (fun b : ℕ => f ((a + 1) * (b + 1))) :=
    ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => f ((p.1 + 1) * (p.2 + 1)))
      (fun p => hf _)).mp hsum).1
  exact ⟨h1, h2.trans (hsum.tsum_prod' hprod_inner)⟩

private noncomputable def L (s : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1).divisors.card : ℝ) * Real.exp (-s * ((m + 1 : ℕ) : ℝ))

private noncomputable def L1 (s : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ) *
    Real.exp (-s * ((m + 1 : ℕ) : ℝ))

private lemma L_nonneg (s : ℝ) : 0 ≤ L s :=
  tsum_nonneg fun _ => by positivity

private lemma L1_nonneg (s : ℝ) : 0 ≤ L1 s :=
  tsum_nonneg fun _ => by positivity

private lemma summable_L_terms {s : ℝ} (hs : 0 < s) :
    Summable (fun a : ℕ => 1 / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1)) := by
  set c : ℝ := 1 / (1 - Real.exp (-s))
  have h1ms : 0 < 1 - Real.exp (-s) := by
    have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hgeom : Summable (fun a : ℕ => (c * Real.exp (-s)) * (Real.exp (-s)) ^ a) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) hgeom
  · have : 0 < s * ((a + 1 : ℕ) : ℝ) := by positivity
    have : 0 < Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1 := by
      linarith [Real.add_one_le_exp (s * ((a + 1 : ℕ) : ℝ))]
    positivity
  · set u : ℝ := s * ((a + 1 : ℕ) : ℝ)
    have hu : s ≤ u := by
      have : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
      dsimp [u]; nlinarith
    have hexp_le : Real.exp (-u) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    have hden : 1 - Real.exp (-s) ≤ 1 - Real.exp (-u) := by linarith
    have hpos_d : 0 < Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have heq1 : 1 / (Real.exp u - 1) = Real.exp (-u) / (1 - Real.exp (-u)) := by
      have h1 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [div_eq_div_iff hpos_d.ne' (by linarith)]
      nlinarith
    have heq2 : (c * Real.exp (-s)) * (Real.exp (-s)) ^ a = Real.exp (-u) / (1 - Real.exp (-s)) := by
      dsimp [c, u]
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      have : -s + (a : ℝ) * -s = -(s * ((a + 1 : ℕ) : ℝ)) := by push_cast; ring
      rw [this]; ring
    rw [heq1, heq2]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le h1ms hden

private lemma summable_exp_prod {s : ℝ} (hs : 0 < s) :
    Summable (fun p : ℕ × ℕ => Real.exp (-s * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ))) := by
  have hinner : ∀ a : ℕ,
      HasSum (fun b : ℕ => Real.exp (-s * (((a + 1) * (b + 1) : ℕ) : ℝ)))
        (1 / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1)) := by
    intro a
    refine (hasSum_exp_geom (by positivity : 0 < s * ((a + 1 : ℕ) : ℝ))).congr_fun fun b => ?_
    congr 1; push_cast; ring
  rw [summable_prod_of_nonneg (fun p => (Real.exp_pos _).le)]
  refine ⟨fun a => (hinner a).summable, ?_⟩
  simpa only [(hinner _).tsum_eq] using summable_L_terms hs

private lemma summable_L {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℕ => ((m + 1).divisors.card : ℝ) * Real.exp (-s * ((m + 1 : ℕ) : ℝ))) :=
  (tsum_divisors_mul_eq_tsum_prod (f := fun n => Real.exp (-s * (n : ℝ)))
    (fun _ => (Real.exp_pos _).le) (summable_exp_prod hs)).1

private lemma L_eq_tsum {s : ℝ} (hs : 0 < s) :
    L s = ∑' a : ℕ, 1 / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) := by
  have h := (tsum_divisors_mul_eq_tsum_prod (f := fun n => Real.exp (-s * (n : ℝ)))
    (fun _ => (Real.exp_pos _).le) (summable_exp_prod hs)).2
  dsimp [L]
  rw [h]
  refine tsum_congr fun a => ?_
  have hinner : HasSum (fun b : ℕ => Real.exp (-s * (((a + 1) * (b + 1) : ℕ) : ℝ)))
      (1 / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1)) := by
    refine (hasSum_exp_geom (by positivity : 0 < s * ((a + 1 : ℕ) : ℝ))).congr_fun fun b => ?_
    congr 1; push_cast; ring
  exact hinner.tsum_eq

private lemma L_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    L s ≤ (1 / s) * (Real.log (1 / s) + 3) := by
  rw [L_eq_tsum hs0]
  set N : ℕ := ⌊1 / s⌋₊
  have hN_pos : 1 ≤ N := Nat.le_floor (by simpa using one_le_one_div hs0 hs1)
  have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hN_gt : 1 / s < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
  have hsum := summable_L_terms hs0
  rw [← hsum.sum_add_tsum_nat_add N]
  have hhead : ∑ a ∈ Finset.range N, 1 / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ≤
      (1 / s) * (1 + Real.log (1 / s)) := by
    calc ∑ a ∈ Finset.range N, 1 / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1)
        ≤ ∑ a ∈ Finset.range N, 1 / (s * ((a + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => inv_exp_sub_one_le (by positivity)
      _ = (1 / s) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk; simp [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
          · intro a ha; simp only [Finset.mem_range] at ha
            exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Icc] at hk
            have hk1 : k - 1 + 1 = k := by omega
            rw [hk1]; ring
      _ ≤ (1 / s) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_log N hN_pos) (by positivity)
      _ ≤ (1 / s) * (1 + Real.log (1 / s)) := by gcongr
  have htail : (∑' a : ℕ, 1 / (Real.exp (s * (((a + N) + 1 : ℕ) : ℝ)) - 1)) ≤ 2 / s := by
    have hgeom : Summable (fun a : ℕ => 2 * Real.exp (-s * (((a + N) + 1 : ℕ) : ℝ))) := by
      have h := (summable_geometric_of_lt_one (Real.exp_pos (-s)).le
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (2 * Real.exp (-s * ((N + 1 : ℕ) : ℝ)))
      refine h.congr fun a => ?_
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; push_cast; ring
    have hle : (∑' a : ℕ, 1 / (Real.exp (s * (((a + N) + 1 : ℕ) : ℝ)) - 1)) ≤
        ∑' a : ℕ, 2 * Real.exp (-s * (((a + N) + 1 : ℕ) : ℝ)) := by
      refine Summable.tsum_le_tsum (fun a => ?_) ((summable_nat_add_iff N).mpr hsum) hgeom
      have hu : 1 ≤ s * (((a + N) + 1 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) + 1 ≤ (((a + N) + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : 1 < s * ((N : ℝ) + 1) := by
          have := mul_lt_mul_of_pos_left hN_gt hs0
          rwa [mul_one_div_cancel hs0.ne'] at this
        nlinarith
      have := inv_exp_sub_one_le_two_exp hu
      simpa [neg_mul] using this
    have hval : (∑' a : ℕ, 2 * Real.exp (-s * (((a + N) + 1 : ℕ) : ℝ))) ≤ 2 / s := by
      have heq : (fun a : ℕ => 2 * Real.exp (-s * (((a + N) + 1 : ℕ) : ℝ))) =
          fun a : ℕ => (2 * Real.exp (-s * ((N + 1 : ℕ) : ℝ))) * (Real.exp (-s)) ^ a := by
        ext a; rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos (-s)).le
        (Real.exp_lt_one_iff.mpr (by linarith))]
      have h1 : Real.exp (-s * ((N + 1 : ℕ) : ℝ)) ≤ Real.exp (-s) := by
        apply Real.exp_le_exp.mpr
        have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        nlinarith
      have h2 : 2 * Real.exp (-s * ((N + 1 : ℕ) : ℝ)) * (1 - Real.exp (-s))⁻¹ ≤
          2 * Real.exp (-s) * (1 - Real.exp (-s))⁻¹ := by
        have hpos : 0 < 1 - Real.exp (-s) := by
          have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          linarith
        gcongr
      have h3 : 2 * Real.exp (-s) * (1 - Real.exp (-s))⁻¹ = 2 * (1 / (Real.exp s - 1)) := by
        have hpos : 0 < Real.exp s := Real.exp_pos s
        have hsub : Real.exp s - 1 ≠ 0 := by linarith [Real.add_one_le_exp s]
        rw [Real.exp_neg]
        field_simp [hpos.ne', hsub]
      have h4 := inv_exp_sub_one_le hs0
      have h5 : 2 * (1 / (Real.exp s - 1)) ≤ 2 / s := by
        calc 2 * (1 / (Real.exp s - 1)) ≤ 2 * (1 / s) := by linarith
          _ = 2 / s := by ring
      linarith
    linarith
  have hcomb : (1 / s) * (1 + Real.log (1 / s)) + 2 / s = (1 / s) * (Real.log (1 / s) + 3) := by
    ring
  linarith

private lemma L_ge {s : ℝ} (hs0 : 0 < s) :
    (1 / s) * (Real.log (1 / s) - 1) ≤ L s := by
  rw [L_eq_tsum hs0]
  set N : ℕ := ⌊1 / s⌋₊
  have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hN_gt : 1 / s < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
  have hsum := summable_L_terms hs0
  have hge_part : ∑ a ∈ Finset.range N, 1 / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ≤
      ∑' a : ℕ, 1 / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) :=
    hsum.sum_le_tsum (Finset.range N) (fun a _ => by
      have : 0 < s * ((a + 1 : ℕ) : ℝ) := by positivity
      have : 0 < Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1 := by
        linarith [Real.add_one_le_exp (s * ((a + 1 : ℕ) : ℝ))]
      positivity)
  have hhead : (1 / s) * (Real.log (1 / s) - 1) ≤
      ∑ a ∈ Finset.range N, 1 / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) := by
    calc (1 / s) * (Real.log (1 / s) - 1)
        ≤ (1 / s) * Real.log ((N : ℝ) + 1) - (N : ℝ) := by
          have hlog : Real.log (1 / s) ≤ Real.log ((N : ℝ) + 1) :=
            Real.log_le_log (by positivity) hN_gt.le
          have hmul : (1 / s) * Real.log (1 / s) ≤ (1 / s) * Real.log ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          linarith
      _ ≤ (1 / s) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) - (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left (harmonic_ge_log N) (by positivity : (0 : ℝ) ≤ 1 / s)
          linarith
      _ = ∑ a ∈ Finset.range N, (1 / (s * ((a + 1 : ℕ) : ℝ)) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk; simp [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
          · intro a ha; simp only [Finset.mem_range] at ha
            exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Icc] at hk
            have hk1 : k - 1 + 1 = k := by omega
            rw [hk1]; ring
      _ ≤ ∑ a ∈ Finset.range N, 1 / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) :=
          Finset.sum_le_sum fun a _ => inv_exp_sub_one_ge (by positivity)
  linarith

private lemma summable_L1_terms {s : ℝ} (hs : 0 < s) :
    Summable (fun a : ℕ => ((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
      (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2) := by
  set c : ℝ := 1 / (1 - Real.exp (-s)) ^ 2
  have h1ms : 0 < 1 - Real.exp (-s) := by
    have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hgeom : Summable (fun a : ℕ =>
      c * (((a + 1 : ℕ) : ℝ) * Real.exp (-s * ((a + 1 : ℕ) : ℝ)))) :=
    (hasSum_nat_mul_exp_geom hs).summable.mul_left c
  refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) hgeom
  · have : 0 < s * ((a + 1 : ℕ) : ℝ) := by positivity
    have : 0 < Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1 := by
      linarith [Real.add_one_le_exp (s * ((a + 1 : ℕ) : ℝ))]
    positivity
  · set u : ℝ := s * ((a + 1 : ℕ) : ℝ)
    have hu : s ≤ u := by
      have : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
      dsimp [u]; nlinarith
    have hexp_le : Real.exp (-u) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    have hden : (1 - Real.exp (-s)) ^ 2 ≤ (1 - Real.exp (-u)) ^ 2 :=
      pow_le_pow_left₀ h1ms.le (by linarith) 2
    have hpos_d : 0 < Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have heq1 : Real.exp u / (Real.exp u - 1) ^ 2 = Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 := by
      have hpos_e : 0 < Real.exp u := Real.exp_pos u
      rw [Real.exp_neg]
      field_simp [hpos_e.ne', hpos_d.ne', (show (1 : ℝ) - (Real.exp u)⁻¹ ≠ 0 by
        rw [← Real.exp_neg]; linarith)]
    have hle1 : Real.exp u / (Real.exp u - 1) ^ 2 ≤ c * Real.exp (-u) := by
      rw [heq1]
      dsimp [c]
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos h1ms) hden
    have hmul := mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg (a + 1))
    have heq_l : ((a + 1 : ℕ) : ℝ) * (Real.exp u / (Real.exp u - 1) ^ 2) =
        ((a + 1 : ℕ) : ℝ) * Real.exp u / (Real.exp u - 1) ^ 2 := by ring
    have heq_r : ((a + 1 : ℕ) : ℝ) * (c * Real.exp (-u)) =
        c * (((a + 1 : ℕ) : ℝ) * Real.exp (-s * ((a + 1 : ℕ) : ℝ))) := by
      dsimp [u]; rw [neg_mul]; ring
    linarith

private lemma summable_mul_exp_prod {s : ℝ} (hs : 0 < s) :
    Summable (fun p : ℕ × ℕ => (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) *
      Real.exp (-s * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ))) := by
  have hinner : ∀ a : ℕ,
      HasSum (fun b : ℕ => (((a + 1) * (b + 1) : ℕ) : ℝ) *
          Real.exp (-s * (((a + 1) * (b + 1) : ℕ) : ℝ)))
        (((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
          (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2) := by
    intro a
    have h := (hasSum_nat_mul_exp_geom (by positivity : 0 < s * ((a + 1 : ℕ) : ℝ))).mul_left
      ((a + 1 : ℕ) : ℝ)
    have hval : ((a + 1 : ℕ) : ℝ) * (Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
        (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2) =
        ((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
        (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2 := by ring
    rw [hval] at h
    refine h.congr_fun fun b => ?_
    push_cast; ring_nf
  rw [summable_prod_of_nonneg (fun p => by positivity)]
  refine ⟨fun a => (hinner a).summable, ?_⟩
  simpa only [(hinner _).tsum_eq] using summable_L1_terms hs

private lemma summable_L1 {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ) *
      Real.exp (-s * ((m + 1 : ℕ) : ℝ))) := by
  have h := (tsum_divisors_mul_eq_tsum_prod (f := fun n => (n : ℝ) * Real.exp (-s * (n : ℝ)))
    (fun _ => by positivity) (summable_mul_exp_prod hs)).1
  refine h.congr fun m => by ring

private lemma L1_eq_tsum {s : ℝ} (hs : 0 < s) :
    L1 s = ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
      (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2 := by
  have h := (tsum_divisors_mul_eq_tsum_prod (f := fun n => (n : ℝ) * Real.exp (-s * (n : ℝ)))
    (fun _ => by positivity) (summable_mul_exp_prod hs)).2
  have hL1 : L1 s = ∑' m : ℕ, ((m + 1).divisors.card : ℝ) *
      (((m + 1 : ℕ) : ℝ) * Real.exp (-s * ((m + 1 : ℕ) : ℝ))) := by
    dsimp [L1]; refine tsum_congr fun m => by ring
  rw [hL1, h]
  refine tsum_congr fun a => ?_
  have hinner : HasSum (fun b : ℕ => (((a + 1) * (b + 1) : ℕ) : ℝ) *
      Real.exp (-s * (((a + 1) * (b + 1) : ℕ) : ℝ)))
      (((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
        (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2) := by
    have h1 := (hasSum_nat_mul_exp_geom (by positivity : 0 < s * ((a + 1 : ℕ) : ℝ))).mul_left
      ((a + 1 : ℕ) : ℝ)
    have hval : ((a + 1 : ℕ) : ℝ) * (Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
        (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2) =
        ((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
        (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2 := by ring
    rw [hval] at h1
    refine h1.congr_fun fun b => ?_
    push_cast; ring_nf
  exact hinner.tsum_eq

private lemma L1_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    L1 s ≤ (1 / s ^ 2) * (Real.log (1 / s) + 5) := by
  rw [L1_eq_tsum hs0]
  set N : ℕ := ⌊1 / s⌋₊
  have hN_pos : 1 ≤ N := Nat.le_floor (by simpa using one_le_one_div hs0 hs1)
  have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hN_gt : 1 / s < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
  have hsum := summable_L1_terms hs0
  rw [← hsum.sum_add_tsum_nat_add N]
  have hhead : ∑ a ∈ Finset.range N, ((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
      (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2 ≤
      (1 / s ^ 2) * (1 + Real.log (1 / s)) := by
    calc ∑ a ∈ Finset.range N, ((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
          (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2
        ≤ ∑ a ∈ Finset.range N, ((a + 1 : ℕ) : ℝ) * (1 / (s * ((a + 1 : ℕ) : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (exp_div_sq_exp_sub_one_le (by positivity))
            (Nat.cast_nonneg _)
      _ = (1 / s ^ 2) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk; simp [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
          · intro a ha; simp only [Finset.mem_range] at ha
            exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Icc] at hk
            have hk1 : k - 1 + 1 = k := by omega
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hk1]
            field_simp [hs0.ne', hk_ne]
      _ ≤ (1 / s ^ 2) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_log N hN_pos) (by positivity)
      _ ≤ (1 / s ^ 2) * (1 + Real.log (1 / s)) := by gcongr
  have htail : (∑' a : ℕ, (((a + N) + 1 : ℕ) : ℝ) *
      Real.exp (s * (((a + N) + 1 : ℕ) : ℝ)) /
      (Real.exp (s * (((a + N) + 1 : ℕ) : ℝ)) - 1) ^ 2) ≤ 4 / s ^ 2 := by
    have hsum_tail : Summable (fun a : ℕ => (((a + N) + 1 : ℕ) : ℝ) *
        Real.exp (s * (((a + N) + 1 : ℕ) : ℝ)) /
        (Real.exp (s * (((a + N) + 1 : ℕ) : ℝ)) - 1) ^ 2) :=
      (summable_nat_add_iff (f := fun a : ℕ => ((a + 1 : ℕ) : ℝ) *
        Real.exp (s * ((a + 1 : ℕ) : ℝ)) / (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2) N).mpr hsum
    have hgeom_base : Summable (fun a : ℕ => (((a + N) + 1 : ℕ) : ℝ) *
        Real.exp (-s * (((a + N) + 1 : ℕ) : ℝ))) :=
      (summable_nat_add_iff (f := fun b : ℕ => ((b + 1 : ℕ) : ℝ) *
        Real.exp (-s * ((b + 1 : ℕ) : ℝ))) N).mpr (hasSum_nat_mul_exp_geom hs0).summable
    have hgeom : Summable (fun a : ℕ => 4 * ((((a + N) + 1 : ℕ) : ℝ) *
        Real.exp (-s * (((a + N) + 1 : ℕ) : ℝ)))) :=
      hgeom_base.mul_left 4
    have hle : (∑' a : ℕ, (((a + N) + 1 : ℕ) : ℝ) *
        Real.exp (s * (((a + N) + 1 : ℕ) : ℝ)) /
        (Real.exp (s * (((a + N) + 1 : ℕ) : ℝ)) - 1) ^ 2) ≤
        ∑' a : ℕ, 4 * ((((a + N) + 1 : ℕ) : ℝ) *
        Real.exp (-s * (((a + N) + 1 : ℕ) : ℝ))) := by
      refine Summable.tsum_le_tsum (fun a => ?_) hsum_tail hgeom
      have hu : 1 ≤ s * (((a + N) + 1 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) + 1 ≤ (((a + N) + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : 1 < s * ((N : ℝ) + 1) := by
          have := mul_lt_mul_of_pos_left hN_gt hs0
          rwa [mul_one_div_cancel hs0.ne'] at this
        nlinarith
      have h1 := exp_div_sq_exp_sub_one_le_four_exp hu
      rw [mul_div_assoc]
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg ((a + N) + 1))
      have heq : (((a + N) + 1 : ℕ) : ℝ) * (4 * Real.exp (-(s * (((a + N) + 1 : ℕ) : ℝ)))) =
          4 * ((((a + N) + 1 : ℕ) : ℝ) * Real.exp (-s * (((a + N) + 1 : ℕ) : ℝ))) := by
        rw [neg_mul]; ring
      linarith
    have htail_le_all : (∑' a : ℕ, (((a + N) + 1 : ℕ) : ℝ) *
        Real.exp (-s * (((a + N) + 1 : ℕ) : ℝ))) ≤
        ∑' b : ℕ, ((b + 1 : ℕ) : ℝ) * Real.exp (-s * ((b + 1 : ℕ) : ℝ)) := by
      have hsum_all := (hasSum_nat_mul_exp_geom hs0).summable
      rw [← hsum_all.sum_add_tsum_nat_add N]
      have hnonneg : 0 ≤ ∑ b ∈ Finset.range N, ((b + 1 : ℕ) : ℝ) *
          Real.exp (-s * ((b + 1 : ℕ) : ℝ)) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hall : (∑' b : ℕ, ((b + 1 : ℕ) : ℝ) * Real.exp (-s * ((b + 1 : ℕ) : ℝ))) ≤ 1 / s ^ 2 := by
      rw [(hasSum_nat_mul_exp_geom hs0).tsum_eq]
      exact exp_div_sq_exp_sub_one_le hs0
    calc (∑' a : ℕ, (((a + N) + 1 : ℕ) : ℝ) *
          Real.exp (s * (((a + N) + 1 : ℕ) : ℝ)) /
          (Real.exp (s * (((a + N) + 1 : ℕ) : ℝ)) - 1) ^ 2)
        ≤ 4 * (∑' a : ℕ, (((a + N) + 1 : ℕ) : ℝ) *
          Real.exp (-s * (((a + N) + 1 : ℕ) : ℝ))) := by
          rwa [tsum_mul_left] at hle
      _ ≤ 4 * (1 / s ^ 2) := mul_le_mul_of_nonneg_left (le_trans htail_le_all hall) (by norm_num)
      _ = 4 / s ^ 2 := by ring
  have hcomb : (1 / s ^ 2) * (1 + Real.log (1 / s)) + 4 / s ^ 2 =
      (1 / s ^ 2) * (Real.log (1 / s) + 5) := by ring
  linarith

private lemma L1_ge {s : ℝ} (hs0 : 0 < s) :
    (1 / s ^ 2) * (Real.log (1 / s) - 1) ≤ L1 s := by
  rw [L1_eq_tsum hs0]
  set N : ℕ := ⌊1 / s⌋₊
  have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hN_gt : 1 / s < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
  have hsum := summable_L1_terms hs0
  have hge_part : ∑ a ∈ Finset.range N, ((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
      (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2 ≤
      ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
      (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2 :=
    hsum.sum_le_tsum (Finset.range N) (fun a _ => by
      have : 0 < s * ((a + 1 : ℕ) : ℝ) := by positivity
      have : 0 < Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1 := by
        linarith [Real.add_one_le_exp (s * ((a + 1 : ℕ) : ℝ))]
      positivity)
  have hhead : (1 / s ^ 2) * (Real.log (1 / s) - 1) ≤
      ∑ a ∈ Finset.range N, ((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
      (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2 := by
    calc (1 / s ^ 2) * (Real.log (1 / s) - 1)
        ≤ (1 / s ^ 2) * Real.log ((N : ℝ) + 1) - (N : ℝ) / s := by
          have hlog : Real.log (1 / s) ≤ Real.log ((N : ℝ) + 1) :=
            Real.log_le_log (by positivity) hN_gt.le
          have hmul : (1 / s ^ 2) * Real.log (1 / s) ≤ (1 / s ^ 2) * Real.log ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          have hNdiv : (N : ℝ) / s ≤ 1 / s ^ 2 := by
            have := div_le_div_of_nonneg_right hN_le hs0.le
            have heq : (1 / s) / s = 1 / s ^ 2 := by field_simp
            linarith
          linarith
      _ ≤ (1 / s ^ 2) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) - (N : ℝ) / s := by
          have := mul_le_mul_of_nonneg_left (harmonic_ge_log N) (by positivity : (0 : ℝ) ≤ 1 / s ^ 2)
          linarith
      _ = ∑ a ∈ Finset.range N, ((a + 1 : ℕ) : ℝ) *
          (1 / (s * ((a + 1 : ℕ) : ℝ)) ^ 2 - 1 / (s * ((a + 1 : ℕ) : ℝ))) := by
          have hterm : ∀ a : ℕ, ((a + 1 : ℕ) : ℝ) *
              (1 / (s * ((a + 1 : ℕ) : ℝ)) ^ 2 - 1 / (s * ((a + 1 : ℕ) : ℝ))) =
              (1 / s ^ 2) * (1 / ((a + 1 : ℕ) : ℝ)) - 1 / s := by
            intro a
            have ha_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hs0.ne', ha_ne]
          simp_rw [hterm]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            show (N : ℝ) * (1 / s) = (N : ℝ) / s by ring]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk; simp [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
          · intro a ha; simp only [Finset.mem_range] at ha
            exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Icc] at hk
            have hk1 : k - 1 + 1 = k := by omega
            rw [hk1]
      _ ≤ ∑ a ∈ Finset.range N, ((a + 1 : ℕ) : ℝ) * Real.exp (s * ((a + 1 : ℕ) : ℝ)) /
          (Real.exp (s * ((a + 1 : ℕ) : ℝ)) - 1) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (exp_div_sq_exp_sub_one_ge (by positivity))
            (Nat.cast_nonneg _)
  linarith

/-! ### Section 4: Asymptotics and Tail Bounds for F(t) and G(t) -/

private noncomputable def F (t : ℝ) : ℝ :=
  ∑' m : ℕ, 2 * ((m + 1).divisors.card : ℝ) * Real.log (1 + Real.exp (-t * ((m + 1 : ℕ) : ℝ)))

private noncomputable def G (t : ℝ) : ℝ :=
  ∑' m : ℕ, 2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ) /
    (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ)))

private lemma summable_F {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => 2 * ((m + 1).divisors.card : ℝ) *
      Real.log (1 + Real.exp (-t * ((m + 1 : ℕ) : ℝ)))) := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) ((summable_L ht).mul_left 2)
  · have h1 : 0 ≤ Real.log (1 + Real.exp (-t * ((m + 1 : ℕ) : ℝ))) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-t * ((m + 1 : ℕ) : ℝ))])
    positivity
  · have hlog : Real.log (1 + Real.exp (-t * ((m + 1 : ℕ) : ℝ))) ≤
        Real.exp (-t * ((m + 1 : ℕ) : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-t * ((m + 1 : ℕ) : ℝ)))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * ((m + 1).divisors.card : ℝ))
    linarith

private lemma summable_G {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => 2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ) /
      (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ)))) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) ((summable_L1 ht).mul_left 2)
  have h1 : 1 / (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ))) ≤ Real.exp (-t * ((m + 1 : ℕ) : ℝ)) := by
    rw [div_le_iff₀ (by positivity), neg_mul, Real.exp_neg]
    have hpos : 0 < Real.exp (t * ((m + 1 : ℕ) : ℝ)) := Real.exp_pos _
    have : (Real.exp (t * ((m + 1 : ℕ) : ℝ)))⁻¹ * (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ))) =
        (Real.exp (t * ((m + 1 : ℕ) : ℝ)))⁻¹ + 1 := by field_simp
    rw [this]
    have : 0 < (Real.exp (t * ((m + 1 : ℕ) : ℝ)))⁻¹ := inv_pos.mpr hpos
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1
    (by positivity : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ))
  have hlhs : 2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ) *
      (1 / (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ)))) =
      2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ) /
      (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ))) := by ring
  have hrhs : 2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ) *
      Real.exp (-t * ((m + 1 : ℕ) : ℝ)) =
      2 * (((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ) *
      Real.exp (-t * ((m + 1 : ℕ) : ℝ))) := by ring
  linarith

private lemma tendsto_log_one_div_atTop :
    Tendsto (fun t : ℝ => Real.log (1 / t)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hinv : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  exact Real.tendsto_log_atTop.comp hinv

private lemma L_mul_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => L (c * t) / (Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / c)) := by
  have hlo : Tendsto (fun t : ℝ => (1 / c) * (1 - (Real.log c + 1) / Real.log (1 / t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / c)) := by
    have h0 : Tendsto (fun t : ℝ => (Real.log c + 1) / Real.log (1 / t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_one_div_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (1 / c)
  have hhi : Tendsto (fun t : ℝ => (1 / c) * (1 + (3 - Real.log c) / Real.log (1 / t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / c)) := by
    have h0 : Tendsto (fun t : ℝ => (3 - Real.log c) / Real.log (1 / t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_one_div_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).const_mul (1 / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / c) (1 / 2))] with t ht htoo
    have ht0 : 0 < t := ht
    have hct0 : 0 < c * t := mul_pos hc ht0
    have ht_half : t < 1 / 2 := lt_of_lt_of_le htoo.2 (min_le_right _ _)
    have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by
      rw [one_lt_div ht0]; linarith)
    have hlog_split : Real.log (1 / (c * t)) = Real.log (1 / t) - Real.log c := by
      rw [show 1 / (c * t) = (1 / t) / c by field_simp,
        Real.log_div (by positivity) hc.ne']
    have hge := L_ge hct0
    rw [hlog_split] at hge
    have hden : 0 < Real.log (1 / t) / t := div_pos hlog_pos ht0
    rw [le_div_iff₀ hden]
    have hlhs : (1 / c) * (1 - (Real.log c + 1) / Real.log (1 / t)) * (Real.log (1 / t) / t) =
        (1 / (c * t)) * (Real.log (1 / t) - Real.log c - 1) := by
      field_simp [hc.ne', ht0.ne', hlog_pos.ne']; ring
    linarith
  · filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / c) (1 / 2))] with t ht htoo
    have ht0 : 0 < t := ht
    have hct0 : 0 < c * t := mul_pos hc ht0
    have hct1 : c * t ≤ 1 := by
      have : t < 1 / c := lt_of_lt_of_le htoo.2 (min_le_left _ _)
      have := (lt_div_iff₀' hc).mp this
      linarith
    have ht_half : t < 1 / 2 := lt_of_lt_of_le htoo.2 (min_le_right _ _)
    have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by
      rw [one_lt_div ht0]; linarith)
    have hlog_split : Real.log (1 / (c * t)) = Real.log (1 / t) - Real.log c := by
      rw [show 1 / (c * t) = (1 / t) / c by field_simp,
        Real.log_div (by positivity) hc.ne']
    have hle := L_le hct0 hct1
    rw [hlog_split] at hle
    have hden : 0 < Real.log (1 / t) / t := div_pos hlog_pos ht0
    rw [div_le_iff₀ hden]
    have hrhs : (1 / c) * (1 + (3 - Real.log c) / Real.log (1 / t)) * (Real.log (1 / t) / t) =
        (1 / (c * t)) * (Real.log (1 / t) - Real.log c + 3) := by
      field_simp [hc.ne', ht0.ne', hlog_pos.ne']
      ring
    linarith

private lemma L1_mul_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => L1 (c * t) / (Real.log (1 / t) / t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / c ^ 2)) := by
  have hlo : Tendsto (fun t : ℝ => (1 / c ^ 2) * (1 - (Real.log c + 1) / Real.log (1 / t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / c ^ 2)) := by
    have h0 : Tendsto (fun t : ℝ => (Real.log c + 1) / Real.log (1 / t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_one_div_atTop
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (1 / c ^ 2)
    simpa only [sub_zero, mul_one] using h
  have hhi : Tendsto (fun t : ℝ => (1 / c ^ 2) * (1 + (5 - Real.log c) / Real.log (1 / t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / c ^ 2)) := by
    have h0 : Tendsto (fun t : ℝ => (5 - Real.log c) / Real.log (1 / t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_one_div_atTop
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).const_mul (1 / c ^ 2)
    simpa only [add_zero, mul_one] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / c) (1 / 2))] with t ht htoo
    have ht0 : 0 < t := ht
    have hct0 : 0 < c * t := mul_pos hc ht0
    have ht_half : t < 1 / 2 := lt_of_lt_of_le htoo.2 (min_le_right _ _)
    have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by
      rw [one_lt_div ht0]; linarith)
    have hlog_split : Real.log (1 / (c * t)) = Real.log (1 / t) - Real.log c := by
      rw [show 1 / (c * t) = (1 / t) / c by field_simp,
        Real.log_div (by positivity) hc.ne']
    have hge := L1_ge hct0
    rw [hlog_split] at hge
    have hden : 0 < Real.log (1 / t) / t ^ 2 := div_pos hlog_pos (sq_pos_of_pos ht0)
    rw [le_div_iff₀ hden]
    have hlhs : (1 / c ^ 2) * (1 - (Real.log c + 1) / Real.log (1 / t)) *
        (Real.log (1 / t) / t ^ 2) =
        (1 / (c * t) ^ 2) * (Real.log (1 / t) - Real.log c - 1) := by
      field_simp [hc.ne', ht0.ne', hlog_pos.ne']; ring
    linarith
  · filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / c) (1 / 2))] with t ht htoo
    have ht0 : 0 < t := ht
    have hct0 : 0 < c * t := mul_pos hc ht0
    have hct1 : c * t ≤ 1 := by
      have : t < 1 / c := lt_of_lt_of_le htoo.2 (min_le_left _ _)
      have := (lt_div_iff₀' hc).mp this
      linarith
    have ht_half : t < 1 / 2 := lt_of_lt_of_le htoo.2 (min_le_right _ _)
    have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by
      rw [one_lt_div ht0]; linarith)
    have hlog_split : Real.log (1 / (c * t)) = Real.log (1 / t) - Real.log c := by
      rw [show 1 / (c * t) = (1 / t) / c by field_simp,
        Real.log_div (by positivity) hc.ne']
    have hle := L1_le hct0 hct1
    rw [hlog_split] at hle
    have hden : 0 < Real.log (1 / t) / t ^ 2 := div_pos hlog_pos (sq_pos_of_pos ht0)
    rw [div_le_iff₀ hden]
    have hrhs : (1 / c ^ 2) * (1 + (5 - Real.log c) / Real.log (1 / t)) *
        (Real.log (1 / t) / t ^ 2) =
        (1 / (c * t) ^ 2) * (Real.log (1 / t) - Real.log c + 5) := by
      field_simp [hc.ne', ht0.ne', hlog_pos.ne']
      ring
    linarith

private lemma F_bracket {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (Even N → 2 * ∑ j ∈ Finset.range N,
      ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) ≤ F t) ∧
    (Odd N → F t ≤ 2 * ∑ j ∈ Finset.range N,
      ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t)) := by
  have hterm_sum : ∀ j ∈ Finset.range N,
      Summable (fun m : ℕ => 2 * ((m + 1).divisors.card : ℝ) *
        ((-1 : ℝ) ^ j * (Real.exp (-t * ((m + 1 : ℕ) : ℝ))) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) := by
    intro j _
    have h := (summable_L (by positivity : 0 < ((j + 1 : ℕ) : ℝ) * t)).mul_left
      (2 * ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)))
    refine h.congr fun m => ?_
    rw [← Real.exp_nat_mul]
    have hexp : ((j + 1 : ℕ) : ℝ) * (-t * ((m + 1 : ℕ) : ℝ)) =
        -(((j + 1 : ℕ) : ℝ) * t) * ((m + 1 : ℕ) : ℝ) := by ring
    rw [hexp]
    ring
  have hsum_eq : (∑' m : ℕ, ∑ j ∈ Finset.range N,
      2 * ((m + 1).divisors.card : ℝ) *
        ((-1 : ℝ) ^ j * (Real.exp (-t * ((m + 1 : ℕ) : ℝ))) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) =
      2 * ∑ j ∈ Finset.range N,
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) := by
    rw [Summable.tsum_finsetSum hterm_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [L]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [← Real.exp_nat_mul]
    have hexp : ((j + 1 : ℕ) : ℝ) * (-t * ((m + 1 : ℕ) : ℝ)) =
        -(((j + 1 : ℕ) : ℝ) * t) * ((m + 1 : ℕ) : ℝ) := by ring
    rw [hexp]; ring
  constructor
  · intro hEven
    rw [← hsum_eq]
    dsimp [F]
    refine Summable.tsum_le_tsum (fun m => ?_) (summable_sum hterm_sum) (summable_F ht)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := (log_one_add_alternating_bound (Real.exp (-t * ((m + 1 : ℕ) : ℝ)))
      (Real.exp_pos _).le N).1 hEven
    simpa [Nat.cast_add, Nat.cast_one] using h
  · intro hOdd
    rw [← hsum_eq]
    dsimp [F]
    refine Summable.tsum_le_tsum (fun m => ?_) (summable_F ht) (summable_sum hterm_sum)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := (log_one_add_alternating_bound (Real.exp (-t * ((m + 1 : ℕ) : ℝ)))
      (Real.exp_pos _).le N).2 hOdd
    simpa [Nat.cast_add, Nat.cast_one] using h

private lemma G_bracket {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (Even N → 2 * ∑ j ∈ Finset.range N,
      (-1 : ℝ) ^ j * L1 (((j + 1 : ℕ) : ℝ) * t) ≤ G t) ∧
    (Odd N → G t ≤ 2 * ∑ j ∈ Finset.range N,
      (-1 : ℝ) ^ j * L1 (((j + 1 : ℕ) : ℝ) * t)) := by
  have hterm_sum : ∀ j ∈ Finset.range N,
      Summable (fun m : ℕ => 2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ) *
        ((-1 : ℝ) ^ j * (Real.exp (-t * ((m + 1 : ℕ) : ℝ))) ^ (j + 1))) := by
    intro j _
    have h := (summable_L1 (by positivity : 0 < ((j + 1 : ℕ) : ℝ) * t)).mul_left
      (2 * (-1 : ℝ) ^ j)
    refine h.congr fun m => ?_
    rw [← Real.exp_nat_mul]
    have hexp : ((j + 1 : ℕ) : ℝ) * (-t * ((m + 1 : ℕ) : ℝ)) =
        -(((j + 1 : ℕ) : ℝ) * t) * ((m + 1 : ℕ) : ℝ) := by ring
    rw [hexp]; ring
  have hsum_eq : (∑' m : ℕ, ∑ j ∈ Finset.range N,
      2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).divisors.card : ℝ) *
        ((-1 : ℝ) ^ j * (Real.exp (-t * ((m + 1 : ℕ) : ℝ))) ^ (j + 1))) =
      2 * ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * L1 (((j + 1 : ℕ) : ℝ) * t) := by
    rw [Summable.tsum_finsetSum hterm_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [L1]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [← Real.exp_nat_mul]
    have hexp : ((j + 1 : ℕ) : ℝ) * (-t * ((m + 1 : ℕ) : ℝ)) =
        -(((j + 1 : ℕ) : ℝ) * t) * ((m + 1 : ℕ) : ℝ) := by ring
    rw [hexp]; ring
  have hfrac : ∀ m : ℕ,
      1 / (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ))) =
      Real.exp (-t * ((m + 1 : ℕ) : ℝ)) / (1 + Real.exp (-t * ((m + 1 : ℕ) : ℝ))) := by
    intro m
    have hpos : 0 < Real.exp (t * ((m + 1 : ℕ) : ℝ)) := Real.exp_pos _
    rw [neg_mul, Real.exp_neg]
    field_simp [hpos.ne', (by positivity : (1 : ℝ) + Real.exp (t * ((m + 1 : ℕ) : ℝ)) ≠ 0),
      (by positivity : (1 : ℝ) + (Real.exp (t * ((m + 1 : ℕ) : ℝ)))⁻¹ ≠ 0)]
    ring
  constructor
  · intro hEven
    rw [← hsum_eq]
    dsimp [G]
    refine Summable.tsum_le_tsum (fun m => ?_) (summable_sum hterm_sum) (summable_G ht)
    rw [← Finset.mul_sum, div_eq_mul_one_div, hfrac m]
    exact mul_le_mul_of_nonneg_left
      ((div_one_add_alternating_bound (Real.exp (-t * ((m + 1 : ℕ) : ℝ)))
        (Real.exp_pos _).le N).1 hEven) (by positivity)
  · intro hOdd
    rw [← hsum_eq]
    dsimp [G]
    refine Summable.tsum_le_tsum (fun m => ?_) (summable_G ht) (summable_sum hterm_sum)
    rw [← Finset.mul_sum, div_eq_mul_one_div, hfrac m]
    exact mul_le_mul_of_nonneg_left
      ((div_one_add_alternating_bound (Real.exp (-t * ((m + 1 : ℕ) : ℝ)))
        (Real.exp_pos _).le N).2 hOdd) (by positivity)

private lemma F_tendsto :
    Tendsto (fun t : ℝ => F t / ((Real.pi ^ 2 / 6) * Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hmain : Tendsto (fun t : ℝ => F t / (Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 6)) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      have h2 := tendsto_alt_inv_sq.const_mul 2
      have hpi : (2 : ℝ) * (Real.pi ^ 2 / 12) = Real.pi ^ 2 / 6 := by ring
      rw [hpi] at h2
      obtain ⟨k, hk⟩ : ∃ k : ℕ, a < 2 * ∑ j ∈ Finset.range (2 * k),
          (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2) := by
        have hev := (tendsto_order.mp h2).1 a ha
        rw [eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        exact ⟨N, hN (2 * N) (by omega)⟩
      have hlim : Tendsto (fun t : ℝ => (2 * ∑ j ∈ Finset.range (2 * k),
            ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t)) /
            (Real.log (1 / t) / t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (2 * ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))) := by
        have hsum : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (2 * k),
            ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) *
              (L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))) := by
          refine tendsto_finsetSum _ fun j _ => ?_
          have h := (L_mul_tendsto (by positivity : 0 < ((j + 1 : ℕ) : ℝ))).const_mul
            ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ))
          have heq : (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) =
              (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2) := by push_cast; field_simp
          rwa [heq] at h
        refine (hsum.const_mul 2).congr fun t => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      filter_upwards [(tendsto_order.mp hlim).1 a hk, self_mem_nhdsWithin,
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht_lim ht0 htoo
      have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith [htoo.2])
      have hden : 0 < Real.log (1 / t) / t := div_pos hlog_pos ht0
      have hbr := (F_bracket ht0 (2 * k)).1 (even_two_mul k)
      exact lt_of_lt_of_le ht_lim (div_le_div_of_nonneg_right hbr hden.le)
    · intro b hb
      have h2 := tendsto_alt_inv_sq.const_mul 2
      have hpi : (2 : ℝ) * (Real.pi ^ 2 / 12) = Real.pi ^ 2 / 6 := by ring
      rw [hpi] at h2
      obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * ∑ j ∈ Finset.range (2 * k + 1),
          (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2) < b := by
        have hev := (tendsto_order.mp h2).2 b hb
        rw [eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        exact ⟨N, hN (2 * N + 1) (by omega)⟩
      have hlim : Tendsto (fun t : ℝ => (2 * ∑ j ∈ Finset.range (2 * k + 1),
            ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t)) /
            (Real.log (1 / t) / t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (2 * ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))) := by
        have hsum : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (2 * k + 1),
            ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) *
              (L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))) := by
          refine tendsto_finsetSum _ fun j _ => ?_
          have h := (L_mul_tendsto (by positivity : 0 < ((j + 1 : ℕ) : ℝ))).const_mul
            ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ))
          have heq : (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) =
              (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2) := by push_cast; field_simp
          rwa [heq] at h
        refine (hsum.const_mul 2).congr fun t => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      filter_upwards [(tendsto_order.mp hlim).2 b hk, self_mem_nhdsWithin,
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht_lim ht0 htoo
      have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith [htoo.2])
      have hden : 0 < Real.log (1 / t) / t := div_pos hlog_pos ht0
      have hbr := (F_bracket ht0 (2 * k + 1)).2 ⟨k, rfl⟩
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hbr hden.le) ht_lim
  have hpi_ne : (Real.pi ^ 2 / 6 : ℝ) ≠ 0 := by positivity
  have hdiv := hmain.div_const (Real.pi ^ 2 / 6)
  rw [div_self hpi_ne] at hdiv
  refine hdiv.congr fun t => by ring

private lemma G_tendsto :
    Tendsto (fun t : ℝ => G t / ((Real.pi ^ 2 / 6) * Real.log (1 / t) / t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hmain : Tendsto (fun t : ℝ => G t / (Real.log (1 / t) / t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 6)) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      have h2 := tendsto_alt_inv_sq.const_mul 2
      have hpi : (2 : ℝ) * (Real.pi ^ 2 / 12) = Real.pi ^ 2 / 6 := by ring
      rw [hpi] at h2
      obtain ⟨k, hk⟩ : ∃ k : ℕ, a < 2 * ∑ j ∈ Finset.range (2 * k),
          (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2) := by
        have hev := (tendsto_order.mp h2).1 a ha
        rw [eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        exact ⟨N, hN (2 * N) (by omega)⟩
      have hlim : Tendsto (fun t : ℝ => (2 * ∑ j ∈ Finset.range (2 * k),
            (-1 : ℝ) ^ j * L1 (((j + 1 : ℕ) : ℝ) * t)) /
            (Real.log (1 / t) / t ^ 2))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (2 * ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))) := by
        have hsum : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (2 * k),
            (-1 : ℝ) ^ j * (L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))) := by
          refine tendsto_finsetSum _ fun j _ => ?_
          have h := (L1_mul_tendsto (by positivity : 0 < ((j + 1 : ℕ) : ℝ))).const_mul
            ((-1 : ℝ) ^ j)
          have heq : (-1 : ℝ) ^ j * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) =
              (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2) := by push_cast; ring
          rwa [heq] at h
        refine (hsum.const_mul 2).congr fun t => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      filter_upwards [(tendsto_order.mp hlim).1 a hk, self_mem_nhdsWithin,
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht_lim ht0 htoo
      have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith [htoo.2])
      have hden : 0 < Real.log (1 / t) / t ^ 2 := div_pos hlog_pos (sq_pos_of_pos ht0)
      have hbr := (G_bracket ht0 (2 * k)).1 (even_two_mul k)
      exact lt_of_lt_of_le ht_lim (div_le_div_of_nonneg_right hbr hden.le)
    · intro b hb
      have h2 := tendsto_alt_inv_sq.const_mul 2
      have hpi : (2 : ℝ) * (Real.pi ^ 2 / 12) = Real.pi ^ 2 / 6 := by ring
      rw [hpi] at h2
      obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * ∑ j ∈ Finset.range (2 * k + 1),
          (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2) < b := by
        have hev := (tendsto_order.mp h2).2 b hb
        rw [eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        exact ⟨N, hN (2 * N + 1) (by omega)⟩
      have hlim : Tendsto (fun t : ℝ => (2 * ∑ j ∈ Finset.range (2 * k + 1),
            (-1 : ℝ) ^ j * L1 (((j + 1 : ℕ) : ℝ) * t)) /
            (Real.log (1 / t) / t ^ 2))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (2 * ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))) := by
        have hsum : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (2 * k + 1),
            (-1 : ℝ) ^ j * (L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2))) := by
          refine tendsto_finsetSum _ fun j _ => ?_
          have h := (L1_mul_tendsto (by positivity : 0 < ((j + 1 : ℕ) : ℝ))).const_mul
            ((-1 : ℝ) ^ j)
          have heq : (-1 : ℝ) ^ j * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) =
              (-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ 2) := by push_cast; ring
          rwa [heq] at h
        refine (hsum.const_mul 2).congr fun t => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      filter_upwards [(tendsto_order.mp hlim).2 b hk, self_mem_nhdsWithin,
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht_lim ht0 htoo
      have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith [htoo.2])
      have hden : 0 < Real.log (1 / t) / t ^ 2 := div_pos hlog_pos (sq_pos_of_pos ht0)
      have hbr := (G_bracket ht0 (2 * k + 1)).2 ⟨k, rfl⟩
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hbr hden.le) ht_lim
  have hpi_ne : (Real.pi ^ 2 / 6 : ℝ) ≠ 0 := by positivity
  have hdiv := hmain.div_const (Real.pi ^ 2 / 6)
  rw [div_self hpi_ne] at hdiv
  refine hdiv.congr fun t => by ring

private lemma F_tail_le {t : ℝ} (ht : 0 < t) (M : ℕ) :
    F t - ∑ m ∈ Finset.Icc 1 M, 2 * ((m.divisors.card : ℕ) : ℝ) *
      Real.log (1 + Real.exp (-t * (m : ℝ))) ≤
      2 * Real.exp (-(t / 2) * (M : ℝ)) * L (t / 2) := by
  have hsum := summable_F ht
  have hpart : ∑ m ∈ Finset.Icc 1 M, 2 * ((m.divisors.card : ℕ) : ℝ) *
      Real.log (1 + Real.exp (-t * (m : ℝ))) =
      ∑ m ∈ Finset.range M, 2 * (((m + 1).divisors.card : ℕ) : ℝ) *
      Real.log (1 + Real.exp (-t * ((m + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm; simp [Finset.mem_range]; omega
    · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
    · intro m hm; simp only [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; simp only [Finset.mem_Icc] at hm
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1]
  rw [hpart]
  dsimp [F]
  rw [← hsum.sum_add_tsum_nat_add M, add_sub_cancel_left]
  have hbound : (∑' m : ℕ, 2 * (((m + M + 1).divisors.card : ℕ) : ℝ) *
      Real.log (1 + Real.exp (-t * (((m + M + 1 : ℕ) : ℝ))))) ≤
      ∑' m : ℕ, (2 * Real.exp (-(t / 2) * (M : ℝ))) *
        ((((m + M + 1).divisors.card : ℕ) : ℝ) *
          Real.exp (-(t / 2) * (((m + M + 1 : ℕ) : ℝ)))) := by
    refine Summable.tsum_le_tsum (fun m => ?_) ((summable_nat_add_iff M).mpr hsum)
      (((summable_nat_add_iff M).mpr (summable_L (half_pos ht))).mul_left _)
    have hlog : Real.log (1 + Real.exp (-t * (((m + M + 1 : ℕ) : ℝ)))) ≤
        Real.exp (-t * (((m + M + 1 : ℕ) : ℝ))) := by
      have := Real.log_le_sub_one_of_pos (by positivity :
        0 < 1 + Real.exp (-t * (((m + M + 1 : ℕ) : ℝ))))
      linarith
    have hexp : Real.exp (-t * (((m + M + 1 : ℕ) : ℝ))) ≤
        Real.exp (-(t / 2) * (M : ℝ)) * Real.exp (-(t / 2) * (((m + M + 1 : ℕ) : ℝ))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hMle : (M : ℝ) ≤ ((m + M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ m + M + 1)
      nlinarith
    have h1 := le_trans hlog hexp
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ 2 * (((m + M + 1).divisors.card : ℕ) : ℝ))
    linarith
  rw [tsum_mul_left] at hbound
  have htail_L : (∑' m : ℕ, (((m + M + 1).divisors.card : ℕ) : ℝ) *
      Real.exp (-(t / 2) * (((m + M + 1 : ℕ) : ℝ)))) ≤ L (t / 2) := by
    have hsumL := summable_L (half_pos ht)
    dsimp [L]
    rw [← hsumL.sum_add_tsum_nat_add M]
    have hnonneg : 0 ≤ ∑ m ∈ Finset.range M, (((m + 1).divisors.card : ℕ) : ℝ) *
        Real.exp (-(t / 2) * ((m + 1 : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have h3 := mul_le_mul_of_nonneg_left htail_L (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(t / 2) * (M : ℝ)))
  linarith

private lemma G_tail_le {t : ℝ} (ht : 0 < t) (M : ℕ) :
    G t - ∑ m ∈ Finset.Icc 1 M, 2 * (m : ℝ) * ((m.divisors.card : ℕ) : ℝ) /
      (1 + Real.exp (t * (m : ℝ))) ≤
      2 * Real.exp (-(t / 2) * (M : ℝ)) * L1 (t / 2) := by
  have hsum := summable_G ht
  have hpart : ∑ m ∈ Finset.Icc 1 M, 2 * (m : ℝ) * ((m.divisors.card : ℕ) : ℝ) /
      (1 + Real.exp (t * (m : ℝ))) =
      ∑ m ∈ Finset.range M, 2 * ((m + 1 : ℕ) : ℝ) * (((m + 1).divisors.card : ℕ) : ℝ) /
      (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm; simp [Finset.mem_range]; omega
    · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
    · intro m hm; simp only [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; simp only [Finset.mem_Icc] at hm
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1]
  rw [hpart]
  dsimp [G]
  rw [← hsum.sum_add_tsum_nat_add M, add_sub_cancel_left]
  have hbound : (∑' m : ℕ, 2 * ((m + M + 1 : ℕ) : ℝ) * (((m + M + 1).divisors.card : ℕ) : ℝ) /
      (1 + Real.exp (t * ((m + M + 1 : ℕ) : ℝ)))) ≤
      ∑' m : ℕ, (2 * Real.exp (-(t / 2) * (M : ℝ))) *
        (((m + M + 1 : ℕ) : ℝ) * (((m + M + 1).divisors.card : ℕ) : ℝ) *
          Real.exp (-(t / 2) * ((m + M + 1 : ℕ) : ℝ))) := by
    refine Summable.tsum_le_tsum (fun m => ?_) ((summable_nat_add_iff M).mpr hsum)
      (((summable_nat_add_iff M).mpr (summable_L1 (half_pos ht))).mul_left _)
    have hdiv : 1 / (1 + Real.exp (t * ((m + M + 1 : ℕ) : ℝ))) ≤
        Real.exp (-t * ((m + M + 1 : ℕ) : ℝ)) := by
      rw [div_le_iff₀ (by positivity), neg_mul, Real.exp_neg]
      have hpos : 0 < Real.exp (t * ((m + M + 1 : ℕ) : ℝ)) := Real.exp_pos _
      have : (Real.exp (t * ((m + M + 1 : ℕ) : ℝ)))⁻¹ *
          (1 + Real.exp (t * ((m + M + 1 : ℕ) : ℝ))) =
          (Real.exp (t * ((m + M + 1 : ℕ) : ℝ)))⁻¹ + 1 := by field_simp
      rw [this]
      have : 0 < (Real.exp (t * ((m + M + 1 : ℕ) : ℝ)))⁻¹ := inv_pos.mpr hpos
      linarith
    have hexp : Real.exp (-t * ((m + M + 1 : ℕ) : ℝ)) ≤
        Real.exp (-(t / 2) * (M : ℝ)) * Real.exp (-(t / 2) * ((m + M + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hMle : (M : ℝ) ≤ ((m + M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ m + M + 1)
      nlinarith
    have h1 := le_trans hdiv hexp
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ 2 * ((m + M + 1 : ℕ) : ℝ) * (((m + M + 1).divisors.card : ℕ) : ℝ))
    have hlhs : 2 * ((m + M + 1 : ℕ) : ℝ) * (((m + M + 1).divisors.card : ℕ) : ℝ) *
        (1 / (1 + Real.exp (t * ((m + M + 1 : ℕ) : ℝ)))) =
        2 * ((m + M + 1 : ℕ) : ℝ) * (((m + M + 1).divisors.card : ℕ) : ℝ) /
        (1 + Real.exp (t * ((m + M + 1 : ℕ) : ℝ))) := by ring
    linarith
  rw [tsum_mul_left] at hbound
  have htail_L1 : (∑' m : ℕ, ((m + M + 1 : ℕ) : ℝ) * (((m + M + 1).divisors.card : ℕ) : ℝ) *
      Real.exp (-(t / 2) * ((m + M + 1 : ℕ) : ℝ))) ≤ L1 (t / 2) := by
    have hsumL1 := summable_L1 (half_pos ht)
    dsimp [L1]
    rw [← hsumL1.sum_add_tsum_nat_add M]
    have hnonneg : 0 ≤ ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) * (((m + 1).divisors.card : ℕ) : ℝ) *
        Real.exp (-(t / 2) * ((m + 1 : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have h3 := mul_le_mul_of_nonneg_left htail_L1 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(t / 2) * (M : ℝ)))
  linarith

/-! ### Section 5: Polynomial and Combinatorial Bounds on a(n) -/

private lemma coeff_mul_ge (P Q : Polynomial ℕ) (i j : ℕ) :
    P.coeff i * Q.coeff j ≤ (P * Q).coeff (i + j) := by
  rw [Polynomial.coeff_mul]
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
    (a := (i, j)) (fun _ _ => Nat.zero_le _) (by simp)

private lemma coeff_prod_ge {ι : Type*} (s : Finset ι) (P : ι → Polynomial ℕ) (d : ι → ℕ) :
    ∏ m ∈ s, (P m).coeff (d m) ≤ (∏ m ∈ s, P m).coeff (∑ m ∈ s, d m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    calc (P a).coeff (d a) * ∏ m ∈ s, (P m).coeff (d m)
        ≤ (P a).coeff (d a) * (∏ m ∈ s, P m).coeff (∑ m ∈ s, d m) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (P a * ∏ m ∈ s, P m).coeff (d a + ∑ m ∈ s, d m) :=
          coeff_mul_ge _ _ _ _

private lemma coeff_one_add_X_pow_ge (m N k : ℕ) (hk : k ≤ N) :
    Nat.choose N k ≤ ((1 + (X : Polynomial ℕ) ^ m) ^ N).coeff (m * k) := by
  rw [add_comm (1 : Polynomial ℕ), add_pow, Polynomial.finsetSum_coeff]
  have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  calc Nat.choose N k
      = ((((X : Polynomial ℕ) ^ m) ^ k * (1 : Polynomial ℕ) ^ (N - k) *
          (Nat.choose N k : Polynomial ℕ))).coeff (m * k) := by
        rw [one_pow, mul_one, ← pow_mul, ← Polynomial.C_eq_natCast, mul_comm,
          Polynomial.coeff_C_mul_X_pow]
        simp
    _ ≤ ∑ j ∈ Finset.range (N + 1),
          (((X : Polynomial ℕ) ^ m) ^ j * (1 : Polynomial ℕ) ^ (N - j) *
          (Nat.choose N j : Polynomial ℕ)).coeff (m * k) :=
        Finset.single_le_sum (f := fun j =>
          (((X : Polynomial ℕ) ^ m) ^ j * (1 : Polynomial ℕ) ^ (N - j) *
          (Nat.choose N j : Polynomial ℕ)).coeff (m * k))
          (fun _ _ => Nat.zero_le _) hmem

private lemma a_pos (n : ℕ) : 1 ≤ OMA.S_oeis_a320235.a n := by
  unfold OMA.S_oeis_a320235.a
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let d : ℕ → ℕ := fun m => if m = n then n else 0
    have hsum_d : ∑ m ∈ Finset.Icc 1 n, d m = n := by
      have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩
      rw [Finset.sum_ite_eq' (Finset.Icc 1 n) n (fun _ => n)]
      simp [hn_mem]
    have hle := coeff_prod_ge (Finset.Icc 1 n)
      (fun m => (1 + (X : Polynomial ℕ) ^ m) ^ (2 * m.divisors.card)) d
    rw [hsum_d] at hle
    refine le_trans ?_ hle
    refine Finset.one_le_prod' fun m hm => ?_
    by_cases hmn : m = n
    · subst hmn
      have hd_pos : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
      have h1 := coeff_one_add_X_pow_ge m (2 * m.divisors.card) 1 (by omega)
      simp only [d, ↓reduceIte, mul_one, Nat.choose_one_right] at h1 ⊢
      omega
    · have h0 := coeff_one_add_X_pow_ge m (2 * m.divisors.card) 0 (Nat.zero_le _)
      simp only [d, hmn, ↓reduceIte, mul_zero, Nat.choose_zero_right] at h0 ⊢
      exact h0

private lemma log_a_le (n : ℕ) (t : ℝ) (ht : 0 < t) :
    Real.log (OMA.S_oeis_a320235.a n : ℝ) ≤ t * (n : ℝ) + F t := by
  let Q : Polynomial ℕ := ∏ m ∈ Finset.Icc 1 n, (1 + (X : Polynomial ℕ) ^ m) ^ (2 * m.divisors.card)
  set x : ℝ := Real.exp (-t)
  have hx_pos : 0 < x := Real.exp_pos _
  have heval_ge : (OMA.S_oeis_a320235.a n : ℝ) * x ^ n ≤ Q.eval₂ (Nat.castRingHom ℝ) x := by
    change (Q.coeff n : ℝ) * x ^ n ≤ Q.eval₂ (Nat.castRingHom ℝ) x
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    simp only [eq_natCast]
    by_cases hmem : n ∈ Q.support
    · exact Finset.single_le_sum (f := fun i => (Q.coeff i : ℝ) * x ^ i)
        (fun i _ => by positivity) hmem
    · rw [Polynomial.notMem_support_iff.mp hmem]
      simp only [Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg fun i _ => by positivity
  have heval_prod : Q.eval₂ (Nat.castRingHom ℝ) x =
      ∏ m ∈ Finset.Icc 1 n, (1 + x ^ m) ^ (2 * m.divisors.card) := by
    dsimp [Q]
    rw [Polynomial.eval₂_finsetProd]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one]
  rw [heval_prod] at heval_ge
  have ha_pos : (0 : ℝ) < (OMA.S_oeis_a320235.a n : ℝ) := by exact_mod_cast a_pos n
  have hprod_pos : 0 < ∏ m ∈ Finset.Icc 1 n, (1 + x ^ m) ^ (2 * m.divisors.card) :=
    Finset.prod_pos fun m _ => pow_pos (by positivity) _
  have hlog := Real.log_le_log (mul_pos ha_pos (pow_pos hx_pos n)) heval_ge
  rw [Real.log_mul ha_pos.ne' (pow_pos hx_pos n).ne', Real.log_pow,
    Real.log_exp, Real.log_prod (fun m _ => (pow_pos (by positivity) _).ne')] at hlog
  have hsum_eq : ∑ m ∈ Finset.Icc 1 n, Real.log ((1 + x ^ m) ^ (2 * m.divisors.card)) =
      ∑ m ∈ Finset.range n, 2 * (((m + 1).divisors.card : ℕ) : ℝ) *
        Real.log (1 + Real.exp (-t * ((m + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm; simp [Finset.mem_range]; omega
    · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
    · intro m hm; simp only [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; simp only [Finset.mem_Icc] at hm
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1, Real.log_pow]
      dsimp [x]
      rw [← Real.exp_nat_mul]
      push_cast; ring_nf
  rw [hsum_eq] at hlog
  have hle_F : ∑ m ∈ Finset.range n, 2 * (((m + 1).divisors.card : ℕ) : ℝ) *
      Real.log (1 + Real.exp (-t * ((m + 1 : ℕ) : ℝ))) ≤ F t :=
    (summable_F ht).sum_le_tsum (Finset.range n) (fun m _ => by
      have : 0 ≤ Real.log (1 + Real.exp (-t * ((m + 1 : ℕ) : ℝ))) :=
        Real.log_nonneg (by linarith [Real.exp_pos (-t * ((m + 1 : ℕ) : ℝ))])
      positivity)
  linarith

private lemma binomial_mode_log_lower (N : ℕ) (u : ℝ) :
    let k := ⌊((N : ℝ) + 1) / (1 + Real.exp u)⌋₊
    k ≤ N ∧
    u * (k : ℝ) + (N : ℝ) * Real.log (1 + Real.exp (-u)) - Real.log ((N : ℝ) + 1) ≤
      Real.log (Nat.choose N k : ℝ) := by
  set p : ℝ := 1 / (1 + Real.exp u)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos u]
  set k : ℕ := ⌊((N : ℝ) + 1) * p⌋₊
  have hk_eq : ⌊((N : ℝ) + 1) / (1 + Real.exp u)⌋₊ = k := by
    dsimp [k, p]; rw [mul_one_div]
  rw [hk_eq]
  have hk_le_N : k ≤ N := by
    have hlt : ((N : ℝ) + 1) * p < (N : ℝ) + 1 := by nlinarith
    have hlt_nat : k < N + 1 := (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt)
    omega
  refine ⟨hk_le_N, ?_⟩
  let f : ℕ → ℝ := fun j => (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have hratio : ∀ j : ℕ, j < N →
      f (j + 1) * ((j : ℝ) + 1) * (1 - p) = f j * ((N : ℝ) - (j : ℝ)) * p := by
    intro j hj
    dsimp [f]
    have hchoose : (Nat.choose N (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (Nat.choose N j : ℝ) * ((N : ℝ) - (j : ℝ)) := by
      have hnat : Nat.choose N (j + 1) * (j + 1) = Nat.choose N j * (N - j) := by
        have := Nat.choose_succ_right_eq N j
        linarith
      have hcast : ((Nat.choose N (j + 1) * (j + 1) : ℕ) : ℝ) =
          ((Nat.choose N j * (N - j) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] at hcast
      exact hcast
    have hpow : (1 - p) ^ (N - (j + 1)) * (1 - p) = (1 - p) ^ (N - j) := by
      rw [← pow_succ, show N - (j + 1) + 1 = N - j by omega]
    calc (Nat.choose N (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (N - (j + 1)) *
          ((j : ℝ) + 1) * (1 - p)
        = ((Nat.choose N (j + 1) : ℝ) * ((j : ℝ) + 1)) * (p ^ j * p) *
          ((1 - p) ^ (N - (j + 1)) * (1 - p)) := by rw [pow_succ]; ring
      _ = ((Nat.choose N j : ℝ) * ((N : ℝ) - (j : ℝ))) * (p ^ j * p) * (1 - p) ^ (N - j) := by
          rw [hchoose, hpow]
      _ = (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) * ((N : ℝ) - (j : ℝ)) * p := by ring
  have hup : ∀ j : ℕ, j < k → f j ≤ f (j + 1) := by
    intro j hj
    have hjN : j < N := lt_of_lt_of_le hj hk_le_N
    have h1 : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k)
    have h2 : (k : ℝ) ≤ ((N : ℝ) + 1) * p := Nat.floor_le (by positivity)
    have h3 : ((j : ℝ) + 1) * (1 - p) ≤ ((N : ℝ) - (j : ℝ)) * p := by nlinarith
    have hpos : 0 < ((j : ℝ) + 1) * (1 - p) := mul_pos (by positivity) (by linarith)
    have hr := hratio j hjN
    have hfj : 0 ≤ f j := by dsimp [f]; positivity
    nlinarith
  have hdown : ∀ j : ℕ, k ≤ j → j < N → f (j + 1) ≤ f j := by
    intro j hkj hjN
    have h1 : ((N : ℝ) + 1) * p < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ j + 1)
    have h3 : ((N : ℝ) - (j : ℝ)) * p ≤ ((j : ℝ) + 1) * (1 - p) := by nlinarith
    have hpos : 0 < ((j : ℝ) + 1) * (1 - p) := mul_pos (by positivity) (by linarith)
    have hr := hratio j hjN
    have hfj : 0 ≤ f j := by dsimp [f]; positivity
    nlinarith
  have hmax : ∀ j ∈ Finset.range (N + 1), f j ≤ f k := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases le_total j k with hjk | hkj
    · have hchain : ∀ d : ℕ, j + d ≤ k → f j ≤ f (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact le_trans (ih (by omega)) (hup (j + d) (by omega))
      have h := hchain (k - j) (by omega)
      rwa [Nat.add_sub_of_le hjk] at h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      clear hkj hj
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 : k + d < N := by omega
        exact le_trans (hdown (k + d) (by omega) h1) (ih (by omega))
  have hsum_one : ∑ j ∈ Finset.range (N + 1), f j = 1 := by
    have h := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => by dsimp [f]; ring
  have hfk_ge : 1 / ((N : ℝ) + 1) ≤ f k := by
    have hle : (1 : ℝ) ≤ ∑ _j ∈ Finset.range (N + 1), f k := by
      rw [← hsum_one]
      exact Finset.sum_le_sum hmax
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    rw [div_le_iff₀ (by positivity)]
    push_cast at hle
    linarith
  have hp_pow : p ^ k * (1 - p) ^ (N - k) =
      Real.exp (-u * (k : ℝ)) / (1 + Real.exp (-u)) ^ N := by
    have h1 : 1 - p = 1 / (1 + Real.exp (-u)) := by
      dsimp [p]
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp u := Real.exp_pos u
      field_simp [hpos.ne', (by positivity : (1 : ℝ) + Real.exp u ≠ 0),
        (by positivity : (1 : ℝ) + (Real.exp u)⁻¹ ≠ 0)]
      ring
    have h2 : p = Real.exp (-u) / (1 + Real.exp (-u)) := by
      dsimp [p]
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp u := Real.exp_pos u
      field_simp [hpos.ne', (by positivity : (1 : ℝ) + Real.exp u ≠ 0),
        (by positivity : (1 : ℝ) + (Real.exp u)⁻¹ ≠ 0)]
      ring
    rw [h1, h2, div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add,
      Nat.add_sub_of_le hk_le_N, ← Real.exp_nat_mul]
    congr 2; ring
  have hfk_eq : f k = (Nat.choose N k : ℝ) * Real.exp (-u * (k : ℝ)) / (1 + Real.exp (-u)) ^ N := by
    dsimp [f]
    rw [mul_assoc, hp_pow, mul_div_assoc]
  rw [hfk_eq] at hfk_ge
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk_le_N
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1)) hfk_ge
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_div (mul_pos hchoose_pos (Real.exp_pos _)).ne' (pow_pos (by positivity) N).ne',
    Real.log_mul hchoose_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog
  linarith

private lemma prod_choose_le_a (n M : ℕ) (k : ℕ → ℕ)
    (hk : ∀ m ∈ Finset.Icc 1 M, k m ≤ 2 * m.divisors.card)
    (hS : ∑ m ∈ Finset.Icc 1 M, m * k m < n)
    (hr : M < n - ∑ m ∈ Finset.Icc 1 M, m * k m) :
    ∏ m ∈ Finset.Icc 1 M, Nat.choose (2 * m.divisors.card) (k m) ≤
      OMA.S_oeis_a320235.a n := by
  set S := ∑ m ∈ Finset.Icc 1 M, m * k m
  set r := n - S
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ n := Nat.sub_le n S
  have hM_lt_n : M < n := lt_of_lt_of_le hr hr_le
  let d : ℕ → ℕ := fun m => if m ∈ Finset.Icc 1 M then m * k m else if m = r then r else 0
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (le_of_lt hM_lt_n)
  have hr_mem : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩
  have hr_not_mem : r ∉ Finset.Icc 1 M := by
    simp only [Finset.mem_Icc, not_and, not_le]; intro _; exact hr
  have hsum_d : ∑ m ∈ Finset.Icc 1 n, d m = n := by
    have hsub_ins : insert r (Finset.Icc 1 M) ⊆ Finset.Icc 1 n :=
      Finset.insert_subset hr_mem hsub
    rw [← Finset.sum_subset hsub_ins]
    · rw [Finset.sum_insert hr_not_mem]
      have hdr : d r = r := by simp only [d, hr_not_mem, ↓reduceIte]
      have hdM : ∑ m ∈ Finset.Icc 1 M, d m = S := by
        refine Finset.sum_congr rfl fun m hm => by simp only [d, hm, ↓reduceIte]
      rw [hdr, hdM]
      omega
    · intro x _ hx
      simp only [Finset.mem_insert, not_or] at hx
      simp only [d, hx.1, hx.2, ↓reduceIte]
  unfold OMA.S_oeis_a320235.a
  let P : ℕ → Polynomial ℕ := fun m => (1 + (X : Polynomial ℕ) ^ m) ^ (2 * m.divisors.card)
  have hge := coeff_prod_ge (Finset.Icc 1 n) P d
  rw [hsum_d] at hge
  refine le_trans ?_ hge
  have hcoeff_pos : ∀ m ∈ Finset.Icc 1 n, 1 ≤ (P m).coeff (d m) := by
    intro m hm
    by_cases hmM : m ∈ Finset.Icc 1 M
    · have h1 := coeff_one_add_X_pow_ge m (2 * m.divisors.card) (k m) (hk m hmM)
      simp only [d, hmM, ↓reduceIte] at h1 ⊢
      exact le_trans (Nat.choose_pos (hk m hmM)) h1
    · by_cases hmr : m = r
      · subst hmr
        have hd_pos : 1 ≤ r.divisors.card := Finset.card_pos.mpr
          ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        have h1 := coeff_one_add_X_pow_ge r (2 * r.divisors.card) 1 (by omega)
        simp only [P, d, hmM, ↓reduceIte, mul_one, Nat.choose_one_right] at h1 ⊢
        omega
      · have h0 := coeff_one_add_X_pow_ge m (2 * m.divisors.card) 0 (Nat.zero_le _)
        simp only [d, hmM, hmr, ↓reduceIte, mul_zero, Nat.choose_zero_right] at h0 ⊢
        exact h0
  calc ∏ m ∈ Finset.Icc 1 M, Nat.choose (2 * m.divisors.card) (k m)
      ≤ ∏ m ∈ Finset.Icc 1 M, (P m).coeff (d m) := by
        refine Finset.prod_le_prod' fun m hm => ?_
        have h1 := coeff_one_add_X_pow_ge m (2 * m.divisors.card) (k m) (hk m hm)
        simpa only [P, d, hm, ↓reduceIte] using h1
    _ ≤ ∏ m ∈ Finset.Icc 1 n, (P m).coeff (d m) := by
        rw [← Finset.prod_sdiff hsub]
        have h1 : 1 ≤ ∏ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, (P m).coeff (d m) :=
          Finset.one_le_prod' fun m hm => hcoeff_pos m (Finset.mem_sdiff.mp hm).1
        exact Nat.le_mul_of_pos_left _ h1

/-! ### Section 6: Asymptotic Assembly and Main Theorem -/

private noncomputable def g (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 3)

private noncomputable def t_n (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (Real.log (n : ℝ) / (12 * (n : ℝ)))

private lemma tendsto_log_div_self_real :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_one]

private lemma tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_t_n_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * t_n n) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (12 * (n : ℝ))) atTop (nhds 0) := by
      have h := (tendsto_log_div_self_real.comp tendsto_natCast_atTop_atTop).div_const 12
      rw [zero_div] at h
      refine h.congr fun n => ?_
      dsimp only [Function.comp_apply]
      ring
    have h2 : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ) / (12 * (n : ℝ)))) atTop (nhds 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h
      exact h
    have h3 := (h2.const_mul Real.pi).const_mul c
    simpa [t_n] using h3
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    change 0 < c * (Real.pi * Real.sqrt (Real.log (n : ℝ) / (12 * (n : ℝ))))
    positivity

private lemma tendsto_log_inv_t_n_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (1 / (c * t_n n)) / Real.log (n : ℝ)) atTop (nhds (1 / 2)) := by
  have h1 : Tendsto (fun n : ℕ => (Real.log (1 / (c * Real.pi)) + (1 / 2 : ℝ) * Real.log 12) /
      Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have h2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (nhds 0) := by
    have h := (tendsto_log_div_self_real.comp tendsto_log_nat_atTop).const_mul (1 / 2 : ℝ)
    simpa using h
  have hlim : Tendsto (fun n : ℕ =>
      (Real.log (1 / (c * Real.pi)) + (1 / 2 : ℝ) * Real.log 12) / Real.log (n : ℝ) +
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (nhds (1 / 2)) := by
    simpa using (h1.add tendsto_const_nhds).sub h2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ) / (12 * (n : ℝ))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hinv_eq : 1 / (c * t_n n) =
      (1 / (c * Real.pi)) * Real.sqrt (12 * (n : ℝ) / Real.log (n : ℝ)) := by
    dsimp [t_n]
    rw [show 1 / (c * (Real.pi * Real.sqrt (Real.log (n : ℝ) / (12 * (n : ℝ))))) =
        (1 / (c * Real.pi)) * (1 / Real.sqrt (Real.log (n : ℝ) / (12 * (n : ℝ)))) by ring]
    congr 1
    rw [one_div, ← Real.sqrt_inv, inv_div]
  rw [hinv_eq, Real.log_mul (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_sqrt (by positivity),
    Real.log_div (by positivity) hlog_pos.ne',
    Real.log_mul (by norm_num) hn_pos.ne']
  field_simp [hlog_pos.ne']
  ring

private lemma t_n_mul_n_eq {n : ℕ} (hn : 2 ≤ n) :
    t_n n * (n : ℝ) = g n / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlhs_pos : 0 ≤ t_n n * (n : ℝ) := by dsimp [t_n]; positivity
  have hrhs_pos : 0 ≤ g n / 2 := by dsimp [g]; positivity
  rw [← sq_eq_sq₀ hlhs_pos hrhs_pos]
  dsimp [t_n, g]
  rw [mul_pow, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hn_pos.ne']
  ring

private lemma t_n_mul_g_eq {n : ℕ} (hn : 2 ≤ n) :
    t_n n * g n = (Real.pi ^ 2 / 6) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlhs_pos : 0 ≤ t_n n * g n := by dsimp [t_n, g]; positivity
  have hrhs_pos : 0 ≤ (Real.pi ^ 2 / 6) * Real.log (n : ℝ) := by positivity
  rw [← sq_eq_sq₀ hlhs_pos hrhs_pos]
  dsimp [t_n, g]
  rw [mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hn_pos.ne']
  ring

private lemma t_n_sq_eq {n : ℕ} (hn : 2 ≤ n) :
    (t_n n) ^ 2 = (Real.pi ^ 2 / 12) * Real.log (n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  dsimp [t_n]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma upper_bound :
    ∀ b : ℝ, 1 < b → ∀ᶠ n : ℕ in atTop, Real.log (OMA.S_oeis_a320235.a n : ℝ) / g n < b := by
  intro b hb
  have hF : Tendsto (fun n : ℕ => F (t_n n) / ((Real.pi ^ 2 / 6) * Real.log (1 / t_n n) / t_n n))
      atTop (nhds 1) :=
    F_tendsto.comp (by simpa using tendsto_t_n_zero (by norm_num : (0 : ℝ) < 1))
  have hlog : Tendsto (fun n : ℕ => Real.log (1 / t_n n) / Real.log (n : ℝ)) atTop (nhds (1 / 2)) := by
    simpa using tendsto_log_inv_t_n_div_log (by norm_num : (0 : ℝ) < 1)
  have hrhs : Tendsto (fun n : ℕ => (1 / 2 : ℝ) +
      (F (t_n n) / ((Real.pi ^ 2 / 6) * Real.log (1 / t_n n) / t_n n)) *
      (Real.log (1 / t_n n) / Real.log (n : ℝ))) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hF.mul hlog)
    convert h using 1
    norm_num
  filter_upwards [(tendsto_order.mp hrhs).2 b hb, eventually_ge_atTop 2,
    (tendsto_t_n_zero (by norm_num : (0 : ℝ) < 1)).eventually
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))] with n hn_lt hn2 htoo
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hg_pos : 0 < g n := by dsimp [g]; positivity
  have ht_pos : 0 < t_n n := by simpa using htoo.1
  have ht_half : t_n n < 1 / 2 := by simpa using htoo.2
  have hlog_inv_pos : 0 < Real.log (1 / t_n n) :=
    Real.log_pos (by rw [one_lt_div ht_pos]; linarith)
  have hrankin := log_a_le n (t_n n) ht_pos
  have hdiv : Real.log (OMA.S_oeis_a320235.a n : ℝ) / g n ≤
      t_n n * (n : ℝ) / g n + F (t_n n) / g n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hrankin hg_pos.le
  have hterm1 : t_n n * (n : ℝ) / g n = 1 / 2 := by
    rw [t_n_mul_n_eq hn2]
    field_simp [hg_pos.ne']
  have hterm2 : F (t_n n) / g n =
      (F (t_n n) / ((Real.pi ^ 2 / 6) * Real.log (1 / t_n n) / t_n n)) *
      (Real.log (1 / t_n n) / Real.log (n : ℝ)) := by
    have htg := t_n_mul_g_eq hn2
    have hpi_ne : (Real.pi ^ 2 / 6 : ℝ) ≠ 0 := by positivity
    have hden_eq : (Real.pi ^ 2 / 6) * Real.log (n : ℝ) / t_n n = g n := by
      rw [div_eq_iff ht_pos.ne', mul_comm (g n), htg]
    conv_lhs => rw [← hden_eq]
    field_simp [ht_pos.ne', hlog_pos.ne', hlog_inv_pos.ne', hpi_ne]
  linarith

private lemma lower_bound_step {n : ℕ} {t C : ℝ} (hn2 : 2 ≤ n) (ht_pos : 0 < t)
    (ht_half : t < 1 / 2) (hC_ge : 1 ≤ C / t)
    (hSM_bound : G t / (n : ℝ) + 1 / t ^ 2 / (n : ℝ) + (C / t) / (n : ℝ) < 1) :
    t * G t / g n + F t / g n -
    2 * Real.exp (1 / 2 - C / 2) * (t * L1 (t / 2) / g n) -
    2 * Real.exp (1 / 2 - C / 2) * (L (t / 2) / g n) -
    C ^ 2 / (t * g n) -
    (C / (t * g n)) * (Real.log (Real.log (n : ℝ) + 2) + 2) ≤
    Real.log (OMA.S_oeis_a320235.a n : ℝ) / g n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hg_pos : 0 < g n := by dsimp [g]; positivity
  set M : ℕ := ⌊C / t⌋₊
  let k : ℕ → ℕ := fun m =>
    ⌊(2 * (m.divisors.card : ℝ) + 1) / (1 + Real.exp (t * (m : ℝ)))⌋₊
  set S : ℕ := ∑ m ∈ Finset.Icc 1 M, m * k m
  have hM_pos : 1 ≤ M := Nat.le_floor (by simpa using hC_ge)
  have hM_le : (M : ℝ) ≤ C / t := Nat.floor_le (by linarith)
  have hM_gt : C / t - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (C / t)]
  have hS_upper : (S : ℝ) ≤ G t + 1 / t ^ 2 := by
    have h1 : (S : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M,
        (m : ℝ) * ((2 * (m.divisors.card : ℝ) + 1) / (1 + Real.exp (t * (m : ℝ)))) := by
      dsimp [S]
      push_cast
      refine Finset.sum_le_sum fun m _ => ?_
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg m)
    have hsplit : ∑ m ∈ Finset.Icc 1 M,
        (m : ℝ) * ((2 * (m.divisors.card : ℝ) + 1) / (1 + Real.exp (t * (m : ℝ)))) =
        (∑ m ∈ Finset.Icc 1 M, 2 * (m : ℝ) * (m.divisors.card : ℝ) /
          (1 + Real.exp (t * (m : ℝ)))) +
        (∑ m ∈ Finset.Icc 1 M, (m : ℝ) / (1 + Real.exp (t * (m : ℝ)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hpart_G : ∑ m ∈ Finset.Icc 1 M, 2 * (m : ℝ) * (m.divisors.card : ℝ) /
        (1 + Real.exp (t * (m : ℝ))) ≤ G t := by
      have hbij : ∑ m ∈ Finset.Icc 1 M, 2 * (m : ℝ) * (m.divisors.card : ℝ) /
          (1 + Real.exp (t * (m : ℝ))) =
          ∑ m ∈ Finset.range M, 2 * ((m + 1 : ℕ) : ℝ) * (((m + 1).divisors.card : ℕ) : ℝ) /
          (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ))) := by
        refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm; simp [Finset.mem_range]; omega
        · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
        · intro m hm; simp only [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; simp only [Finset.mem_Icc] at hm
          have hm1 : m - 1 + 1 = m := by omega
          rw [hm1]
      rw [hbij]
      exact (summable_G ht_pos).sum_le_tsum (Finset.range M) (fun _ _ => by positivity)
    have hpart_err : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) / (1 + Real.exp (t * (m : ℝ))) ≤
        1 / t ^ 2 := by
      have hstep1 : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) / (1 + Real.exp (t * (m : ℝ))) ≤
          ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) * Real.exp (-t * ((m + 1 : ℕ) : ℝ)) := by
        have hbij : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) / (1 + Real.exp (t * (m : ℝ))) =
            ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) /
              (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ))) := by
          refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Icc] at hm; simp [Finset.mem_range]; omega
          · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
          · intro m hm; simp only [Finset.mem_range] at hm
            exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; simp only [Finset.mem_Icc] at hm
            have hm1 : m - 1 + 1 = m := by omega
            rw [hm1]
        rw [hbij]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [div_le_iff₀ (by positivity)]
        have h1 : Real.exp (-t * ((m + 1 : ℕ) : ℝ)) * Real.exp (t * ((m + 1 : ℕ) : ℝ)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have h2 : 0 ≤ Real.exp (-t * ((m + 1 : ℕ) : ℝ)) := (Real.exp_pos _).le
        have h3 : 1 ≤ Real.exp (-t * ((m + 1 : ℕ) : ℝ)) *
            (1 + Real.exp (t * ((m + 1 : ℕ) : ℝ))) := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (m + 1))
        linarith
      have hstep2 : ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) *
          Real.exp (-t * ((m + 1 : ℕ) : ℝ)) ≤
          ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * Real.exp (-t * ((m + 1 : ℕ) : ℝ)) :=
        (hasSum_nat_mul_exp_geom ht_pos).summable.sum_le_tsum (Finset.range M)
          (fun _ _ => by positivity)
      have hstep3 : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * Real.exp (-t * ((m + 1 : ℕ) : ℝ))) ≤
          1 / t ^ 2 := by
        rw [(hasSum_nat_mul_exp_geom ht_pos).tsum_eq]
        exact exp_div_sq_exp_sub_one_le ht_pos
      linarith
    linarith
  have hSM_lt_n : S + M < n := by
    have hreal : ((S : ℝ) + (M : ℝ)) / (n : ℝ) < 1 := by
      have h1 : (S : ℝ) + (M : ℝ) ≤ G t + 1 / t ^ 2 + C / t := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
      have h3 : (G t + 1 / t ^ 2 + C / t) / (n : ℝ) =
          G t / (n : ℝ) + 1 / t ^ 2 / (n : ℝ) + (C / t) / (n : ℝ) := by ring
      linarith
    have hreal2 : (S : ℝ) + (M : ℝ) < (n : ℝ) := (div_lt_one hn_pos).mp hreal
    exact_mod_cast hreal2
  have hM_le_n : M ≤ n := by omega
  have hk_le : ∀ m ∈ Finset.Icc 1 M, k m ≤ 2 * m.divisors.card := by
    intro m _
    have hbm := binomial_mode_log_lower (2 * m.divisors.card) (t * (m : ℝ))
    simpa [k, Nat.cast_mul, Nat.cast_ofNat] using hbm.1
  have ha_ge := prod_choose_le_a n M k hk_le
    (by dsimp [S] at hSM_lt_n; omega) (by dsimp [S] at hSM_lt_n; omega)
  have hprod_pos : (0 : ℝ) < ∏ m ∈ Finset.Icc 1 M,
      (Nat.choose (2 * m.divisors.card) (k m) : ℝ) :=
    Finset.prod_pos fun m hm => by exact_mod_cast Nat.choose_pos (hk_le m hm)
  have ha_ge_real : (∏ m ∈ Finset.Icc 1 M,
      (Nat.choose (2 * m.divisors.card) (k m) : ℝ)) ≤ (OMA.S_oeis_a320235.a n : ℝ) := by
    exact_mod_cast ha_ge
  have hlog_a_ge : ∑ m ∈ Finset.Icc 1 M,
      Real.log (Nat.choose (2 * m.divisors.card) (k m) : ℝ) ≤
      Real.log (OMA.S_oeis_a320235.a n : ℝ) := by
    have h1 := Real.log_le_log hprod_pos ha_ge_real
    rw [Real.log_prod (fun m hm => (by exact_mod_cast (Nat.choose_pos (hk_le m hm)).ne' :
      (Nat.choose (2 * m.divisors.card) (k m) : ℝ) ≠ 0))] at h1
    exact h1
  have hsum_choose_ge :
      t * (S : ℝ) +
      (∑ m ∈ Finset.Icc 1 M, 2 * ((m.divisors.card : ℕ) : ℝ) *
        Real.log (1 + Real.exp (-t * (m : ℝ)))) -
      (∑ m ∈ Finset.Icc 1 M, Real.log (2 * (m.divisors.card : ℝ) + 1)) ≤
      ∑ m ∈ Finset.Icc 1 M, Real.log (Nat.choose (2 * m.divisors.card) (k m) : ℝ) := by
    have hpt : ∀ m ∈ Finset.Icc 1 M,
        t * ((m : ℝ) * (k m : ℝ)) +
        2 * ((m.divisors.card : ℕ) : ℝ) * Real.log (1 + Real.exp (-t * (m : ℝ))) -
        Real.log (2 * (m.divisors.card : ℝ) + 1) ≤
        Real.log (Nat.choose (2 * m.divisors.card) (k m) : ℝ) := by
      intro m _
      have hbm := (binomial_mode_log_lower (2 * m.divisors.card) (t * (m : ℝ))).2
      have hcast : ((2 * m.divisors.card : ℕ) : ℝ) = 2 * (m.divisors.card : ℝ) := by push_cast; rfl
      have hk_eq : ⌊(((2 * m.divisors.card : ℕ) : ℝ) + 1) /
          (1 + Real.exp (t * (m : ℝ)))⌋₊ = k m := by
        dsimp [k]; rw [hcast]
      have hneg : -(t * (m : ℝ)) = -t * (m : ℝ) := by ring
      have hmul : t * (m : ℝ) * (k m : ℝ) = t * ((m : ℝ) * (k m : ℝ)) := by ring
      rw [hk_eq, hcast, hneg, hmul] at hbm
      exact hbm
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hS_cast : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * (k m : ℝ) = (S : ℝ) := by
      dsimp [S]; push_cast; rfl
    rwa [hS_cast] at hsum
  have hS_lower :
      (∑ m ∈ Finset.Icc 1 M, 2 * (m : ℝ) * ((m.divisors.card : ℕ) : ℝ) /
        (1 + Real.exp (t * (m : ℝ)))) - (M : ℝ) ^ 2 ≤ (S : ℝ) := by
    have hpt : ∀ m ∈ Finset.Icc 1 M,
        2 * (m : ℝ) * ((m.divisors.card : ℕ) : ℝ) / (1 + Real.exp (t * (m : ℝ))) - (m : ℝ) ≤
        (m : ℝ) * (k m : ℝ) := by
      intro m _
      have hk_gt : (2 * (m.divisors.card : ℝ) + 1) / (1 + Real.exp (t * (m : ℝ))) - 1 <
          (k m : ℝ) := by
        linarith [Nat.lt_floor_add_one
          ((2 * (m.divisors.card : ℝ) + 1) / (1 + Real.exp (t * (m : ℝ))))]
      have h1 : 2 * (m.divisors.card : ℝ) / (1 + Real.exp (t * (m : ℝ))) - 1 ≤ (k m : ℝ) := by
        have hpos : 0 < 1 + Real.exp (t * (m : ℝ)) := by positivity
        have : 2 * (m.divisors.card : ℝ) / (1 + Real.exp (t * (m : ℝ))) ≤
            (2 * (m.divisors.card : ℝ) + 1) / (1 + Real.exp (t * (m : ℝ))) :=
          div_le_div_of_nonneg_right (by linarith) hpos.le
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
      have heq : (m : ℝ) * (2 * (m.divisors.card : ℝ) / (1 + Real.exp (t * (m : ℝ))) - 1) =
          2 * (m : ℝ) * ((m.divisors.card : ℕ) : ℝ) / (1 + Real.exp (t * (m : ℝ))) - (m : ℝ) := by
        ring
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib] at hsum
    have hS_cast : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * (k m : ℝ) = (S : ℝ) := by
      dsimp [S]; push_cast; rfl
    have hsum_m : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hcard : (Finset.Icc 1 M).card = M := by simp
      calc ∑ m ∈ Finset.Icc 1 M, (m : ℝ)
          ≤ ∑ _m ∈ Finset.Icc 1 M, (M : ℝ) :=
            Finset.sum_le_sum fun m hm => by exact_mod_cast (Finset.mem_Icc.mp hm).2
        _ = (M : ℝ) ^ 2 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, sq]
    linarith
  have hexp_tail : Real.exp (-(t / 2) * (M : ℝ)) ≤ Real.exp (1 / 2 - C / 2) := by
    apply Real.exp_le_exp.mpr
    have h1 : (t / 2) * (C / t - 1) ≤ (t / 2) * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hM_gt.le (by positivity)
    have h2 : (t / 2) * (C / t - 1) = C / 2 - t / 2 := by
      field_simp [ht_pos.ne']
    linarith
  have hF_part_ge : F t - 2 * Real.exp (1 / 2 - C / 2) * L (t / 2) ≤
      ∑ m ∈ Finset.Icc 1 M, 2 * ((m.divisors.card : ℕ) : ℝ) *
        Real.log (1 + Real.exp (-t * (m : ℝ))) := by
    have htail := F_tail_le ht_pos M
    have hL_nn : 0 ≤ L (t / 2) := L_nonneg (t / 2)
    have h1 : 2 * Real.exp (-(t / 2) * (M : ℝ)) * L (t / 2) ≤
        2 * Real.exp (1 / 2 - C / 2) * L (t / 2) := by gcongr
    linarith only [htail, h1]
  have hG_part_ge : G t - 2 * Real.exp (1 / 2 - C / 2) * L1 (t / 2) ≤
      ∑ m ∈ Finset.Icc 1 M, 2 * (m : ℝ) * ((m.divisors.card : ℕ) : ℝ) /
        (1 + Real.exp (t * (m : ℝ))) := by
    have htail := G_tail_le ht_pos M
    have hL1_nn : 0 ≤ L1 (t / 2) := L1_nonneg (t / 2)
    have h1 : 2 * Real.exp (-(t / 2) * (M : ℝ)) * L1 (t / 2) ≤
        2 * Real.exp (1 / 2 - C / 2) * L1 (t / 2) := by gcongr
    linarith only [htail, h1]
  have hdivlog_le : ∑ m ∈ Finset.Icc 1 M, Real.log (2 * (m.divisors.card : ℝ) + 1) ≤
      (C / t) * (Real.log (Real.log (n : ℝ) + 2) + 2) := by
    have h1 := sum_log_two_divisors_add_one_le M hM_pos
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hM_pos) (by exact_mod_cast hM_le_n)
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
    have hlog2_le : Real.log (Real.log (M : ℝ) + 2) ≤ Real.log (Real.log (n : ℝ) + 2) :=
      Real.log_le_log (by linarith only [hlogM_nn]) (by linarith only [hlogM_le])
    have h2 : 0 ≤ Real.log (Real.log (n : ℝ) + 2) + 2 := by
      have hnn : 0 ≤ Real.log (Real.log (n : ℝ) + 2) := Real.log_nonneg (by linarith only [hlog_pos])
      linarith only [hnn]
    calc ∑ m ∈ Finset.Icc 1 M, Real.log (2 * (m.divisors.card : ℝ) + 1)
        ≤ (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 2) := h1
      _ ≤ (M : ℝ) * (Real.log (Real.log (n : ℝ) + 2) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlog2_le]) (Nat.cast_nonneg _)
      _ ≤ (C / t) * (Real.log (Real.log (n : ℝ) + 2) + 2) :=
          mul_le_mul_of_nonneg_right hM_le h2
  have htMsq_le : t * (M : ℝ) ^ 2 ≤ C ^ 2 / t := by
    have h1 : (M : ℝ) ^ 2 ≤ (C / t) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 2
    have h2 := mul_le_mul_of_nonneg_left h1 ht_pos.le
    have heq : t * (C / t) ^ 2 = C ^ 2 / t := by field_simp [ht_pos.ne']
    linarith only [h2, heq]
  have hlog_a_comb :
      t * G t + F t -
      2 * Real.exp (1 / 2 - C / 2) * (t * L1 (t / 2)) -
      2 * Real.exp (1 / 2 - C / 2) * L (t / 2) -
      C ^ 2 / t -
      (C / t) * (Real.log (Real.log (n : ℝ) + 2) + 2) ≤
      Real.log (OMA.S_oeis_a320235.a n : ℝ) := by
    have htS : t * G t - 2 * Real.exp (1 / 2 - C / 2) * (t * L1 (t / 2)) -
        C ^ 2 / t ≤ t * (S : ℝ) := by
      have h1 : G t - 2 * Real.exp (1 / 2 - C / 2) * L1 (t / 2) - (M : ℝ) ^ 2 ≤
          (S : ℝ) := by linarith only [hG_part_ge, hS_lower]
      have h2 := mul_le_mul_of_nonneg_left h1 ht_pos.le
      have h3 : t * (G t - 2 * Real.exp (1 / 2 - C / 2) * L1 (t / 2) - (M : ℝ) ^ 2) =
          t * G t - 2 * Real.exp (1 / 2 - C / 2) * (t * L1 (t / 2)) -
          t * (M : ℝ) ^ 2 := by ring
      linarith only [h2, h3, htMsq_le]
    have hstep1 :
        (t * G t - 2 * Real.exp (1 / 2 - C / 2) * (t * L1 (t / 2)) - C ^ 2 / t) +
        (F t - 2 * Real.exp (1 / 2 - C / 2) * L (t / 2)) -
        (C / t) * (Real.log (Real.log (n : ℝ) + 2) + 2) ≤
        t * (S : ℝ) +
        (∑ m ∈ Finset.Icc 1 M, 2 * ((m.divisors.card : ℕ) : ℝ) *
          Real.log (1 + Real.exp (-t * (m : ℝ)))) -
        (∑ m ∈ Finset.Icc 1 M, Real.log (2 * (m.divisors.card : ℝ) + 1)) :=
      sub_le_sub (add_le_add htS hF_part_ge) hdivlog_le
    have hstep2 :
        t * G t + F t -
        2 * Real.exp (1 / 2 - C / 2) * (t * L1 (t / 2)) -
        2 * Real.exp (1 / 2 - C / 2) * L (t / 2) -
        C ^ 2 / t -
        (C / t) * (Real.log (Real.log (n : ℝ) + 2) + 2) =
        (t * G t - 2 * Real.exp (1 / 2 - C / 2) * (t * L1 (t / 2)) - C ^ 2 / t) +
        (F t - 2 * Real.exp (1 / 2 - C / 2) * L (t / 2)) -
        (C / t) * (Real.log (Real.log (n : ℝ) + 2) + 2) := by ring
    rw [hstep2]
    exact le_trans hstep1 (le_trans hsum_choose_ge hlog_a_ge)
  have hdiv := div_le_div_of_nonneg_right hlog_a_comb hg_pos.le
  have hdiv_eq :
      (t * G t + F t -
      2 * Real.exp (1 / 2 - C / 2) * (t * L1 (t / 2)) -
      2 * Real.exp (1 / 2 - C / 2) * L (t / 2) -
      C ^ 2 / t -
      (C / t) * (Real.log (Real.log (n : ℝ) + 2) + 2)) / g n =
      t * G t / g n + F t / g n -
      2 * Real.exp (1 / 2 - C / 2) * (t * L1 (t / 2) / g n) -
      2 * Real.exp (1 / 2 - C / 2) * (L (t / 2) / g n) -
      C ^ 2 / (t * g n) -
      (C / (t * g n)) * (Real.log (Real.log (n : ℝ) + 2) + 2) := by ring
  rwa [hdiv_eq] at hdiv

private lemma lower_bound :
    ∀ b : ℝ, b < 1 → ∀ᶠ n : ℕ in atTop, b < Real.log (OMA.S_oeis_a320235.a n : ℝ) / g n := by
  intro b hb
  -- Choose c > 1 close to 1 so that 1 / c > (b + 1) / 2
  have hlim_inv : Tendsto (fun ε : ℝ => 1 / (1 + ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h : ContinuousAt (fun ε : ℝ => 1 / (1 + ε)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε0, hε_inv⟩ : ∃ ε : ℝ, 0 < ε ∧ (b + 1) / 2 < 1 / (1 + ε) := by
    have hev := (tendsto_order.mp hlim_inv).1 ((b + 1) / 2) (by linarith)
    obtain ⟨ε, hε1, hε2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε2, hε1⟩
  set c : ℝ := 1 + ε
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  -- Choose C >= 1 large enough so that the tail error is small
  set δ : ℝ := (1 / c - b) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hexp_lim : Tendsto (fun C : ℝ => (36 / (c * Real.pi ^ 2)) * Real.exp (1 / 2 - C / 2))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun C : ℝ => 1 / 2 - C / 2) atTop atBot := by
      have h : Tendsto (fun C : ℝ => C / 2) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      have hneg := tendsto_neg_atTop_atBot.comp h
      have hadd := tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.add_atBot hneg
      refine hadd.congr fun C => by dsimp only [Function.comp_apply]; ring
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (36 / (c * Real.pi ^ 2))
    simpa using h2
  obtain ⟨C, hC1, hC_small⟩ : ∃ C : ℝ, 1 ≤ C ∧
      (36 / (c * Real.pi ^ 2)) * Real.exp (1 / 2 - C / 2) < δ := by
    have hev := ((tendsto_order.mp hexp_lim).2 δ hδ0).and (eventually_ge_atTop (1 : ℝ))
    obtain ⟨C, h1, h2⟩ := hev.exists
    exact ⟨C, h2, h1⟩
  have hC0 : 0 < C := by linarith
  let t : ℕ → ℝ := fun n => c * t_n n
  -- Key limits for t n = c * t_n n
  have ht_zero : Tendsto t atTop (nhdsWithin 0 (Set.Ioi 0)) := tendsto_t_n_zero hc0
  have hlog_inv : Tendsto (fun n : ℕ => Real.log (1 / t n) / Real.log (n : ℝ))
      atTop (nhds (1 / 2)) := tendsto_log_inv_t_n_div_log hc0
  have hF_lim : Tendsto (fun n : ℕ => F (t n) / g n) atTop (nhds (1 / (2 * c))) := by
    have h1 := F_tendsto.comp ht_zero
    have h2 := (h1.mul hlog_inv).div_const c
    have hval : (1 : ℝ) * (1 / 2) / c = 1 / (2 * c) := by ring
    rw [hval] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      ht_zero.eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))] with n hn2 htoo
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hg_pos : 0 < g n := by dsimp [g]; positivity
    have ht_pos : 0 < t n := htoo.1
    have hlog_inv_pos : 0 < Real.log (1 / t n) :=
      Real.log_pos (by rw [one_lt_div ht_pos]; linarith [htoo.2])
    have htg := t_n_mul_g_eq hn2
    have hpi_ne : (Real.pi ^ 2 / 6 : ℝ) ≠ 0 := by positivity
    have hden_eq : (Real.pi ^ 2 / 6) * Real.log (n : ℝ) / t_n n = g n := by
      have htn_pos : 0 < t_n n := by
        have : 0 < c * t_n n := ht_pos
        nlinarith
      rw [div_eq_iff htn_pos.ne', mul_comm (g n), htg]
    dsimp only [Function.comp_apply]
    rw [← hden_eq]
    dsimp [t] at ht_pos hlog_inv_pos ⊢
    have htn_ne : t_n n ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ht_pos; exact lt_irrefl _ ht_pos
    field_simp [htn_ne, hlog_pos.ne', hlog_inv_pos.ne', hpi_ne, hc0.ne']
  have hG_div_n : Tendsto (fun n : ℕ => G (t n) / (n : ℝ)) atTop (nhds (1 / c ^ 2)) := by
    have h1 := G_tendsto.comp ht_zero
    have h2 := (h1.mul (hlog_inv.const_mul 2)).div_const (c ^ 2)
    have hval : (1 : ℝ) * (2 * (1 / 2)) / c ^ 2 = 1 / c ^ 2 := by ring
    rw [hval] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      ht_zero.eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))] with n hn2 htoo
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have ht_pos : 0 < t n := htoo.1
    have hlog_inv_pos : 0 < Real.log (1 / t n) :=
      Real.log_pos (by rw [one_lt_div ht_pos]; linarith [htoo.2])
    have htsq := t_n_sq_eq hn2
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    dsimp only [Function.comp_apply]
    dsimp [t] at ht_pos hlog_inv_pos ⊢
    rw [mul_pow, htsq]
    field_simp [hn_pos.ne', hlog_pos.ne', hlog_inv_pos.ne', hpi_ne, hc0.ne']
    ring
  have htG_div_g : Tendsto (fun n : ℕ => t n * G (t n) / g n) atTop (nhds (1 / (2 * c))) := by
    have h := (hG_div_n.const_mul c).div_const 2
    have hval : c * (1 / c ^ 2) / 2 = 1 / (2 * c) := by field_simp [hc0.ne']
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hg_pos : 0 < g n := by dsimp [g]; positivity
    have htn := t_n_mul_n_eq hn2
    have hg_eq : g n = 2 * (t_n n * (n : ℝ)) := by linarith
    dsimp [t]
    rw [hg_eq]
    have htn_ne : t_n n ≠ 0 := by
      intro h0; rw [h0, zero_mul, mul_zero] at hg_eq; linarith
    field_simp [hn_pos.ne', htn_ne]
  -- Tail limits: L(t/2) / g n and t * L1(t/2) / g n
  have hL_half_lim : Tendsto (fun n : ℕ => L (t n / 2) / g n)
      atTop (nhds (6 / (c * Real.pi ^ 2))) := by
    have h1 := (L_mul_tendsto (by norm_num : (0 : ℝ) < 1 / 2)).comp ht_zero
    have h2 := (h1.mul hlog_inv).const_mul (6 / (c * Real.pi ^ 2))
    have hval : (6 / (c * Real.pi ^ 2)) * (1 / (1 / 2) * (1 / 2)) = 6 / (c * Real.pi ^ 2) := by ring
    rw [hval] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      ht_zero.eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))] with n hn2 htoo
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hg_pos : 0 < g n := by dsimp [g]; positivity
    have ht_pos : 0 < t n := htoo.1
    have hlog_inv_pos : 0 < Real.log (1 / t n) :=
      Real.log_pos (by rw [one_lt_div ht_pos]; linarith [htoo.2])
    have htg := t_n_mul_g_eq hn2
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    have htn_ne : t_n n ≠ 0 := by
      intro h0; dsimp [t] at ht_pos; rw [h0, mul_zero] at ht_pos; exact lt_irrefl _ ht_pos
    have hden_eq : (Real.pi ^ 2 / 6) * Real.log (n : ℝ) / t_n n = g n := by
      rw [div_eq_iff htn_ne, mul_comm (g n), htg]
    dsimp only [Function.comp_apply]
    have hhalf : (1 / 2 : ℝ) * t n = t n / 2 := by ring
    rw [hhalf, ← hden_eq]
    dsimp [t] at ht_pos hlog_inv_pos ⊢
    field_simp [htn_ne, hlog_pos.ne', hlog_inv_pos.ne', hpi_ne, hc0.ne']
  have htL1_half_lim : Tendsto (fun n : ℕ => t n * L1 (t n / 2) / g n)
      atTop (nhds (12 / (c * Real.pi ^ 2))) := by
    have h1 := (L1_mul_tendsto (by norm_num : (0 : ℝ) < 1 / 2)).comp ht_zero
    have h2 := (h1.mul hlog_inv).const_mul (6 / (c * Real.pi ^ 2))
    have hval : (6 / (c * Real.pi ^ 2)) * (1 / (1 / 2) ^ 2 * (1 / 2)) =
        12 / (c * Real.pi ^ 2) := by ring
    rw [hval] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      ht_zero.eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))] with n hn2 htoo
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hg_pos : 0 < g n := by dsimp [g]; positivity
    have ht_pos : 0 < t n := htoo.1
    have hlog_inv_pos : 0 < Real.log (1 / t n) :=
      Real.log_pos (by rw [one_lt_div ht_pos]; linarith [htoo.2])
    have htg := t_n_mul_g_eq hn2
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    have htn_ne : t_n n ≠ 0 := by
      intro h0; dsimp [t] at ht_pos; rw [h0, mul_zero] at ht_pos; exact lt_irrefl _ ht_pos
    have hden_eq : (Real.pi ^ 2 / 6) * Real.log (n : ℝ) / t_n n = g n := by
      rw [div_eq_iff htn_ne, mul_comm (g n), htg]
    dsimp only [Function.comp_apply]
    have hhalf : (1 / 2 : ℝ) * t n = t n / 2 := by ring
    rw [hhalf, ← hden_eq]
    dsimp [t] at ht_pos hlog_inv_pos ⊢
    field_simp [htn_ne, hlog_pos.ne', hlog_inv_pos.ne', hpi_ne, hc0.ne']
  -- Error term limits: 1 / (t n ^ 2 * n) -> 0, (C / t n) / n -> 0, C^2 / (t n * g n) -> 0,
  -- and (C / (t n * g n)) * (log (log n + 2) + 2) -> 0
  have herr_inv_tsq : Tendsto (fun n : ℕ => 1 / (t n) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := 12 / (c ^ 2 * Real.pi ^ 2))).div_atTop tendsto_log_nat_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    dsimp [t]
    rw [mul_pow, t_n_sq_eq hn2]
    field_simp [hn_pos.ne', hlog_pos.ne', hpi_ne, hc0.ne']
  have herr_M_div_n : Tendsto (fun n : ℕ => (C / t n) / (n : ℝ)) atTop (nhds 0) := by
    have hmul_top : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop tendsto_log_nat_atTop
    have h := (tendsto_const_nhds (x := C / c)).div_atTop
      ((Real.tendsto_sqrt_atTop.comp
        (hmul_top.atTop_div_const (by norm_num : (0 : ℝ) < 12))).const_mul_atTop
        Real.pi_pos)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have htn := t_n_mul_n_eq hn2
    dsimp [t, g] at htn ⊢
    have hsq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 3) / 2 =
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 12) := by
      have h1 : 0 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 3) / 2 := by positivity
      have h2 : 0 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 12) := by positivity
      rw [← sq_eq_sq₀ h1 h2, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have htn' : t_n n * (n : ℝ) = Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 12) := by
      rw [htn, ← hsq]; ring
    rw [← htn']
    have htn_ne : t_n n ≠ 0 := by dsimp [t_n]; positivity
    field_simp [hn_pos.ne', hc0.ne', htn_ne]
  have herr_Csq : Tendsto (fun n : ℕ => C ^ 2 / (t n * g n)) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := 6 * C ^ 2 / (c * Real.pi ^ 2))).div_atTop tendsto_log_nat_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    dsimp [t]
    rw [mul_assoc, t_n_mul_g_eq hn2]
    field_simp [hlog_pos.ne', hpi_ne, hc0.ne']
  have herr_divlog : Tendsto (fun n : ℕ =>
      (C / (t n * g n)) * (Real.log (Real.log (n : ℝ) + 2) + 2)) atTop (nhds 0) := by
    have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ) + 2) / Real.log (n : ℝ))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log (x + 2) / (x + 2)) atTop (nhds 0) :=
        tendsto_log_div_self_real.comp (tendsto_id.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun x : ℝ => (x + 2) / x) atTop (nhds 1) := by
        have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add
          (tendsto_const_nhds (x := (2 : ℝ)) |>.div_atTop tendsto_id)
        rw [add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        dsimp only [id_eq]
        field_simp [hx.ne']
      have h3 := (h1.mul h2).comp tendsto_log_nat_atTop
      rw [zero_mul] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hne : Real.log (n : ℝ) + 2 ≠ 0 := by positivity
      dsimp only [Function.comp_apply]
      field_simp [hne, hlog_pos.ne']
    have h2div : Tendsto (fun n : ℕ => (2 : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    have hsum := (hloglog.add h2div).const_mul (6 * C / (c * Real.pi ^ 2))
    rw [add_zero, mul_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    dsimp [t]
    rw [mul_assoc, t_n_mul_g_eq hn2]
    field_simp [hlog_pos.ne', hpi_ne, hc0.ne']
  -- Main lower bound limit
  have hmain_lim : Tendsto (fun n : ℕ =>
      t n * G (t n) / g n + F (t n) / g n -
      2 * Real.exp (1 / 2 - C / 2) * (t n * L1 (t n / 2) / g n) -
      2 * Real.exp (1 / 2 - C / 2) * (L (t n / 2) / g n) -
      C ^ 2 / (t n * g n) -
      (C / (t n * g n)) * (Real.log (Real.log (n : ℝ) + 2) + 2))
      atTop
      (nhds (1 / c - 36 * Real.exp (1 / 2 - C / 2) / (c * Real.pi ^ 2))) := by
    have h := ((((htG_div_g.add hF_lim).sub
      (htL1_half_lim.const_mul (2 * Real.exp (1 / 2 - C / 2)))).sub
      (hL_half_lim.const_mul (2 * Real.exp (1 / 2 - C / 2)))).sub
      herr_Csq).sub herr_divlog
    convert h using 1
    ring
  have hb_lt_lim : b < 1 / c - 36 * Real.exp (1 / 2 - C / 2) / (c * Real.pi ^ 2) := by
    have heq : 36 * Real.exp (1 / 2 - C / 2) / (c * Real.pi ^ 2) =
        (36 / (c * Real.pi ^ 2)) * Real.exp (1 / 2 - C / 2) := by ring
    dsimp [δ] at hC_small
    linarith
  have hSM_lim : Tendsto (fun n : ℕ =>
      G (t n) / (n : ℝ) + 1 / (t n) ^ 2 / (n : ℝ) + (C / t n) / (n : ℝ))
      atTop (nhds (1 / c ^ 2)) := by
    simpa using (hG_div_n.add herr_inv_tsq).add herr_M_div_n
  have h1_lt : 1 / c ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hc0)]
    nlinarith
  have hC_lim_atTop : Tendsto (fun n : ℕ => C / t n) atTop atTop :=
    ((tendsto_inv_nhdsGT_zero.comp ht_zero).const_mul_atTop hC0).congr (fun n => by
      dsimp only [Function.comp_apply]; rw [div_eq_mul_inv])
  filter_upwards [(tendsto_order.mp hmain_lim).1 b hb_lt_lim,
    (tendsto_order.mp hSM_lim).2 1 h1_lt,
    eventually_ge_atTop 2,
    ht_zero.eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)),
    hC_lim_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with n hn_main hn_SM hn2 htoo hC_ge
  exact lt_of_lt_of_le hn_main (lower_bound_step hn2 htoo.1 htoo.2 hC_ge hn_SM)

private lemma main_proof : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => Real.log (OMA.S_oeis_a320235.a n : ℝ))
    (fun n : ℕ => Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 3)) := by
  change Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => Real.log (OMA.S_oeis_a320235.a n : ℝ)) g
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [tendsto_order]
    exact ⟨lower_bound, upper_bound⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    dsimp [g]
    positivity

end OMA.P_oeis_a320235

theorem OMA.solution : type_of% @OMA.S_oeis_a320235.main :=
  OMA.P_oeis_a320235.main_proof


