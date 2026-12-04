import OMAStatements.S_mo_282451

/-!
# Asymptotics of equal-sum partitions of a finite arithmetic progression (MathOverflow 282451)

Proves `OMA.S_mo_282451.main`: for coprime natural numbers `r < d`, the number `f d r m` of
subsets of `{d - r, 2d - r, ..., md - r}` summing to half the total sum satisfies
`f d r m ~ sqrt(6 / pi) * (1 / d) * 2^m / m^(3/2)` as `m -> infty` along `m` with even total sum.

Attribution: Problem posed by Wolfgang on MathOverflow (question 282451), with the asymptotic
formula suggested there by Anthony Quas (generalizing the Erdos-Moser / Sullivan asymptotics
for `d = 1, r = 0`).

Proof overview:
1. Exact Fourier inversion expresses `f d r m / 2^m = (1 / (2 pi)) * int_{-pi}^{pi} P_m(theta) dtheta`,
   where `P_m(theta) = prod_{k=1}^m cos((k d - r) theta)`. When `total d r m` is even,
   evenness and `theta |-> pi - theta` symmetry reduce this to `(2 / pi) * int_0^{pi/2} P_m(theta)`.
2. Split `[0, pi/2]` at `delta_m = pi / (2 d m)`.
3. On `[0, delta_m]`, rescale `u = d * m^(3/2) * theta` and apply dominated convergence:
   `|P_m(u / (d m^(3/2)))| <= exp(-u^2 / (6 pi^2))` and `P_m(u / (d m^(3/2))) -> exp(-u^2 / 6)`,
   giving limit `int_0^infty exp(-u^2 / 6) du = sqrt(3 pi / 2)`.
4. On `[delta_m, pi/2]`, `|P_m(theta)| <= exp(-1/2 * sum_{k=1}^m sin^2((k d - r) theta))` is
   exponentially small in `m`:
   - if `|sin(d theta)| >= 2/m`, the Dirichlet kernel bound gives `sum sin^2 >= m/4`;
   - if `|sin(d theta)| < 2/m`, write `d theta = j pi + eta` with `0 <= j < d` and `|eta| < pi/m`;
     for `j = 0`, terms `k in [m/4 + 1, m/2]` give `sum sin^2 >= m/512`;
     for `1 <= j < d`, coprimality of `d` and `r` bounds `j r / d` away from integers by `1/d`,
     so terms `k <= m/(2d)` give `sum sin^2 >= m/(4 d^3)`.
-/

namespace OMA.Proof_mo_282451

open Filter Topology MeasureTheory Finset
open scoped BigOperators

abbrev term := OMA.S_mo_282451.term
abbrev total := OMA.S_mo_282451.total
abbrev f := OMA.S_mo_282451.f

/-- The trigonometric product `prod_{k=1}^m cos((k d - r) theta)`. -/
noncomputable def trigProd (d r m : ℕ) (θ : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 m, Real.cos ((term d r k : ℝ) * θ)

private lemma term_cast {d r k : ℕ} (hr : r < d) (hk : 1 ≤ k) :
    (term d r k : ℝ) = (k : ℝ) * (d : ℝ) - (r : ℝ) := by
  have hle : r ≤ k * d := le_trans (le_of_lt hr) (Nat.le_mul_of_pos_left d (by omega))
  unfold term OMA.S_mo_282451.term
  rw [Nat.cast_sub hle, Nat.cast_mul]

/-! ### Part 1: Elementary trigonometric and exponential inequalities -/

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h : MonotoneOn (fun t : ℝ => t - Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact (Differentiable.sub differentiable_id Real.differentiable_sin).differentiableOn
    · intro t _
      have hd : HasDerivAt (fun t : ℝ => t - Real.sin t) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]
      linarith [Real.cos_le_one t]
  have := h (Set.mem_Ici.mpr le_rfl) hx hx
  simp at this
  linarith

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h : MonotoneOn (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact (Real.differentiable_cos.sub ((differentiable_const 1).sub
        ((differentiable_id.pow 2).div_const 2))).differentiableOn
    · intro t ht
      have hd : HasDerivAt (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2))
          (-Real.sin t - (0 - (2 * t ^ (2 - 1)) / 2)) t :=
        (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2))
      rw [hd.deriv]
      have hsin := sin_le_self_of_nonneg (le_of_lt (by simpa [interior_Ici] using ht))
      ring_nf
      linarith
  have := h (Set.mem_Ici.mpr le_rfl) hx hx
  simp at this
  linarith

private lemma self_sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h : MonotoneOn (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact (Real.differentiable_sin.sub (differentiable_id.sub
        ((differentiable_id.pow 3).div_const 6))).differentiableOn
    · intro t ht
      have hd : HasDerivAt (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6))
          (Real.cos t - (1 - (3 * t ^ (3 - 1)) / 6)) t :=
        (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6))
      rw [hd.deriv]
      have hcos := one_sub_sq_div_two_le_cos (le_of_lt (by simpa [interior_Ici] using ht))
      ring_nf at hcos ⊢
      linarith
  have := h (Set.mem_Ici.mpr le_rfl) hx hx
  simp at this
  linarith

private lemma cos_le_one_sub_sq_div_two_add_pow_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h : MonotoneOn (fun t : ℝ => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact ((((differentiable_const 1).sub ((differentiable_id.pow 2).div_const 2)).add
        ((differentiable_id.pow 4).div_const 24)).sub Real.differentiable_cos).differentiableOn
    · intro t ht
      have hd : HasDerivAt (fun t : ℝ => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
          (((0 - (2 * t ^ (2 - 1)) / 2) + (4 * t ^ (4 - 1)) / 24) - (-Real.sin t)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      rw [hd.deriv]
      have hsin := self_sub_cube_div_six_le_sin (le_of_lt (by simpa [interior_Ici] using ht))
      ring_nf at hsin ⊢
      linarith
  have := h (Set.mem_Ici.mpr le_rfl) hx hx
  simp at this
  linarith

private lemma exp_lower_le_cos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-(x ^ 2 / 2) - x ^ 4) ≤ Real.cos x := by
  have hexp : 1 + (x ^ 2 / 2 + x ^ 4) ≤ Real.exp (x ^ 2 / 2 + x ^ 4) := by
    linarith [Real.add_one_le_exp (x ^ 2 / 2 + x ^ 4)]
  have hmul : 1 ≤ (1 + (x ^ 2 / 2 + x ^ 4)) * (1 - x ^ 2 / 2) := by
    have h1 : (1 + (x ^ 2 / 2 + x ^ 4)) * (1 - x ^ 2 / 2) - 1 =
        (x ^ 2 / 2) ^ 2 * (3 - 4 * (x ^ 2 / 2)) := by ring
    have h2 : 0 ≤ (x ^ 2 / 2) ^ 2 * (3 - 4 * (x ^ 2 / 2)) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  have hpos : 0 < Real.exp (x ^ 2 / 2 + x ^ 4) := Real.exp_pos _
  have h1m : 0 ≤ 1 - x ^ 2 / 2 := by nlinarith
  have hprod : 1 ≤ Real.exp (x ^ 2 / 2 + x ^ 4) * (1 - x ^ 2 / 2) :=
    le_trans hmul (mul_le_mul_of_nonneg_right hexp h1m)
  have hle : Real.exp (-(x ^ 2 / 2) - x ^ 4) ≤ 1 - x ^ 2 / 2 := by
    rw [show -(x ^ 2 / 2) - x ^ 4 = -(x ^ 2 / 2 + x ^ 4) by ring, Real.exp_neg]
    have hinv := (inv_mul_le_iff₀ hpos).mpr (by simpa [mul_comm] using hprod)
    simpa using hinv
  exact le_trans hle (one_sub_sq_div_two_le_cos hx0)

private lemma cos_le_exp_upper {x : ℝ} (hx0 : 0 ≤ x) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2) + x ^ 4 / 24) := by
  have h1 := cos_le_one_sub_sq_div_two_add_pow_four hx0
  have h2 := Real.add_one_le_exp (-(x ^ 2 / 2) + x ^ 4 / 24)
  linarith

private lemma abs_cos_le_exp_neg_sin_sq_div_two (x : ℝ) :
    |Real.cos x| ≤ Real.exp (-(Real.sin x ^ 2) / 2) := by
  have hsq : Real.cos x ^ 2 ≤ Real.exp (-(Real.sin x ^ 2)) := by
    rw [Real.cos_sq']
    linarith [Real.add_one_le_exp (-(Real.sin x ^ 2))]
  have h2 : |Real.cos x| ^ 2 ≤ (Real.exp (-(Real.sin x ^ 2) / 2)) ^ 2 := by
    rw [sq_abs, ← Real.exp_nat_mul]
    convert hsq using 2
    ring
  have hpos : 0 ≤ Real.exp (-(Real.sin x ^ 2) / 2) := (Real.exp_pos _).le
  nlinarith [abs_nonneg (Real.cos x)]

private lemma abs_trigProd_le_exp_neg_sum_sin_sq (d r m : ℕ) (θ : ℝ) :
    |trigProd d r m θ| ≤
      Real.exp (-(1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2) := by
  unfold trigProd
  rw [Finset.abs_prod]
  calc
    ∏ k ∈ Finset.Icc 1 m, |Real.cos ((term d r k : ℝ) * θ)|
      ≤ ∏ k ∈ Finset.Icc 1 m, Real.exp (-(Real.sin ((term d r k : ℝ) * θ) ^ 2) / 2) :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          (fun k _ => abs_cos_le_exp_neg_sin_sq_div_two _)
    _ = Real.exp (∑ k ∈ Finset.Icc 1 m, -(Real.sin ((term d r k : ℝ) * θ) ^ 2) / 2) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-(1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

private lemma jordan_abs {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    2 / Real.pi * |x| ≤ |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos])
    rw [abs_of_nonneg hsin]
    exact Real.mul_le_sin h hx
  · rw [abs_of_nonpos h] at hx ⊢
    have hneg : 0 ≤ -x := by linarith
    have hsin : 0 ≤ Real.sin (-x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hneg (by linarith [Real.pi_pos])
    rw [← abs_neg (Real.sin x), ← Real.sin_neg, abs_of_nonneg hsin]
    exact Real.mul_le_sin hneg hx

private lemma sin_ge_of_mem_Icc {a x : ℝ} (ha0 : 0 ≤ a)
    (hlo : a ≤ x) (hhi : x ≤ Real.pi - a) :
    2 / Real.pi * a ≤ Real.sin x := by
  rcases le_total x (Real.pi / 2) with hx | hx
  · have h1 : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin (le_trans ha0 hlo) hx
    have h2 : 2 / Real.pi * a ≤ 2 / Real.pi * x :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    exact le_trans h2 h1
  · have h1 : Real.sin x = Real.sin (Real.pi - x) := (Real.sin_pi_sub x).symm
    rw [h1]
    have hlo' : a ≤ Real.pi - x := by linarith
    have hhi' : Real.pi - x ≤ Real.pi / 2 := by linarith
    have h2 : 2 / Real.pi * (Real.pi - x) ≤ Real.sin (Real.pi - x) :=
      Real.mul_le_sin (le_trans ha0 hlo') hhi'
    have h3 : 2 / Real.pi * a ≤ 2 / Real.pi * (Real.pi - x) :=
      mul_le_mul_of_nonneg_left hlo' (by positivity)
    exact le_trans h3 h2

private lemma sin_sq_int_mul_pi_sub (n : ℤ) (x : ℝ) :
    Real.sin ((n : ℝ) * Real.pi - x) ^ 2 = Real.sin x ^ 2 := by
  have h1 : (n : ℝ) * Real.pi - x = -x + (n : ℝ) * Real.pi := by ring
  rw [h1, Real.sin_add_int_mul_pi, mul_pow, Real.sin_neg, neg_sq]
  have h2 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    norm_num
  rw [h2, one_mul]

/-! ### Part 2: Exact Fourier inversion and symmetry reduction -/

private lemma integral_exp_int_mul_I (n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [intervalIntegral.integral_const, sub_neg_eq_add, two_mul]
  · have hne : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) / ((n : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (n : ℂ) * (t : ℂ) * Complex.I)
          ((n : ℂ) * Complex.I) θ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (n : ℂ)).mul_const Complex.I
      have h2 := (Complex.hasDerivAt_exp _).comp θ h1
      have h3 := h2.div_const ((n : ℂ) * Complex.I)
      simpa [F, hne] using h3
    have hint : IntervalIntegrable
        (fun θ : ℝ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, if_neg hn]
    have hper : Complex.exp ((n : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((n : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hdiff : (n : ℂ) * (Real.pi : ℂ) * Complex.I =
          (n : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hper]

private lemma prod_two_mul_cos_eq_sum_powerset (S : Finset ℕ) (w : ℕ → ℕ) (θ : ℝ) :
    (2 : ℂ) ^ S.card * ((∏ k ∈ S, Real.cos ((w k : ℝ) * θ) : ℝ) : ℂ) =
      ∑ A ∈ S.powerset,
        Complex.exp (((2 * (∑ k ∈ A, (w k : ℤ)) - ∑ k ∈ S, (w k : ℤ) : ℤ) : ℂ) *
          (θ : ℂ) * Complex.I) := by
  have h1 : (2 : ℂ) ^ S.card * ((∏ k ∈ S, Real.cos ((w k : ℝ) * θ) : ℝ) : ℂ) =
      ∏ k ∈ S, (Complex.exp (((w k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
        Complex.exp (-(((w k : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) := by
    rw [Complex.ofReal_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hsub : A ⊆ S := Finset.mem_powerset.mp hA
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hsum : ∑ k ∈ S \ A, (w k : ℤ) = (∑ k ∈ S, (w k : ℤ)) - ∑ k ∈ A, (w k : ℤ) := by
    have := Finset.sum_sdiff (f := fun k => (w k : ℤ)) hsub
    linarith
  have hL : ∑ k ∈ A, ((w k : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
      ((∑ k ∈ A, (w k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I := by
    rw [Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
  have hR : ∑ k ∈ S \ A, -(((w k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      -(((∑ k ∈ S \ A, (w k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [Finset.sum_neg_distrib, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hL, hR, hsum]
  push_cast
  ring

private lemma fourier_inversion (d r m : ℕ) :
    (f d r m : ℝ) = (2 : ℝ) ^ m / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi, trigProd d r m θ := by
  let S := Finset.Icc 1 m
  have hcard : S.card = m := by simp [S]
  have hC : ((2 : ℝ) ^ m * ∫ θ in (-Real.pi)..Real.pi, trigProd d r m θ : ℂ) =
      (2 * Real.pi : ℂ) * (f d r m : ℂ) := by
    have hofReal : ((∫ θ in (-Real.pi)..Real.pi, trigProd d r m θ : ℝ) : ℂ) =
        ∫ θ in (-Real.pi)..Real.pi, (trigProd d r m θ : ℂ) :=
      (intervalIntegral.integral_ofReal).symm
    calc
      ((2 : ℝ) ^ m * ∫ θ in (-Real.pi)..Real.pi, trigProd d r m θ : ℂ)
        = (2 : ℂ) ^ S.card * ∫ θ in (-Real.pi)..Real.pi, (trigProd d r m θ : ℂ) := by
            rw [hcard, hofReal]; push_cast; rfl
      _ = ∫ θ in (-Real.pi)..Real.pi, (2 : ℂ) ^ S.card * (trigProd d r m θ : ℂ) := by
            rw [intervalIntegral.integral_const_mul]
      _ = ∫ θ in (-Real.pi)..Real.pi, ∑ A ∈ S.powerset,
            Complex.exp (((2 * (∑ k ∈ A, (term d r k : ℤ)) -
              ∑ k ∈ S, (term d r k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
            refine intervalIntegral.integral_congr fun θ _ => ?_
            exact prod_two_mul_cos_eq_sum_powerset S (term d r) θ
      _ = ∑ A ∈ S.powerset, ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (((2 * (∑ k ∈ A, (term d r k : ℤ)) -
              ∑ k ∈ S, (term d r k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
            rw [intervalIntegral.integral_finsetSum]
            intro A _
            exact Continuous.intervalIntegrable (by fun_prop) _ _
      _ = ∑ A ∈ S.powerset,
            if (2 * (∑ k ∈ A, (term d r k : ℤ)) - ∑ k ∈ S, (term d r k : ℤ) : ℤ) = 0
            then (2 * Real.pi : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            exact integral_exp_int_mul_I _
      _ = (2 * Real.pi : ℂ) * (f d r m : ℂ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
            congr 2
            unfold f OMA.S_mo_282451.f OMA.S_mo_282451.total
            refine congrArg Finset.card (Finset.filter_congr fun A _ => ?_)
            change (2 * ∑ k ∈ A, (term d r k : ℤ)) - ∑ k ∈ S, (term d r k : ℤ) = 0 ↔
              2 * ∑ k ∈ A, term d r k = ∑ k ∈ S, term d r k
            have hA : (∑ k ∈ A, (term d r k : ℤ)) = ((∑ k ∈ A, term d r k : ℕ) : ℤ) := by
              push_cast; rfl
            have hS : (∑ k ∈ S, (term d r k : ℤ)) = ((∑ k ∈ S, term d r k : ℕ) : ℤ) := by
              push_cast; rfl
            rw [hA, hS]
            omega
  have hR : (2 : ℝ) ^ m * ∫ θ in (-Real.pi)..Real.pi, trigProd d r m θ =
      (2 * Real.pi) * (f d r m : ℝ) := by
    have hC' : (((2 : ℝ) ^ m * ∫ θ in (-Real.pi)..Real.pi, trigProd d r m θ : ℝ) : ℂ) =
        (((2 * Real.pi) * (f d r m : ℝ) : ℝ) : ℂ) := by
      push_cast
      exact hC
    exact Complex.ofReal_injective hC'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi] at hR ⊢
  linarith

private lemma trigProd_neg (d r m : ℕ) (θ : ℝ) : trigProd d r m (-θ) = trigProd d r m θ := by
  unfold trigProd
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [mul_neg, Real.cos_neg]

private lemma trigProd_pi_sub (d r m : ℕ) (heven : Even (total d r m)) (θ : ℝ) :
    trigProd d r m (Real.pi - θ) = trigProd d r m θ := by
  unfold trigProd
  have h1 : ∀ k ∈ Finset.Icc 1 m,
      Real.cos ((term d r k : ℝ) * (Real.pi - θ)) =
        (-1 : ℝ) ^ (term d r k) * Real.cos ((term d r k : ℝ) * θ) := by
    intro k _
    rw [mul_sub, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have htot : ∑ k ∈ Finset.Icc 1 m, term d r k = total d r m := rfl
  rw [htot, Even.neg_one_pow heven, one_mul]

private lemma fourier_half_pi (d r m : ℕ) (heven : Even (total d r m)) :
    (f d r m : ℝ) = (2 : ℝ) ^ m * (2 / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), trigProd d r m θ := by
  rw [fourier_inversion]
  have hint : ∀ a b : ℝ, IntervalIntegrable (trigProd d r m) volume a b := fun a b =>
    Continuous.intervalIntegrable (by unfold trigProd; fun_prop) a b
  have h1 : ∫ θ in (-Real.pi)..Real.pi, trigProd d r m θ =
      (∫ θ in (-Real.pi)..(0 : ℝ), trigProd d r m θ) +
      (∫ θ in (0 : ℝ)..Real.pi, trigProd d r m θ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), trigProd d r m θ =
      ∫ θ in (0 : ℝ)..Real.pi, trigProd d r m θ := by
    have hcomp := intervalIntegral.integral_comp_neg (f := trigProd d r m) (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ => trigProd_neg d r m θ
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, trigProd d r m θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), trigProd d r m θ) +
      (∫ θ in (Real.pi / 2)..Real.pi, trigProd d r m θ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hsym : ∫ θ in (Real.pi / 2)..Real.pi, trigProd d r m θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), trigProd d r m θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left (f := trigProd d r m) Real.pi
      (a := (0 : ℝ)) (b := Real.pi / 2)
    have hsub1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have hsub2 : Real.pi - 0 = Real.pi := sub_zero Real.pi
    rw [hsub1, hsub2] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ => trigProd_pi_sub d r m heven θ
  rw [h1, hneg, h2, hsym]
  ring

/-! ### Part 3: Exponential decay on the tail `[pi / (2 d m), pi / 2]` -/

private lemma dirichlet_cos_bound {d r : ℕ} (hr : r < d) (m : ℕ) (θ : ℝ)
    (hsin : Real.sin ((d : ℝ) * θ) ≠ 0) :
    |∑ k ∈ Finset.Icc 1 m, Real.cos (2 * ((term d r k : ℝ) * θ))| ≤
      1 / |Real.sin ((d : ℝ) * θ)| := by
  have htele : 2 * Real.sin ((d : ℝ) * θ) *
      ∑ k ∈ Finset.Icc 1 m, Real.cos (2 * ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ) =
      Real.sin ((2 * (m : ℝ) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ) -
      Real.sin (((d : ℝ) - 2 * (r : ℝ)) * θ) := by
    induction m with
    | zero =>
      simp
      ring_nf
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      have hprod : 2 * Real.sin ((d : ℝ) * θ) *
          Real.cos (2 * (((m + 1 : ℕ) : ℝ) * (d : ℝ) - (r : ℝ)) * θ) =
          Real.sin ((2 * ((m + 1 : ℕ) : ℝ) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ) -
          Real.sin ((2 * (m : ℝ) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ) := by
        have hss := Real.sin_sub_sin
          ((2 * ((m + 1 : ℕ) : ℝ) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ)
          ((2 * (m : ℝ) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ)
        push_cast at hss ⊢
        have ha : ((2 * ((m : ℝ) + 1) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ -
            (2 * (m : ℝ) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ) / 2 = (d : ℝ) * θ := by ring
        have hb : ((2 * ((m : ℝ) + 1) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ +
            (2 * (m : ℝ) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ) / 2 =
            2 * (((m : ℝ) + 1) * (d : ℝ) - (r : ℝ)) * θ := by ring
        rw [ha, hb] at hss
        linarith
      rw [hprod]
      ring
  have hcast :
      ∑ k ∈ Finset.Icc 1 m, Real.cos (2 * ((term d r k : ℝ) * θ)) =
      ∑ k ∈ Finset.Icc 1 m, Real.cos (2 * ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [term_cast hr (Finset.mem_Icc.mp hk).1]
    ring_nf
  rw [hcast]
  have habs : 2 * |Real.sin ((d : ℝ) * θ)| *
      |∑ k ∈ Finset.Icc 1 m, Real.cos (2 * ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ)| ≤ 2 := by
    have hmul : 2 * |Real.sin ((d : ℝ) * θ)| *
        |∑ k ∈ Finset.Icc 1 m, Real.cos (2 * ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ)| =
        |2 * Real.sin ((d : ℝ) * θ) *
          ∑ k ∈ Finset.Icc 1 m, Real.cos (2 * ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hmul, htele]
    calc
      |Real.sin ((2 * (m : ℝ) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ) -
          Real.sin (((d : ℝ) - 2 * (r : ℝ)) * θ)|
        ≤ |Real.sin ((2 * (m : ℝ) * (d : ℝ) - 2 * (r : ℝ) + (d : ℝ)) * θ)| +
          |Real.sin (((d : ℝ) - 2 * (r : ℝ)) * θ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have hpos : 0 < |Real.sin ((d : ℝ) * θ)| := abs_pos.mpr hsin
  rw [le_div_iff₀ hpos]
  nlinarith

private lemma sum_sin_sq_case1 {d r m : ℕ} (hr : r < d) (hm8 : 8 ≤ m) {θ : ℝ}
    (hsin : 2 / (m : ℝ) ≤ |Real.sin ((d : ℝ) * θ)|) :
    (m : ℝ) / (512 * (d : ℝ) ^ 3) ≤
      ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  have hne : Real.sin ((d : ℝ) * θ) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hsin
    have : (0 : ℝ) < 2 / (m : ℝ) := by positivity
    linarith
  have hdir := dirichlet_cos_bound hr m θ hne
  have hsin_inv : 1 / |Real.sin ((d : ℝ) * θ)| ≤ (m : ℝ) / 2 := by
    rw [div_le_iff₀ (abs_pos.mpr hne)]
    have := (div_le_iff₀ hm0).mp hsin
    linarith
  have hcos_le : ∑ k ∈ Finset.Icc 1 m, Real.cos (2 * ((term d r k : ℝ) * θ)) ≤ (m : ℝ) / 2 :=
    le_trans (le_abs_self _) (le_trans hdir hsin_inv)
  have hident : ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2 =
      (m : ℝ) / 2 - (1 / 2 : ℝ) *
        ∑ k ∈ Finset.Icc 1 m, Real.cos (2 * ((term d r k : ℝ) * θ)) := by
    have hterm : ∀ k ∈ Finset.Icc 1 m,
        Real.sin ((term d r k : ℝ) * θ) ^ 2 =
          (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (2 * ((term d r k : ℝ) * θ)) := by
      intro k _
      rw [Real.sin_sq_eq_half_sub]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hident]
  have hquarter : (m : ℝ) / (512 * (d : ℝ) ^ 3) ≤ (m : ℝ) / 4 := by
    apply div_le_div_of_nonneg_left hm0.le (by positivity)
    nlinarith
  linarith

private lemma sum_sin_sq_case2 {d r m : ℕ} (hr : r < d) (hm8 : 8 ≤ m) {θ : ℝ}
    (hdt_ge : Real.pi / (2 * (m : ℝ)) ≤ (d : ℝ) * θ)
    (hdt_lt : (d : ℝ) * θ < Real.pi / (m : ℝ)) :
    (m : ℝ) / (512 * (d : ℝ) ^ 3) ≤
      ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  have hθ0 : 0 ≤ θ := by nlinarith [show (0 : ℝ) ≤ Real.pi / (2 * (m : ℝ)) by positivity]
  let T := Finset.Icc (m / 4 + 1) (m / 2)
  have hTsub : T ⊆ Finset.Icc 1 m := by
    intro k hk
    simp only [T, Finset.mem_Icc] at hk ⊢
    omega
  have hTcard : (m : ℝ) / 8 ≤ (T.card : ℝ) := by
    have hnat : m ≤ 8 * T.card := by
      simp only [T, Nat.card_Icc]
      omega
    have hR : (m : ℝ) ≤ 8 * (T.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hterm_ge : ∀ k ∈ T, (1 / 64 : ℝ) ≤ Real.sin ((term d r k : ℝ) * θ) ^ 2 := by
    intro k hk
    simp only [T, Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := by omega
    have hcast := term_cast hr hk1
    have hlo_arg : Real.pi / 16 ≤ (term d r k : ℝ) * θ := by
      have hk_sub : (m : ℝ) / 8 ≤ (k : ℝ) - 1 := by
        have hnat : m ≤ 8 * (k - 1) := by omega
        have hR : (m : ℝ) ≤ 8 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hk1, Nat.cast_one] at hR
        linarith
      have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_of_lt hr)
      have hterm_lo : ((k : ℝ) - 1) * (d : ℝ) ≤ (term d r k : ℝ) := by
        rw [hcast]; nlinarith
      calc
        Real.pi / 16 = ((m : ℝ) / 8) * (Real.pi / (2 * (m : ℝ))) := by
          field_simp [hm0.ne']; ring
        _ ≤ ((k : ℝ) - 1) * ((d : ℝ) * θ) :=
          mul_le_mul hk_sub hdt_ge (by positivity) (by linarith)
        _ = (((k : ℝ) - 1) * (d : ℝ)) * θ := by ring
        _ ≤ (term d r k : ℝ) * θ := mul_le_mul_of_nonneg_right hterm_lo hθ0
    have hhi_arg : (term d r k : ℝ) * θ ≤ Real.pi / 2 := by
      have hk_le : (k : ℝ) ≤ (m : ℝ) / 2 := by
        have hnat : 2 * k ≤ m := by omega
        have hR : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        linarith
      have hterm_hi : (term d r k : ℝ) ≤ (k : ℝ) * (d : ℝ) := by
        rw [hcast]; linarith [Nat.cast_nonneg (α := ℝ) r]
      calc
        (term d r k : ℝ) * θ ≤ ((k : ℝ) * (d : ℝ)) * θ :=
          mul_le_mul_of_nonneg_right hterm_hi hθ0
        _ = (k : ℝ) * ((d : ℝ) * θ) := by ring
        _ ≤ ((m : ℝ) / 2) * (Real.pi / (m : ℝ)) :=
          mul_le_mul hk_le hdt_lt.le (by positivity) (by positivity)
        _ = Real.pi / 2 := by field_simp [hm0.ne']
    have hsin_ge : (1 / 8 : ℝ) ≤ Real.sin ((term d r k : ℝ) * θ) := by
      have h1 := Real.mul_le_sin (le_trans (by positivity) hlo_arg) hhi_arg
      have h2 : (1 / 8 : ℝ) = 2 / Real.pi * (Real.pi / 16) := by
        field_simp [hpi0.ne']; ring
      have h3 : 2 / Real.pi * (Real.pi / 16) ≤ 2 / Real.pi * ((term d r k : ℝ) * θ) :=
        mul_le_mul_of_nonneg_left hlo_arg (by positivity)
      linarith
    nlinarith
  calc
    (m : ℝ) / (512 * (d : ℝ) ^ 3) ≤ (m : ℝ) / 512 := by
      apply div_le_div_of_nonneg_left hm0.le (by positivity)
      nlinarith
    _ = (m : ℝ) / 8 * (1 / 64 : ℝ) := by ring
    _ ≤ (T.card : ℝ) * (1 / 64 : ℝ) := by nlinarith
    _ = ∑ _k ∈ T, (1 / 64 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ T, Real.sin ((term d r k : ℝ) * θ) ^ 2 := Finset.sum_le_sum hterm_ge
    _ ≤ ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => sq_nonneg _)

private lemma sum_sin_sq_case3 {d r m j : ℕ} (hr : r < d) (hcop : Nat.Coprime d r)
    (hm4d : 4 * d ≤ m) (hj_pos : 0 < j) (hj_lt_d : j < d) {θ η : ℝ}
    (hη_def : η = (d : ℝ) * θ - (j : ℝ) * Real.pi)
    (hη_lt : |η| < Real.pi / (m : ℝ)) :
    (m : ℝ) / (512 * (d : ℝ) ^ 3) ≤
      ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hndvd : ¬ (d ∣ j * r) := by
    intro hdvd
    have hdj : d ∣ j := hcop.dvd_of_dvd_mul_right hdvd
    exact absurd (Nat.le_of_dvd hj_pos hdj) (by omega)
  let q : ℕ := (j * r) % d
  let s : ℕ := (j * r) / d
  have hq_pos : 1 ≤ q := by
    have hq_ne : q ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hq_lt : q < d := Nat.mod_lt _ (by omega)
  have hjr : j * r = d * s + q := (Nat.div_add_mod (j * r) d).symm
  let T := Finset.Icc 1 (m / (2 * d))
  have hTsub : T ⊆ Finset.Icc 1 m := by
    intro k hk
    simp only [T, Finset.mem_Icc] at hk ⊢
    exact ⟨hk.1, le_trans hk.2 (Nat.div_le_self m (2 * d))⟩
  have hTcard : (m : ℝ) / (4 * (d : ℝ)) ≤ (T.card : ℝ) := by
    have hnat : m ≤ 4 * d * (m / (2 * d)) := by
      have hdiv : 2 * d * (m / (2 * d)) + m % (2 * d) = m := Nat.div_add_mod m (2 * d)
      have hmod : m % (2 * d) < 2 * d := Nat.mod_lt m (by omega)
      have hq1 : 1 ≤ m / (2 * d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hmul2 : 2 * d ≤ 2 * d * (m / (2 * d)) := Nat.le_mul_of_pos_right (2 * d) (by omega)
      have h4 : 4 * d * (m / (2 * d)) = 2 * d * (m / (2 * d)) + 2 * d * (m / (2 * d)) := by ring
      omega
    have hcardT : T.card = m / (2 * d) := by simp [T]
    rw [hcardT]
    have hR : (m : ℝ) ≤ 4 * (d : ℝ) * ((m / (2 * d) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hterm_ge : ∀ k ∈ T, 1 / (d : ℝ) ^ 2 ≤ Real.sin ((term d r k : ℝ) * θ) ^ 2 := by
    intro k hk
    simp only [T, Finset.mem_Icc] at hk
    have hcast := term_cast hr hk.1
    let xk : ℝ := (q : ℝ) * Real.pi / (d : ℝ) -
        ((k : ℝ) * (d : ℝ) - (r : ℝ)) / (d : ℝ) * η
    have hsin_eq' : Real.sin ((term d r k : ℝ) * θ) ^ 2 = Real.sin xk ^ 2 := by
      have hθ_eq : θ = ((j : ℝ) * Real.pi + η) / (d : ℝ) := by
        rw [hη_def]; field_simp [hd0.ne']; ring
      have hjrR : (j : ℝ) * (r : ℝ) = (d : ℝ) * (s : ℝ) + (q : ℝ) := by exact_mod_cast hjr
      have harg : (term d r k : ℝ) * θ = (((k * j : ℕ) - (s : ℤ) : ℤ) : ℝ) * Real.pi - xk := by
        rw [hcast, hθ_eq]
        dsimp [xk]
        push_cast
        field_simp [hd0.ne']
        nlinarith [hjrR]
      rw [harg, sin_sq_int_mul_pi_sub]
    rw [hsin_eq']
    have hshift : |((k : ℝ) * (d : ℝ) - (r : ℝ)) / (d : ℝ) * η| ≤ Real.pi / (2 * (d : ℝ)) := by
      have hcoeff_nn : 0 ≤ ((k : ℝ) * (d : ℝ) - (r : ℝ)) / (d : ℝ) := by
        rw [← hcast]; positivity
      have hcoeff_le : ((k : ℝ) * (d : ℝ) - (r : ℝ)) / (d : ℝ) ≤ (m : ℝ) / (2 * (d : ℝ)) := by
        have hk_le : (k : ℝ) ≤ (m : ℝ) / (2 * (d : ℝ)) := by
          have hnat : 2 * d * k ≤ m := by
            have := Nat.mul_le_mul_left (2 * d) hk.2
            exact le_trans this (Nat.mul_div_le m (2 * d))
          have hR : 2 * (d : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hle1 : ((k : ℝ) * (d : ℝ) - (r : ℝ)) / (d : ℝ) ≤ (k : ℝ) := by
          rw [div_le_iff₀ hd0]
          linarith [Nat.cast_nonneg (α := ℝ) r]
        exact le_trans hle1 hk_le
      rw [abs_mul, abs_of_nonneg hcoeff_nn]
      calc
        ((k : ℝ) * (d : ℝ) - (r : ℝ)) / (d : ℝ) * |η|
          ≤ ((m : ℝ) / (2 * (d : ℝ))) * (Real.pi / (m : ℝ)) :=
            mul_le_mul hcoeff_le hη_lt.le (abs_nonneg _) (by positivity)
        _ = Real.pi / (2 * (d : ℝ)) := by field_simp [hm0.ne', hd0.ne']
    have hq_lo : Real.pi / (d : ℝ) ≤ (q : ℝ) * Real.pi / (d : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
      have := mul_le_mul_of_nonneg_right hq1 hpi0.le
      exact div_le_div_of_nonneg_right (by linarith) hd0.le
    have hq_hi : (q : ℝ) * Real.pi / (d : ℝ) ≤ Real.pi - Real.pi / (d : ℝ) := by
      have hqd : (q : ℝ) ≤ (d : ℝ) - 1 := by
        have hnat : q + 1 ≤ d := hq_lt
        have hR : (q : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hnat
        linarith
      have h1 : (q : ℝ) * Real.pi / (d : ℝ) ≤ ((d : ℝ) - 1) * Real.pi / (d : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqd hpi0.le) hd0.le
      have h2 : ((d : ℝ) - 1) * Real.pi / (d : ℝ) = Real.pi - Real.pi / (d : ℝ) := by
        field_simp [hd0.ne']
      linarith
    have hxk_lo : Real.pi / (2 * (d : ℝ)) ≤ xk := by
      have h := (abs_le.mp hshift).2
      dsimp [xk]
      have hhalf : Real.pi / (d : ℝ) - Real.pi / (2 * (d : ℝ)) = Real.pi / (2 * (d : ℝ)) := by
        field_simp [hd0.ne']; ring
      linarith
    have hxk_hi : xk ≤ Real.pi - Real.pi / (2 * (d : ℝ)) := by
      have h := (abs_le.mp hshift).1
      dsimp [xk]
      have hhalf : Real.pi - Real.pi / (d : ℝ) + Real.pi / (2 * (d : ℝ)) =
          Real.pi - Real.pi / (2 * (d : ℝ)) := by
        field_simp [hd0.ne']; ring
      linarith
    have hsin_ge : 1 / (d : ℝ) ≤ Real.sin xk := by
      have h1 := sin_ge_of_mem_Icc (a := Real.pi / (2 * (d : ℝ))) (by positivity) hxk_lo hxk_hi
      have h2 : 2 / Real.pi * (Real.pi / (2 * (d : ℝ))) = 1 / (d : ℝ) := by
        field_simp [hpi0.ne', hd0.ne']
      linarith
    have hsq : (1 / (d : ℝ)) ^ 2 ≤ Real.sin xk ^ 2 := by
      have hdinv : 0 ≤ 1 / (d : ℝ) := by positivity
      nlinarith
    simpa [one_div, inv_pow] using hsq
  calc
    (m : ℝ) / (512 * (d : ℝ) ^ 3) ≤ (m : ℝ) / (4 * (d : ℝ) ^ 3) := by
      apply div_le_div_of_nonneg_left hm0.le (by positivity)
      have hd3pos : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
      linarith
    _ = (m : ℝ) / (4 * (d : ℝ)) * (1 / (d : ℝ) ^ 2) := by
      field_simp [hd0.ne']
    _ ≤ (T.card : ℝ) * (1 / (d : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hTcard (by positivity)
    _ = ∑ _k ∈ T, (1 / (d : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ T, Real.sin ((term d r k : ℝ) * θ) ^ 2 := Finset.sum_le_sum hterm_ge
    _ ≤ ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => sq_nonneg _)

private lemma sum_sin_sq_tail_lower {d r : ℕ} (hr : r < d) (hcop : Nat.Coprime d r)
    {m : ℕ} (hm8 : 8 ≤ m) (hm4d : 4 * d ≤ m) {θ : ℝ}
    (hlo : Real.pi / (2 * (d : ℝ) * (m : ℝ)) ≤ θ) (hhi : θ ≤ Real.pi / 2) :
    (m : ℝ) / (512 * (d : ℝ) ^ 3) ≤
      ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  by_cases hsin : 2 / (m : ℝ) ≤ |Real.sin ((d : ℝ) * θ)|
  · exact sum_sin_sq_case1 hr hm8 hsin
  · push Not at hsin
    have hθ0 : 0 ≤ θ := le_trans (by positivity) hlo
    set j : ℕ := ⌊(d : ℝ) * θ / Real.pi + 1 / 2⌋₊ with hj_def
    have hnonneg : 0 ≤ (d : ℝ) * θ / Real.pi + 1 / 2 := by positivity
    have hj_le : (j : ℝ) ≤ (d : ℝ) * θ / Real.pi + 1 / 2 := Nat.floor_le hnonneg
    have hj_gt : (d : ℝ) * θ / Real.pi + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    set η : ℝ := (d : ℝ) * θ - (j : ℝ) * Real.pi with hη_def
    have hη_abs : |η| ≤ Real.pi / 2 := by
      rw [abs_le]
      have h1 : (j : ℝ) * Real.pi ≤ (d : ℝ) * θ + Real.pi / 2 := by
        have := mul_le_mul_of_nonneg_right hj_le hpi0.le
        field_simp [hpi0.ne'] at this
        linarith
      have h2 : (d : ℝ) * θ + Real.pi / 2 < ((j : ℝ) + 1) * Real.pi := by
        have := mul_lt_mul_of_pos_right hj_gt hpi0
        field_simp [hpi0.ne'] at this
        linarith
      constructor <;> linarith
    have hsin_eq : |Real.sin η| = |Real.sin ((d : ℝ) * θ)| := by
      have hdt : (d : ℝ) * θ = η + (j : ℝ) * Real.pi := by linarith
      rw [hdt, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hη_lt : |η| < Real.pi / (m : ℝ) := by
      have hjor := jordan_abs hη_abs
      rw [hsin_eq] at hjor
      have h1 : 2 / Real.pi * |η| < 2 / (m : ℝ) := lt_of_le_of_lt hjor hsin
      have h2 : |η| < (2 / (m : ℝ)) / (2 / Real.pi) :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 / Real.pi)).mpr (by linarith)
      have h3 : (2 / (m : ℝ)) / (2 / Real.pi) = Real.pi / (m : ℝ) := by
        field_simp [hpi0.ne', hm0.ne']
      linarith
    have hj_lt_d : j < d := by
      have h1 : (j : ℝ) * Real.pi < (d : ℝ) * (Real.pi / 2) + Real.pi / (m : ℝ) := by
        have hη_neg : -η < Real.pi / (m : ℝ) := (abs_lt.mp hη_lt).1 |> fun h => by linarith
        have hdt_le : (d : ℝ) * θ ≤ (d : ℝ) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hhi hd0.le
        linarith
      have hm8R : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
      have h2 : Real.pi / (m : ℝ) ≤ Real.pi / 8 :=
        div_le_div_of_nonneg_left hpi0.le (by positivity) hm8R
      have h3 : (j : ℝ) * Real.pi < ((d : ℝ) / 2 + 1 / 8) * Real.pi := by linarith
      have h4 : (j : ℝ) < (d : ℝ) / 2 + 1 / 8 := by nlinarith
      by_cases hd_eq : d = 1
      · subst hd_eq
        have : (j : ℝ) < 1 := by norm_num at h4; linarith
        have : j < 1 := by exact_mod_cast this
        omega
      · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
        have : (j : ℝ) < (d : ℝ) := by linarith
        exact_mod_cast this
    by_cases hj0 : j = 0
    · have hdt_eq : (d : ℝ) * θ = η := by simp [hη_def, hj0]
      have hdt_lt : (d : ℝ) * θ < Real.pi / (m : ℝ) := by
        have hη_nn : 0 ≤ η := by linarith [mul_nonneg hd0.le hθ0]
        rw [hdt_eq, ← abs_of_nonneg hη_nn]
        exact hη_lt
      have hdt_ge : Real.pi / (2 * (m : ℝ)) ≤ (d : ℝ) * θ := by
        have := mul_le_mul_of_nonneg_left hlo hd0.le
        have hsimp : (d : ℝ) * (Real.pi / (2 * (d : ℝ) * (m : ℝ))) = Real.pi / (2 * (m : ℝ)) := by
          field_simp [hd0.ne', hm0.ne']
        linarith
      exact sum_sin_sq_case2 hr hm8 hdt_ge hdt_lt
    · exact sum_sin_sq_case3 hr hcop hm4d (Nat.pos_of_ne_zero hj0) hj_lt_d hη_def hη_lt

private lemma tail_integral_tendsto_zero {d r : ℕ} (hr : r < d) (hcop : Nat.Coprime d r) :
    Tendsto (fun m : ℕ => (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
        ∫ θ in (Real.pi / (2 * (d : ℝ) * (m : ℝ)))..(Real.pi / 2), trigProd d r m θ)
      atTop (𝓝 0) := by
  let c : ℝ := 1 / (1024 * (d : ℝ) ^ 3)
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc0 : 0 < c := by positivity
  have hbound : ∀ᶠ m : ℕ in atTop,
      |(d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
        ∫ θ in (Real.pi / (2 * (d : ℝ) * (m : ℝ)))..(Real.pi / 2), trigProd d r m θ| ≤
      (d : ℝ) * (Real.pi / 2) * ((m : ℝ) ^ 2 * Real.exp (-c * (m : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop (max 8 (4 * d))] with m hm
    have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm
    have hm4d : 4 * d ≤ m := le_trans (le_max_right _ _) hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hle_end : Real.pi / (2 * (d : ℝ) * (m : ℝ)) ≤ Real.pi / 2 := by
      have hdm : (1 : ℝ) ≤ (d : ℝ) * (m : ℝ) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    have hpt : ∀ θ ∈ Set.uIoc (Real.pi / (2 * (d : ℝ) * (m : ℝ))) (Real.pi / 2),
        ‖trigProd d r m θ‖ ≤ Real.exp (-c * (m : ℝ)) := by
      intro θ hθ
      rw [Set.uIoc_of_le hle_end] at hθ
      rw [Real.norm_eq_abs]
      have h1 := abs_trigProd_le_exp_neg_sum_sin_sq d r m θ
      have h2 := sum_sin_sq_tail_lower hr hcop hm8 hm4d (le_of_lt hθ.1) hθ.2
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have hc_eq : -c * (m : ℝ) = -(1 / 2 : ℝ) * ((m : ℝ) / (512 * (d : ℝ) ^ 3)) := by
        dsimp [c]; ring
      rw [hc_eq]
      nlinarith
    have hint_norm : |∫ θ in (Real.pi / (2 * (d : ℝ) * (m : ℝ)))..(Real.pi / 2), trigProd d r m θ| ≤
        Real.exp (-c * (m : ℝ)) * (Real.pi / 2) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at h1
      have hlen : |Real.pi / 2 - Real.pi / (2 * (d : ℝ) * (m : ℝ))| ≤ Real.pi / 2 := by
        rw [abs_of_nonneg (by linarith)]
        linarith [show (0 : ℝ) ≤ Real.pi / (2 * (d : ℝ) * (m : ℝ)) by positivity]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hlen (Real.exp_pos _).le)
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (m : ℝ) := Real.sqrt_sq (by positivity)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)))]
    calc
      (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
          |∫ θ in (Real.pi / (2 * (d : ℝ) * (m : ℝ)))..(Real.pi / 2), trigProd d r m θ|
        ≤ (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) * (Real.exp (-c * (m : ℝ)) * (Real.pi / 2)) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ ≤ (d : ℝ) * ((m : ℝ) * (m : ℝ)) * (Real.exp (-c * (m : ℝ)) * (Real.pi / 2)) := by
          gcongr
      _ = (d : ℝ) * (Real.pi / 2) * ((m : ℝ) ^ 2 * Real.exp (-c * (m : ℝ))) := by ring
  have hdecay : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * Real.exp (-c * (m : ℝ))) atTop (𝓝 0) := by
    have hupper : ∀ᶠ m : ℕ in atTop,
        ‖(m : ℝ) ^ 2 * Real.exp (-c * (m : ℝ))‖ ≤ (27 / c ^ 3) * (1 / (m : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : c * (m : ℝ) / 3 ≤ Real.exp (c * (m : ℝ) / 3) := by
        linarith [Real.add_one_le_exp (c * (m : ℝ) / 3)]
      have h3 : (c * (m : ℝ) / 3) ^ 3 ≤ Real.exp (c * (m : ℝ)) := by
        calc
          (c * (m : ℝ) / 3) ^ 3 ≤ Real.exp (c * (m : ℝ) / 3) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1 3
          _ = Real.exp (3 * (c * (m : ℝ) / 3)) := (Real.exp_nat_mul _ 3).symm
          _ = Real.exp (c * (m : ℝ)) := by congr 1; ring
      have hexp_pos : 0 < Real.exp (c * (m : ℝ)) := Real.exp_pos _
      have hinv : Real.exp (-c * (m : ℝ)) ≤ 27 / (c ^ 3 * (m : ℝ) ^ 3) := by
        rw [show -c * (m : ℝ) = -(c * (m : ℝ)) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hexp_pos.le)
        rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
        have hpow : (c * (m : ℝ) / 3) ^ 3 = c ^ 3 * (m : ℝ) ^ 3 / 27 := by ring
        rw [hpow] at hmul
        linarith
      calc
        (m : ℝ) ^ 2 * Real.exp (-c * (m : ℝ))
          ≤ (m : ℝ) ^ 2 * (27 / (c ^ 3 * (m : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
        _ = (27 / c ^ 3) * (1 / (m : ℝ)) := by field_simp [hc0.ne', hm0.ne']
    have hlim0 : Tendsto (fun m : ℕ => (27 / c ^ 3) * (1 / (m : ℝ))) atTop (𝓝 0) := by
      rw [← mul_zero (27 / c ^ 3)]
      exact tendsto_one_div_atTop_nhds_zero_nat.const_mul (27 / c ^ 3)
    exact squeeze_zero_norm' hupper hlim0
  have htop : Tendsto (fun m : ℕ => (d : ℝ) * (Real.pi / 2) *
      ((m : ℝ) ^ 2 * Real.exp (-c * (m : ℝ)))) atTop (𝓝 0) := by
    simpa using hdecay.const_mul ((d : ℝ) * (Real.pi / 2))
  exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbound) htop

/-! ### Part 4: Main peak `[0, pi / (2 d m)]` via dominated convergence -/

private lemma sum_term_sq_identity {d r : ℕ} (hr : r < d) (m : ℕ) :
    6 * ∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2 =
      (d : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) -
      6 * (d : ℝ) * (r : ℝ) * (m : ℝ) * ((m : ℝ) + 1) +
      6 * (r : ℝ) ^ 2 * (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, term_cast hr (by omega)]
    push_cast
    ring

private lemma sum_term_sq_lower {d r : ℕ} (hr : r < d) {m : ℕ} (hm : 3 ≤ m) :
    (d : ℝ) ^ 2 * (m : ℝ) ^ 3 / 12 ≤ ∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2 := by
  have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_of_lt hr)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h2_all : ∀ n : ℕ, 6 * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) - 1) ^ 2 =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      push_cast
      ring
  have h2 := h2_all m
  have h1 : ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [term_cast hr hk1]
    have hnn : 0 ≤ ((k : ℝ) - 1) * (d : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hle : ((k : ℝ) - 1) * (d : ℝ) ≤ (k : ℝ) * (d : ℝ) - (r : ℝ) := by nlinarith
    nlinarith
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h3 : (m : ℝ) ^ 3 / 2 ≤ ((m : ℝ) - 1) * (m : ℝ) * (2 * (m : ℝ) - 1) := by
    have hpoly : ((m : ℝ) - 1) * (m : ℝ) * (2 * (m : ℝ) - 1) - (m : ℝ) ^ 3 / 2 =
        (m : ℝ) * (3 * ((m : ℝ) - 3) * ((m : ℝ) + 1) + 11) / 2 := by ring
    have hpos : 0 ≤ (m : ℝ) * (3 * ((m : ℝ) - 3) * ((m : ℝ) + 1) + 11) / 2 := by
      have h1' : 0 ≤ (m : ℝ) - 3 := by linarith
      have h2' : 0 ≤ (m : ℝ) + 1 := by linarith
      have h3' : 0 ≤ 3 * ((m : ℝ) - 3) * ((m : ℝ) + 1) + 11 := by nlinarith
      nlinarith
    linarith
  have h4 : (m : ℝ) ^ 3 / 12 ≤ ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - 1) ^ 2 := by linarith
  calc
    (d : ℝ) ^ 2 * (m : ℝ) ^ 3 / 12 = (m : ℝ) ^ 3 / 12 * (d : ℝ) ^ 2 := by ring
    _ ≤ (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - 1) ^ 2) * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2 := h1

private lemma tendsto_sum_term_sq_div {d r : ℕ} (hr : r < d) :
    Tendsto (fun m : ℕ =>
        (∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2) / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3))
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv2 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 0) := by
    have := hinv.mul hinv
    simpa [mul_zero, sq] using this
  have hlim : Tendsto (fun m : ℕ =>
      (1 + 1 / (m : ℝ)) * (2 + 1 / (m : ℝ)) / 6 -
      ((r : ℝ) / (d : ℝ)) * (1 / (m : ℝ) + 1 / (m : ℝ) ^ 2) +
      ((r : ℝ) / (d : ℝ)) ^ 2 * (1 / (m : ℝ) ^ 2)) atTop (𝓝 (1 / 3 : ℝ)) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul
        ((tendsto_const_nhds (x := (2 : ℝ))).add hinv)).div_const 6).sub
        ((hinv.add hinv2).const_mul ((r : ℝ) / (d : ℝ))) |>.add
        (hinv2.const_mul (((r : ℝ) / (d : ℝ)) ^ 2))
    convert h using 1
    norm_num
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hid := sum_term_sq_identity hr m
  have hsum : ∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2 =
      ((d : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) -
        6 * (d : ℝ) * (r : ℝ) * (m : ℝ) * ((m : ℝ) + 1) +
        6 * (r : ℝ) ^ 2 * (m : ℝ)) / 6 := by linarith
  rw [hsum]
  field_simp [hd0, hm0]

private lemma gaussian_integral_Ioi :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 6 : ℝ) * u ^ 2) = Real.sqrt (3 * Real.pi / 2) := by
  have hint : Integrable (fun u : ℝ => Real.exp (-(1 / 6 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)
  have hfull : ∫ u : ℝ, Real.exp (-(1 / 6 : ℝ) * u ^ 2) = Real.sqrt (Real.pi / (1 / 6)) :=
    integral_gaussian (1 / 6 : ℝ)
  have hsplit : (∫ u in Set.Iic (0 : ℝ), Real.exp (-(1 / 6 : ℝ) * u ^ 2)) +
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 6 : ℝ) * u ^ 2)) =
      ∫ u : ℝ, Real.exp (-(1 / 6 : ℝ) * u ^ 2) := by
    have := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint
    simpa [Set.compl_Iic] using this
  have hsym : ∫ u in Set.Iic (0 : ℝ), Real.exp (-(1 / 6 : ℝ) * u ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 6 : ℝ) * u ^ 2) := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun u : ℝ => Real.exp (-(1 / 6 : ℝ) * u ^ 2))
    simp only [neg_zero, neg_sq] at hcomp
    exact hcomp.symm
  have hval : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 6 : ℝ) * u ^ 2) =
      Real.sqrt (Real.pi / (1 / 6)) / 2 := by linarith
  rw [hval]
  have hsq : Real.sqrt (Real.pi / (1 / 6)) / 2 = Real.sqrt (3 * Real.pi / 2) := by
    have h1 : Real.pi / (1 / 6 : ℝ) = 4 * (3 * Real.pi / 2) := by ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num]
    ring
  exact hsq

private lemma main_peak_tendsto {d r : ℕ} (hr : r < d) :
    Tendsto (fun m : ℕ => (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / (2 * (d : ℝ) * (m : ℝ))), trigProd d r m θ)
      atTop (𝓝 (Real.sqrt (3 * Real.pi / 2))) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let F : ℕ → ℝ → ℝ := fun m u =>
    if m < 3 then 0 else
      Set.indicator (Set.Ioc 0 (Real.pi / 2 * Real.sqrt (m : ℝ)))
        (fun u => trigProd d r m (u / ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ))))) u
  let F_lim : ℝ → ℝ :=
    Set.indicator (Set.Ioi 0) (fun u => Real.exp (-(1 / 6 : ℝ) * u ^ 2))
  let bound : ℝ → ℝ := fun u => Real.exp (-(1 / (6 * Real.pi ^ 2)) * u ^ 2)
  have hF_eq : ∀ᶠ m : ℕ in atTop,
      (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / (2 * (d : ℝ) * (m : ℝ))), trigProd d r m θ =
      ∫ u : ℝ, F m u := by
    filter_upwards [Filter.eventually_ge_atTop 3] with m hm
    have hnot3 : ¬ m < 3 := by omega
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hsq0 : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
    set c : ℝ := (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ))
    have hc0 : 0 < c := by positivity
    have hcomp := intervalIntegral.integral_comp_div (f := trigProd d r m)
      (a := (0 : ℝ)) (b := Real.pi / 2 * Real.sqrt (m : ℝ)) hc0.ne'
    have hhi : Real.pi / 2 * Real.sqrt (m : ℝ) / c = Real.pi / (2 * (d : ℝ) * (m : ℝ)) := by
      dsimp [c]
      field_simp [hd0.ne', hm0.ne', hsq0.ne']
    rw [zero_div, hhi, smul_eq_mul] at hcomp
    rw [← hcomp]
    have h0le : (0 : ℝ) ≤ Real.pi / 2 * Real.sqrt (m : ℝ) := by positivity
    simp only [F, if_neg hnot3]
    rw [intervalIntegral.integral_of_le h0le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
  have hmeas' : ∀ m : ℕ, AEStronglyMeasurable (F m) volume := fun m => by
    by_cases hm3 : m < 3
    · simp only [F, if_pos hm3]
      exact aestronglyMeasurable_const
    · simp only [F, if_neg hm3]
      exact (Continuous.aestronglyMeasurable (by unfold trigProd; fun_prop)).indicator
        measurableSet_Ioc
  have hbound_int : Integrable bound volume :=
    integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (6 * Real.pi ^ 2))
  have hdom : ∀ m : ℕ, ∀ᵐ u ∂volume, ‖F m u‖ ≤ bound u := by
    intro m
    by_cases hm3 : m < 3
    · refine Eventually.of_forall fun u => ?_
      simp only [F, if_pos hm3, norm_zero, bound]
      exact (Real.exp_pos _).le
    · have hm : 3 ≤ m := by omega
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs]
      simp only [F, if_neg hm3, bound]
      by_cases hu : u ∈ Set.Ioc 0 (Real.pi / 2 * Real.sqrt (m : ℝ))
      · rw [Set.indicator_of_mem hu]
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hsq0 : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
        set θ : ℝ := u / ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)))
        have hθ0 : 0 ≤ θ := by
          dsimp [θ]; exact div_nonneg (le_of_lt hu.1) (by positivity)
        have h1 := abs_trigProd_le_exp_neg_sum_sin_sq d r m θ
        refine le_trans h1 (Real.exp_le_exp.mpr ?_)
        have hsum_sin : (2 / Real.pi) ^ 2 * θ ^ 2 *
            ∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2 ≤
            ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
          have harg0 : 0 ≤ (term d r k : ℝ) * θ := mul_nonneg (Nat.cast_nonneg _) hθ0
          have harg_le : (term d r k : ℝ) * θ ≤ Real.pi / 2 := by
            have hterm_le : (term d r k : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
              rw [term_cast hr hk1]
              have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
              have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
              nlinarith
            have hu_le : u ≤ Real.pi / 2 * Real.sqrt (m : ℝ) := hu.2
            calc
              (term d r k : ℝ) * θ ≤ ((m : ℝ) * (d : ℝ)) * θ :=
                mul_le_mul_of_nonneg_right hterm_le hθ0
              _ = u / Real.sqrt (m : ℝ) := by
                dsimp [θ]; field_simp [hd0.ne', hm0.ne', hsq0.ne']
              _ ≤ (Real.pi / 2 * Real.sqrt (m : ℝ)) / Real.sqrt (m : ℝ) :=
                div_le_div_of_nonneg_right hu_le hsq0.le
              _ = Real.pi / 2 := by field_simp [hsq0.ne']
          have hjor := Real.mul_le_sin harg0 harg_le
          have hsq := mul_self_le_mul_self (by positivity) hjor
          calc
            (2 / Real.pi) ^ 2 * θ ^ 2 * (term d r k : ℝ) ^ 2
              = (2 / Real.pi * ((term d r k : ℝ) * θ)) * (2 / Real.pi * ((term d r k : ℝ) * θ)) := by
                ring
            _ ≤ Real.sin ((term d r k : ℝ) * θ) * Real.sin ((term d r k : ℝ) * θ) := hsq
            _ = Real.sin ((term d r k : ℝ) * θ) ^ 2 := by ring
        have hsq_lo := sum_term_sq_lower hr hm
        have hθ_sq : θ ^ 2 * ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) = u ^ 2 := by
          dsimp [θ]
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm0.le]
          field_simp [hd0.ne', hm0.ne']
        have hcomb : 1 / (3 * Real.pi ^ 2) * u ^ 2 ≤
            ∑ k ∈ Finset.Icc 1 m, Real.sin ((term d r k : ℝ) * θ) ^ 2 := by
          have hstep : (2 / Real.pi) ^ 2 * θ ^ 2 * ((d : ℝ) ^ 2 * (m : ℝ) ^ 3 / 12) ≤
              (2 / Real.pi) ^ 2 * θ ^ 2 * ∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_lo (by positivity)
          have hsimp : (2 / Real.pi) ^ 2 * θ ^ 2 * ((d : ℝ) ^ 2 * (m : ℝ) ^ 3 / 12) =
              1 / (3 * Real.pi ^ 2) * u ^ 2 := by
            calc
              (2 / Real.pi) ^ 2 * θ ^ 2 * ((d : ℝ) ^ 2 * (m : ℝ) ^ 3 / 12)
                = (2 / Real.pi) ^ 2 / 12 * (θ ^ 2 * ((d : ℝ) ^ 2 * (m : ℝ) ^ 3)) := by ring
              _ = (2 / Real.pi) ^ 2 / 12 * u ^ 2 := by rw [hθ_sq]
              _ = 1 / (3 * Real.pi ^ 2) * u ^ 2 := by
                field_simp [Real.pi_pos.ne']; ring
          linarith
        have hhalf : -(1 / 2 : ℝ) * (1 / (3 * Real.pi ^ 2) * u ^ 2) =
            -(1 / (6 * Real.pi ^ 2)) * u ^ 2 := by ring
        linarith
      · rw [Set.indicator_of_notMem hu, abs_zero]
        exact (Real.exp_pos _).le
  have hpt : ∀ᵐ u ∂volume, Tendsto (fun m => F m u) atTop (𝓝 (F_lim u)) := by
    refine Eventually.of_forall fun u => ?_
    by_cases hu : 0 < u
    · have hlim_u : F_lim u = Real.exp (-(1 / 6 : ℝ) * u ^ 2) := by
        dsimp [F_lim]; rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
      rw [hlim_u]
      have hsum_lim := tendsto_sum_term_sq_div hr
      have hlo_lim : Tendsto (fun m : ℕ =>
          Real.exp (-(1 / 2 : ℝ) * u ^ 2 *
            ((∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2) / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3)) -
            u ^ 4 / (m : ℝ))) atTop (𝓝 (Real.exp (-(1 / 6 : ℝ) * u ^ 2))) := by
        have h0 : Tendsto (fun m : ℕ => u ^ 4 / (m : ℝ)) atTop (𝓝 0) := by
          have := tendsto_one_div_atTop_nhds_zero_nat.const_mul (u ^ 4)
          rw [mul_zero] at this
          exact this.congr' (Eventually.of_forall fun m => by ring)
        have harg : Tendsto (fun m : ℕ =>
            -(1 / 2 : ℝ) * u ^ 2 *
              ((∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2) / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3)) -
              u ^ 4 / (m : ℝ)) atTop (𝓝 (-(1 / 6 : ℝ) * u ^ 2)) := by
          have h := (hsum_lim.const_mul (-(1 / 2 : ℝ) * u ^ 2)).sub h0
          convert h using 1
          ring
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
      have hhi_lim : Tendsto (fun m : ℕ =>
          Real.exp (-(1 / 2 : ℝ) * u ^ 2 *
            ((∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2) / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3)) +
            u ^ 4 / (24 * (m : ℝ)))) atTop (𝓝 (Real.exp (-(1 / 6 : ℝ) * u ^ 2))) := by
        have h0 : Tendsto (fun m : ℕ => u ^ 4 / (24 * (m : ℝ))) atTop (𝓝 0) := by
          have := tendsto_one_div_atTop_nhds_zero_nat.const_mul (u ^ 4 / 24)
          rw [mul_zero] at this
          exact this.congr' (Eventually.of_forall fun m => by ring)
        have harg : Tendsto (fun m : ℕ =>
            -(1 / 2 : ℝ) * u ^ 2 *
              ((∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2) / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3)) +
              u ^ 4 / (24 * (m : ℝ))) atTop (𝓝 (-(1 / 6 : ℝ) * u ^ 2)) := by
          have h := (hsum_lim.const_mul (-(1 / 2 : ℝ) * u ^ 2)).add h0
          convert h using 1
          ring
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
      have hM : ∃ M : ℕ, 3 ≤ M ∧ u ≤ Real.sqrt (M : ℝ) := by
        obtain ⟨M, hM⟩ := exists_nat_gt (max 3 (u ^ 2))
        refine ⟨M, ?_, ?_⟩
        · have : (3 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
          exact_mod_cast this.le
        · have : u ^ 2 < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
          calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu.le).symm
            _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt this.le
      obtain ⟨M, hM3, hMu⟩ := hM
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop M] with m hm
        have hnot3 : ¬ m < 3 := by omega
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hsq0 : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
        have hu_sq : u ≤ Real.sqrt (m : ℝ) :=
          le_trans hMu (Real.sqrt_le_sqrt (by exact_mod_cast hm))
        have hu_mem : u ∈ Set.Ioc 0 (Real.pi / 2 * Real.sqrt (m : ℝ)) :=
          ⟨hu, by nlinarith [Real.pi_gt_three]⟩
        simp only [F, if_neg hnot3]
        rw [Set.indicator_of_mem hu_mem]
        unfold trigProd
        set θ : ℝ := u / ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)))
        have hθ0 : 0 ≤ θ := div_nonneg hu.le (by positivity)
        have hterm_le1 : ∀ k ∈ Finset.Icc 1 m, (term d r k : ℝ) * θ ≤ 1 := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hterm_le : (term d r k : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
            rw [term_cast hr hk1]
            have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
            linarith [Nat.cast_nonneg (α := ℝ) r, mul_le_mul_of_nonneg_right hkmR hd0.le]
          calc
            (term d r k : ℝ) * θ ≤ ((m : ℝ) * (d : ℝ)) * θ :=
              mul_le_mul_of_nonneg_right hterm_le hθ0
            _ = u / Real.sqrt (m : ℝ) := by
              dsimp [θ]; field_simp [hd0.ne', hm0.ne', hsq0.ne']
            _ ≤ 1 := (div_le_one hsq0).mpr hu_sq
        have hprod_lo :
            ∏ k ∈ Finset.Icc 1 m, Real.exp (-(((term d r k : ℝ) * θ) ^ 2 / 2) -
              ((term d r k : ℝ) * θ) ^ 4) ≤
            ∏ k ∈ Finset.Icc 1 m, Real.cos ((term d r k : ℝ) * θ) :=
          Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun k hk =>
            exp_lower_le_cos (mul_nonneg (Nat.cast_nonneg _) hθ0) (hterm_le1 k hk)
        rw [← Real.exp_sum] at hprod_lo
        refine le_trans (Real.exp_le_exp.mpr ?_) hprod_lo
        rw [Finset.sum_sub_distrib]
        have hsq_sum : ∑ k ∈ Finset.Icc 1 m, -(((term d r k : ℝ) * θ) ^ 2 / 2) =
            -(1 / 2 : ℝ) * u ^ 2 *
              ((∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2) / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3)) := by
          have hθ2 : θ ^ 2 = u ^ 2 / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) := by
            dsimp [θ]
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm0.le]
            ring
          have hrew : ∀ k ∈ Finset.Icc 1 m,
              -(((term d r k : ℝ) * θ) ^ 2 / 2) =
                (-(1 / 2 : ℝ) * θ ^ 2) * (term d r k : ℝ) ^ 2 := fun k _ => by ring
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hθ2]
          ring
        have h4_sum : ∑ k ∈ Finset.Icc 1 m, ((term d r k : ℝ) * θ) ^ 4 ≤ u ^ 4 / (m : ℝ) := by
          calc
            ∑ k ∈ Finset.Icc 1 m, ((term d r k : ℝ) * θ) ^ 4
              ≤ ∑ _k ∈ Finset.Icc 1 m, (u / Real.sqrt (m : ℝ)) ^ 4 := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
                have hterm_le : (term d r k : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
                  rw [term_cast hr hk1]
                  have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
                  linarith [Nat.cast_nonneg (α := ℝ) r, mul_le_mul_of_nonneg_right hkmR hd0.le]
                have hle : (term d r k : ℝ) * θ ≤ u / Real.sqrt (m : ℝ) := by
                  calc
                    (term d r k : ℝ) * θ ≤ ((m : ℝ) * (d : ℝ)) * θ :=
                      mul_le_mul_of_nonneg_right hterm_le hθ0
                    _ = u / Real.sqrt (m : ℝ) := by
                      dsimp [θ]; field_simp [hd0.ne', hm0.ne', hsq0.ne']
                exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hθ0) hle 4
            _ = (m : ℝ) * (u / Real.sqrt (m : ℝ)) ^ 4 := by
                rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
            _ = u ^ 4 / (m : ℝ) := by
                rw [div_pow, show Real.sqrt (m : ℝ) ^ 4 = (Real.sqrt (m : ℝ) ^ 2) ^ 2 by ring,
                  Real.sq_sqrt hm0.le]
                field_simp [hm0.ne']
        linarith
      · filter_upwards [Filter.eventually_ge_atTop M] with m hm
        have hnot3 : ¬ m < 3 := by omega
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hsq0 : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
        have hu_sq : u ≤ Real.sqrt (m : ℝ) :=
          le_trans hMu (Real.sqrt_le_sqrt (by exact_mod_cast hm))
        have hu_mem : u ∈ Set.Ioc 0 (Real.pi / 2 * Real.sqrt (m : ℝ)) :=
          ⟨hu, by nlinarith [Real.pi_gt_three]⟩
        simp only [F, if_neg hnot3]
        rw [Set.indicator_of_mem hu_mem]
        unfold trigProd
        set θ : ℝ := u / ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)))
        have hθ0 : 0 ≤ θ := div_nonneg hu.le (by positivity)
        have hcos_nn : ∀ k ∈ Finset.Icc 1 m, 0 ≤ Real.cos ((term d r k : ℝ) * θ) := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hterm_le : (term d r k : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
            rw [term_cast hr hk1]
            have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
            linarith [Nat.cast_nonneg (α := ℝ) r, mul_le_mul_of_nonneg_right hkmR hd0.le]
          have hle1 : (term d r k : ℝ) * θ ≤ 1 := by
            calc
              (term d r k : ℝ) * θ ≤ ((m : ℝ) * (d : ℝ)) * θ :=
                mul_le_mul_of_nonneg_right hterm_le hθ0
              _ = u / Real.sqrt (m : ℝ) := by
                dsimp [θ]; field_simp [hd0.ne', hm0.ne', hsq0.ne']
              _ ≤ 1 := (div_le_one hsq0).mpr hu_sq
          have h1 := one_sub_sq_div_two_le_cos
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) (term d r k)) hθ0)
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (term d r k)) hθ0]
        have hprod_hi :
            ∏ k ∈ Finset.Icc 1 m, Real.cos ((term d r k : ℝ) * θ) ≤
            ∏ k ∈ Finset.Icc 1 m, Real.exp (-(((term d r k : ℝ) * θ) ^ 2 / 2) +
              ((term d r k : ℝ) * θ) ^ 4 / 24) :=
          Finset.prod_le_prod hcos_nn fun k _ =>
            cos_le_exp_upper (mul_nonneg (Nat.cast_nonneg _) hθ0)
        rw [← Real.exp_sum] at hprod_hi
        refine le_trans hprod_hi (Real.exp_le_exp.mpr ?_)
        rw [Finset.sum_add_distrib]
        have hsq_sum : ∑ k ∈ Finset.Icc 1 m, -(((term d r k : ℝ) * θ) ^ 2 / 2) =
            -(1 / 2 : ℝ) * u ^ 2 *
              ((∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2) / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3)) := by
          have hθ2 : θ ^ 2 = u ^ 2 / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) := by
            dsimp [θ]
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm0.le]
            ring
          have hrew : ∀ k ∈ Finset.Icc 1 m,
              -(((term d r k : ℝ) * θ) ^ 2 / 2) =
                (-(1 / 2 : ℝ) * θ ^ 2) * (term d r k : ℝ) ^ 2 := fun k _ => by ring
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hθ2]
          ring
        have h4_sum : ∑ k ∈ Finset.Icc 1 m, ((term d r k : ℝ) * θ) ^ 4 / 24 ≤
            u ^ 4 / (24 * (m : ℝ)) := by
          calc
            ∑ k ∈ Finset.Icc 1 m, ((term d r k : ℝ) * θ) ^ 4 / 24
              ≤ ∑ _k ∈ Finset.Icc 1 m, (u / Real.sqrt (m : ℝ)) ^ 4 / 24 := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
                have hterm_le : (term d r k : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
                  rw [term_cast hr hk1]
                  have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
                  linarith [Nat.cast_nonneg (α := ℝ) r, mul_le_mul_of_nonneg_right hkmR hd0.le]
                have hle : (term d r k : ℝ) * θ ≤ u / Real.sqrt (m : ℝ) := by
                  calc
                    (term d r k : ℝ) * θ ≤ ((m : ℝ) * (d : ℝ)) * θ :=
                      mul_le_mul_of_nonneg_right hterm_le hθ0
                    _ = u / Real.sqrt (m : ℝ) := by
                      dsimp [θ]; field_simp [hd0.ne', hm0.ne', hsq0.ne']
                exact div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hθ0) hle 4) (by norm_num)
            _ = (m : ℝ) * ((u / Real.sqrt (m : ℝ)) ^ 4 / 24) := by
                rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
            _ = u ^ 4 / (24 * (m : ℝ)) := by
                rw [div_pow, show Real.sqrt (m : ℝ) ^ 4 = (Real.sqrt (m : ℝ) ^ 2) ^ 2 by ring,
                  Real.sq_sqrt hm0.le]
                field_simp [hm0.ne']
        linarith
    · have h0 : ∀ m : ℕ, F m u = 0 := fun m => by
        by_cases hm3 : m < 3
        · simp only [F, if_pos hm3]
        · simp only [F, if_neg hm3]
          exact Set.indicator_of_notMem (fun h => hu h.1) _
      have hlim0 : F_lim u = 0 := by
        dsimp [F_lim]
        exact Set.indicator_of_notMem hu _
      simp [h0, hlim0]
  have hdct : Tendsto (fun m : ℕ => ∫ u : ℝ, F m u) atTop (𝓝 (∫ u : ℝ, F_lim u)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence bound hmeas' hbound_int hdom hpt
  have hlim_val : ∫ u : ℝ, F_lim u = Real.sqrt (3 * Real.pi / 2) := by
    dsimp [F_lim]
    rw [MeasureTheory.integral_indicator measurableSet_Ioi]
    exact gaussian_integral_Ioi
  rw [hlim_val] at hdct
  exact hdct.congr' (hF_eq.mono fun _ h => h.symm)

/-! ### Part 5: Final assembly -/

private lemma full_integral_tendsto {d r : ℕ} (hr : r < d) (hcop : Nat.Coprime d r) :
    Tendsto (fun m : ℕ => (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), trigProd d r m θ)
      atTop (𝓝 (Real.sqrt (3 * Real.pi / 2))) := by
  have hsum := (main_peak_tendsto hr).add (tail_integral_tendsto_zero hr hcop)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m _
  have hint : ∀ a b : ℝ, IntervalIntegrable (trigProd d r m) volume a b := fun a b =>
    Continuous.intervalIntegrable (by unfold trigProd; fun_prop) a b
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]

theorem main_proof : type_of% @OMA.S_mo_282451.main := by
  intro d r hr hcop
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlim : Tendsto (fun m : ℕ =>
      (2 / Real.pi) / Real.sqrt (6 / Real.pi) *
        ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), trigProd d r m θ))
      atTop (𝓝 1) := by
    have h1 := (full_integral_tendsto hr hcop).const_mul ((2 / Real.pi) / Real.sqrt (6 / Real.pi))
    have hconst : (2 / Real.pi) / Real.sqrt (6 / Real.pi) * Real.sqrt (3 * Real.pi / 2) = 1 := by
      have hsq1 : Real.sqrt (3 * Real.pi / 2) / Real.sqrt (6 / Real.pi) = Real.pi / 2 := by
        rw [← Real.sqrt_div (by positivity)]
        have hdiv : (3 * Real.pi / 2) / (6 / Real.pi) = (Real.pi / 2) ^ 2 := by
          field_simp [hpi0.ne']
          ring
        rw [hdiv, Real.sqrt_sq (by positivity)]
      calc
        (2 / Real.pi) / Real.sqrt (6 / Real.pi) * Real.sqrt (3 * Real.pi / 2)
          = (2 / Real.pi) * (Real.sqrt (3 * Real.pi / 2) / Real.sqrt (6 / Real.pi)) := by ring
        _ = (2 / Real.pi) * (Real.pi / 2) := by rw [hsq1]
        _ = 1 := by field_simp [hpi0.ne']
    rwa [hconst] at h1
  have hlim_inf : Tendsto (fun m : ℕ =>
      (2 / Real.pi) / Real.sqrt (6 / Real.pi) *
        ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), trigProd d r m θ))
      (atTop ⊓ 𝓟 {m | Even (total d r m)}) (𝓝 1) :=
    hlim.mono_left inf_le_left
  refine hlim_inf.congr' ?_
  have hev1 : ∀ᶠ m : ℕ in atTop ⊓ 𝓟 {m | Even (total d r m)}, 1 ≤ m :=
    Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)
  have hev2 : ∀ᶠ m : ℕ in atTop ⊓ 𝓟 {m | Even (total d r m)}, Even (total d r m) :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h => h)
  filter_upwards [hev1, hev2] with m hm heven
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hrpow : (m : ℝ) ^ ((3 : ℝ) / 2) = (m : ℝ) * Real.sqrt (m : ℝ) := by
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add hm0,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsq6 : Real.sqrt (6 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmsq : (m : ℝ) * Real.sqrt (m : ℝ) ≠ 0 := mul_ne_zero hm0.ne' (Real.sqrt_pos.mpr hm0).ne'
  change _ = (f d r m : ℝ) /
      (Real.sqrt (6 / Real.pi) * (1 / (d : ℝ)) * (2 : ℝ) ^ m / (m : ℝ) ^ ((3 : ℝ) / 2))
  rw [fourier_half_pi d r m heven, hrpow]
  field_simp [hd0.ne', hpi0.ne', h2m, hsq6, hmsq]

end OMA.Proof_mo_282451

theorem OMA.solution : type_of% @OMA.S_mo_282451.main :=
  OMA.Proof_mo_282451.main_proof
