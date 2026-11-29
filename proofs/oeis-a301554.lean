import OMAStatements.S_oeis_a301554

/-!
# Proof of oeis-a301554

We prove that the logarithmic asymptotic of `a n`, the coefficient of `x^n` in
`Prod_{k >= 1} ((1 + x^k) / (1 - x^k))^d(k)`, satisfies
`Real.log (a n : ℝ) ~ Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)` as `n -> infinity`.

The proof is purely real and elementary:
1. We establish explicit bounds on the divisor-weighted Lambert sums
   `L(s) = sum_{m >= 1} d(m) exp(-s m)` and
   `L1(s) = sum_{m >= 1} m d(m) exp(-s m)` for all `s > 0`.
2. Expanding `log ((1 + u) / (1 - u)) = sum_{j >= 0} 2 u^(2j+1) / (2j+1)` and
   `u / (1 + u) + u / (1 - u) = sum_{j >= 0} 2 u^(2j+1)` and using
   `sum_{j >= 0} 2 / (2j+1)^2 = pi^2 / 4`, we obtain the `t -> 0+` asymptotics of
   `F(t) = sum_{m >= 1} d(m) log ((1 + exp(-t m)) / (1 - exp(-t m)))` and
   `G(t) = sum_{m >= 1} m d(m) (exp(-t m) / (1 + exp(-t m)) + exp(-t m) / (1 - exp(-t m)))`.
3. Evaluating the truncated coefficient lists at `x = exp(-t_n)` with
   `t_n = pi * sqrt (log n / (8 * n))` gives the Rankin upper bound.
4. Bridging `prodT n` to `PowerSeries ℕ` and combining a binomial mode bound for `(1 + x^k)^d(k)`
   with a negative-binomial mode bound for `(1 - x^k)^(-d(k))` (absorbing the remainder into
   the `k = 1` factor) gives a single-term lower bound matching the upper bound.
-/

namespace OMA.S_oeis_a301554.Proof

open Filter Topology BigOperators

/-- Number of divisors of a natural number. -/
def d (m : ℕ) : ℕ := m.divisors.card

/-! ### Section 1: Elementary real analysis and series lemmas -/

lemma harmonic_lower (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have h2 : (0 : ℝ) < (N + 2 : ℕ) := by positivity
    have hlog : Real.log (((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤
        1 / ((N + 1 : ℕ) : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
      have hsub : ((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = 1 / ((N + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    rw [Real.log_div h2.ne' h1.ne'] at hlog
    linarith

lemma harmonic_upper (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (N : ℕ) := by positivity
    have h2 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have hlog : 1 / ((N + 1 : ℕ) : ℝ) ≤
        Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      have hsub : (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = -(1 / ((N + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [Real.log_div h1.ne' h2.ne'] at h
      rw [Real.log_div h2.ne' h1.ne']
      linarith
    rw [Real.log_div h2.ne' h1.ne'] at hlog
    linarith

lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + 2 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith

lemma log_one_add_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 + y) ≤ 2 * Real.sqrt y := by
  have h1y : 0 < 1 + y := by linarith
  have hsq : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt h1y.le
  have hlog : Real.log (1 + y) = 2 * Real.log (Real.sqrt (1 + y)) := by
    rw [← hsq, Real.log_pow]
    norm_num
  have hle1 : Real.log (Real.sqrt (1 + y)) ≤ Real.sqrt (1 + y) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h1y)
  have hle2 : Real.sqrt (1 + y) ≤ 1 + Real.sqrt y := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 + Real.sqrt y by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.sq_sqrt hy, Real.sqrt_nonneg y]
  linarith

lemma sum_inv_sqrt_le (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hs1 : 0 < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hM1
    have hs0 : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
    have hsle : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hdiff : (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt (M : ℝ)) *
        (Real.sqrt ((M + 1 : ℕ) : ℝ) + Real.sqrt (M : ℝ)) = 1 := by
      have hsq1 : Real.sqrt ((M + 1 : ℕ) : ℝ) ^ 2 = ((M + 1 : ℕ) : ℝ) := Real.sq_sqrt hM1.le
      have hsq0 : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
      have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; rfl
      nlinarith
    have hstep : 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt (M : ℝ)) := by
      rw [div_le_iff₀ hs1]
      have hsum : Real.sqrt ((M + 1 : ℕ) : ℝ) + Real.sqrt (M : ℝ) ≤
          2 * Real.sqrt ((M + 1 : ℕ) : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum
        (sub_nonneg.mpr hsle)
      linarith
    linarith

lemma summable_odd_inv_sq :
    Summable (fun j : ℕ => (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
  have hz : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have hodd : Summable (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) :=
    hz.comp_injective (fun a b h => by omega)
  simpa [div_eq_mul_inv, mul_comm] using hodd.mul_left 2

lemma tsum_odd_inv_sq :
    (∑' j : ℕ, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 4 := by
  have hz : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have heven : Summable (fun j : ℕ => (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2) :=
    hz.comp_injective (fun a b h => by omega)
  have hodd : Summable (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) :=
    hz.comp_injective (fun a b h => by omega)
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) heven hodd
  have heven_val : (∑' j : ℕ, (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2) = (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) := by
    have hcongr : (∑' j : ℕ, (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2) =
        ∑' j : ℕ, (1 / 4 : ℝ) * ((1 : ℝ) / (j : ℝ) ^ 2) := by
      apply tsum_congr
      intro j
      push_cast
      ring
    rw [hcongr, tsum_mul_left, hasSum_zeta_two.tsum_eq]
  have hodd_val : (∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 8 := by
    rw [hasSum_zeta_two.tsum_eq, heven_val] at hsplit
    linarith
  have hmul : (∑' j : ℕ, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) =
      2 * ∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    ring
  rw [hmul, hodd_val]
  ring

lemma deriv_log_ratio_aux (K : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt
      (fun u => Real.log ((1 + u) / (1 - u)) -
        ∑ j ∈ Finset.range K, 2 * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
      (2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := by linarith
  have h1sq : 0 < 1 - x ^ 2 := by nlinarith
  have hlog : HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - x ^ 2)) x := by
    have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + x)) x := by
      simpa [one_div] using ((hasDerivAt_id x).const_add (1 : ℝ)).log h1p.ne'
    have h2 : HasDerivAt (fun u => Real.log (1 - u)) (-(1 / (1 - x))) x := by
      have hm : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
        simpa [Pi.sub_def] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      refine (hm.log h1m.ne').congr_deriv ?_
      ring
    have hsub : HasDerivAt (fun u => Real.log (1 + u) - Real.log (1 - u))
        (1 / (1 + x) - -(1 / (1 - x))) x := h1.sub h2
    have heq : (fun u => Real.log ((1 + u) / (1 - u))) =ᶠ[nhds x]
        (fun u => Real.log (1 + u) - Real.log (1 - u)) := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds (by linarith) hx1
      filter_upwards [hmem] with u hu
      exact Real.log_div (by linarith [hu.1]) (by linarith [hu.2])
    refine (hsub.congr_of_eventuallyEq heq).congr_deriv ?_
    field_simp [h1p.ne', h1m.ne', h1sq.ne']
    ring
  have hsum : HasDerivAt
      (fun u => ∑ j ∈ Finset.range K, 2 * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
      (∑ j ∈ Finset.range K, 2 * (x ^ 2) ^ j) x := by
    have hterm : ∀ j ∈ Finset.range K,
        HasDerivAt (fun u => 2 * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
          (2 * (x ^ 2) ^ j) x := by
      intro j _
      have hp : HasDerivAt (fun u : ℝ => u ^ (2 * j + 1))
          (((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j)) x := by
        simpa using hasDerivAt_pow (2 * j + 1) x
      have hm := (hp.const_mul (2 : ℝ)).div_const ((2 * j + 1 : ℕ) : ℝ)
      have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      refine hm.congr_deriv ?_
      rw [pow_mul]
      field_simp [hne]
    simpa using HasDerivAt.fun_sum hterm
  refine (hlog.sub hsum).congr_deriv ?_
  have hgeom : (∑ j ∈ Finset.range K, 2 * (x ^ 2) ^ j) * (1 - x ^ 2) = 2 * (1 - (x ^ 2) ^ K) := by
    rw [← Finset.mul_sum, mul_assoc]
    have h := geom_sum_mul (x ^ 2) K
    linarith
  rw [eq_div_iff h1sq.ne', sub_mul, div_mul_cancel₀ _ h1sq.ne', hgeom, pow_mul]
  ring

lemma hasSum_log_ratio {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun j : ℕ => 2 * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
      (Real.log ((1 + u) / (1 - u))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  have hbounds : ∀ K : ℕ,
      0 ≤ Real.log ((1 + u) / (1 - u)) -
          ∑ j ∈ Finset.range K, 2 * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) ∧
      Real.log ((1 + u) / (1 - u)) -
          ∑ j ∈ Finset.range K, 2 * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) ≤
        (2 / (1 - u ^ 2)) * u ^ (2 * K + 1) := by
    intro K
    let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) -
      ∑ j ∈ Finset.range K, 2 * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)
    have hf0 : f 0 = 0 := by simp [f]
    have hmono : MonotoneOn f (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · intro x hx
        exact (deriv_log_ratio_aux K x hx.1 (lt_of_le_of_lt hx.2 hu1)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (deriv_log_ratio_aux K x hx.1.le (lt_trans hx.2 hu1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(deriv_log_ratio_aux K x hx.1.le (lt_trans hx.2 hu1)).deriv]
        have hx0 : 0 < x := hx.1
        have h1sq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        exact div_nonneg (by positivity) h1sq.le
    have hlo : 0 ≤ f u := by
      have := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
      rwa [hf0] at this
    let g : ℝ → ℝ := fun x => (2 / (1 - u ^ 2)) * x ^ (2 * K + 1) - f x
    have hg0 : g 0 = 0 := by simp [g, hf0]
    have hgmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · intro x hx
        have h1 : ContinuousAt (fun t : ℝ => (2 / (1 - u ^ 2)) * t ^ (2 * K + 1)) x :=
          (continuous_pow (2 * K + 1)).continuousAt.const_mul _
        have h2 := (deriv_log_ratio_aux K x hx.1 (lt_of_le_of_lt hx.2 hu1)).continuousAt
        exact (h1.sub h2).continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have h1 : DifferentiableAt ℝ (fun t : ℝ => (2 / (1 - u ^ 2)) * t ^ (2 * K + 1)) x :=
          (hasDerivAt_pow (2 * K + 1) x).const_mul _ |>.differentiableAt
        have h2 := (deriv_log_ratio_aux K x hx.1.le (lt_trans hx.2 hu1)).differentiableAt
        exact (h1.sub h2).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := hx.1
        have h1 : HasDerivAt (fun t : ℝ => (2 / (1 - u ^ 2)) * t ^ (2 * K + 1))
            ((2 / (1 - u ^ 2)) * (((2 * K + 1 : ℕ) : ℝ) * x ^ (2 * K))) x :=
          (hasDerivAt_pow (2 * K + 1) x).const_mul _
        have h2 := deriv_log_ratio_aux K x hx.1.le (lt_trans hx.2 hu1)
        have hsub : HasDerivAt g
            ((2 / (1 - u ^ 2)) * (((2 * K + 1 : ℕ) : ℝ) * x ^ (2 * K)) -
              2 * x ^ (2 * K) / (1 - x ^ 2)) x := h1.sub h2
        rw [hsub.deriv]
        have h1u : 0 < 1 - u ^ 2 := by nlinarith
        have h1x : 1 - u ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hdiv : 2 * x ^ (2 * K) / (1 - x ^ 2) ≤ 2 * x ^ (2 * K) / (1 - u ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) h1u h1x
        have h2k : (1 : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * K)
        have hmul : 2 * x ^ (2 * K) / (1 - u ^ 2) ≤
            (2 / (1 - u ^ 2)) * (((2 * K + 1 : ℕ) : ℝ) * x ^ (2 * K)) := by
          have : 2 * x ^ (2 * K) / (1 - u ^ 2) = (2 / (1 - u ^ 2)) * (1 * x ^ (2 * K)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2k (by positivity)) (by positivity)
        linarith
    have hhi : f u ≤ (2 / (1 - u ^ 2)) * u ^ (2 * K + 1) := by
      have := hgmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
      simp only [g, hg0] at this
      linarith
    exact ⟨hlo, hhi⟩
  have hrem : Tendsto (fun K : ℕ => (2 / (1 - u ^ 2)) * u ^ (2 * K + 1)) atTop (nhds 0) := by
    have hpow : Tendsto (fun K : ℕ => u ^ (2 * K + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1).comp
        (Filter.tendsto_atTop_mono (fun K => Nat.le_add_right _ 1)
          (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2)))
    simpa using hpow.const_mul (2 / (1 - u ^ 2))
  have hlo : Tendsto (fun K : ℕ => Real.log ((1 + u) / (1 - u)) -
      (2 / (1 - u ^ 2)) * u ^ (2 * K + 1)) atTop (nhds (Real.log ((1 + u) / (1 - u)))) := by
    simpa using (tendsto_const_nhds (x := Real.log ((1 + u) / (1 - u)))).sub hrem
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
  · intro K
    linarith [(hbounds K).2]
  · intro K
    linarith [(hbounds K).1]

lemma hasSum_two_div_one_sub_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun j : ℕ => 2 * u ^ (2 * j + 1)) (u / (1 + u) + u / (1 - u)) := by
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hgeom := hasSum_geometric_of_lt_one (sq_nonneg u) hu2
  have hmul := hgeom.mul_left (2 * u)
  have hval : 2 * u * (1 - u ^ 2)⁻¹ = u / (1 + u) + u / (1 - u) := by
    have h1p : 1 + u ≠ 0 := by linarith
    have h1m : 1 - u ≠ 0 := by linarith
    have h1sq : 1 - u ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p, h1m, h1sq]
    ring
  rw [hval] at hmul
  refine hmul.congr_fun fun j => ?_
  rw [pow_succ, pow_mul]
  ring

/-! ### Section 2: Divisor-weighted Lambert sums `L` and `L1` -/

/-- Divisor-weighted Lambert sum `sum_{m >= 1} d(m) exp(-s m)`. -/
noncomputable def L (s : ℝ) : ℝ :=
  ∑' m : ℕ, (d (m + 1) : ℝ) * Real.exp (-s * (m + 1 : ℝ))

/-- Weighted sum `sum_{m >= 1} m d(m) exp(-s m)`. -/
noncomputable def L1 (s : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * Real.exp (-s * (m + 1 : ℝ))

lemma summable_prod_exp {s : ℝ} (hs : 0 < s) :
    Summable (fun p : ℕ × ℕ => Real.exp (-s * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ))) := by
  have hr : ‖Real.exp (-s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun a : ℕ => (Real.exp (-s)) ^ a) :=
    summable_geometric_of_norm_lt_one hr
  have hprod : Summable (fun p : ℕ × ℕ => (Real.exp (-s)) ^ p.1 * (Real.exp (-s)) ^ p.2) :=
    hgeom.mul_of_nonneg hgeom (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) hprod
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hle : (p.1 : ℝ) + (p.2 : ℝ) ≤ (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) := by
    push_cast
    nlinarith
  nlinarith

lemma summable_prod_mul_exp {s : ℝ} (hs : 0 < s) :
    Summable (fun p : ℕ × ℕ =>
      (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * Real.exp (-s * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ))) := by
  have hr : ‖Real.exp (-s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : Summable (fun a : ℕ => ((a + 1 : ℕ) : ℝ) * (Real.exp (-s)) ^ a) := by
    have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
    have hgeom := summable_geometric_of_norm_lt_one hr
    have hadd := h0.add hgeom
    refine hadd.congr fun a => ?_
    push_cast
    ring
  have hprod : Summable (fun p : ℕ × ℕ =>
      (((p.1 + 1 : ℕ) : ℝ) * (Real.exp (-s)) ^ p.1) *
      (((p.2 + 1 : ℕ) : ℝ) * (Real.exp (-s)) ^ p.2)) :=
    h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) hprod
  have hmul : (((p.1 + 1 : ℕ) : ℝ) * (Real.exp (-s)) ^ p.1) *
      (((p.2 + 1 : ℕ) : ℝ) * (Real.exp (-s)) ^ p.2) =
      (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * Real.exp (-s * ((p.1 : ℝ) + (p.2 : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    push_cast
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 1
    ring
  rw [hmul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hle : (p.1 : ℝ) + (p.2 : ℝ) ≤ (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) := by
    push_cast
    nlinarith
  nlinarith

def divisorSigmaEquiv : ((m : ℕ) × { a : ℕ // a ∈ (m + 1).divisors }) ≃ (ℕ × ℕ) where
  toFun q := (q.2.1 - 1, (q.1 + 1) / q.2.1 - 1)
  invFun p :=
    ⟨(p.1 + 1) * (p.2 + 1) - 1,
      ⟨p.1 + 1, Nat.mem_divisors.mpr ⟨⟨p.2 + 1, by
        have hpos : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega⟩, Nat.succ_ne_zero _⟩⟩⟩
  left_inv q := by
    rcases q with ⟨m, ⟨a, ha⟩⟩
    rw [Nat.mem_divisors] at ha
    rcases ha.1 with ⟨b, hb⟩
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ⟨b, hb⟩ (Nat.succ_pos m)
    have hb0 : 0 < b := by
      by_contra h
      simp only [not_lt, Nat.le_zero] at h
      rw [h, mul_zero] at hb
      exact Nat.succ_ne_zero m hb
    have hdiv : (m + 1) / a = b := by
      rw [hb, Nat.mul_div_cancel_left _ ha0]
    have ha1 : a - 1 + 1 = a := by omega
    have hb1 : (m + 1) / a - 1 + 1 = b := by omega
    have hm1 : a * b - 1 = m := by omega
    refine Sigma.ext ?_ ?_
    · dsimp only
      rw [ha1, hb1, hm1]
    · refine (Subtype.heq_iff_coe_eq (fun x => ?_)).mpr ?_
      · dsimp only
        rw [ha1, hb1, hm1]
      · exact ha1
  right_inv p := by
    rcases p with ⟨a, b⟩
    have hpos : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hmul : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) := by omega
    dsimp only
    rw [hmul, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
    exact Prod.ext (by omega) (by omega)

lemma tsum_divisor_weighted {g : ℕ → ℝ}
    (hs : Summable (fun p : ℕ × ℕ => g ((p.1 + 1) * (p.2 + 1)))) :
    (∑' m : ℕ, (d (m + 1) : ℝ) * g (m + 1)) =
      ∑' a : ℕ, ∑' b : ℕ, g ((a + 1) * (b + 1)) := by
  have h1 : (∑' p : ℕ × ℕ, g ((p.1 + 1) * (p.2 + 1))) =
      ∑' a : ℕ, ∑' b : ℕ, g ((a + 1) * (b + 1)) := hs.tsum_prod
  rw [← h1]
  rw [← Equiv.tsum_eq divisorSigmaEquiv]
  have hs' : Summable (fun q : (m : ℕ) × { a : ℕ // a ∈ (m + 1).divisors } =>
      g (((divisorSigmaEquiv q).1 + 1) * ((divisorSigmaEquiv q).2 + 1))) :=
    (Equiv.summable_iff divisorSigmaEquiv).mpr hs
  rw [hs'.tsum_sigma' (fun m => hasSum_fintype _ |>.summable)]
  apply tsum_congr
  intro m
  have hval : ∀ a : { a : ℕ // a ∈ (m + 1).divisors },
      g (((divisorSigmaEquiv ⟨m, a⟩).1 + 1) * ((divisorSigmaEquiv ⟨m, a⟩).2 + 1)) = g (m + 1) := by
    intro ⟨a, ha⟩
    rw [Nat.mem_divisors] at ha
    rcases ha.1 with ⟨b, hb⟩
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ⟨b, hb⟩ (Nat.succ_pos m)
    have hb0 : 0 < b := by
      by_contra h
      simp only [not_lt, Nat.le_zero] at h
      rw [h, mul_zero] at hb
      exact Nat.succ_ne_zero m hb
    have hdiv : (m + 1) / a = b := by rw [hb, Nat.mul_div_cancel_left _ ha0]
    change g ((a - 1 + 1) * ((m + 1) / a - 1 + 1)) = g (m + 1)
    rw [hdiv, show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, ← hb]
  simp_rw [hval]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rfl

lemma summable_L {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℕ => (d (m + 1) : ℝ) * Real.exp (-s * (m + 1 : ℝ))) := by
  have hle : ∀ m : ℕ, (d (m + 1) : ℝ) ≤ (m + 1 : ℝ) := by
    intro m
    have hsub : (m + 1).divisors ⊆ Finset.Icc 1 (m + 1) := by
      intro a ha
      rw [Finset.mem_Icc]
      rw [Nat.mem_divisors] at ha
      exact ⟨Nat.pos_of_dvd_of_pos ha.1 (Nat.succ_pos m),
        Nat.le_of_dvd (Nat.succ_pos m) ha.1⟩
    have hcard : (m + 1).divisors.card ≤ m + 1 := by
      calc (m + 1).divisors.card ≤ (Finset.Icc 1 (m + 1)).card := Finset.card_le_card hsub
        _ = m + 1 := by simp
    exact_mod_cast hcard
  have hr : ‖Real.exp (-s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hdom : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * Real.exp (-s * (m + 1 : ℝ))) := by
    have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
    have hshift : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * (Real.exp (-s)) ^ (m + 1)) :=
      h0.comp_injective Nat.succ_injective
    refine hshift.congr fun m => ?_
    rw [← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hdom
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle m) (Real.exp_pos _).le

lemma summable_L1 {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℕ => ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * Real.exp (-s * (m + 1 : ℝ))) := by
  have hle : ∀ m : ℕ, (d (m + 1) : ℝ) ≤ (m + 1 : ℝ) := by
    intro m
    have hsub : (m + 1).divisors ⊆ Finset.Icc 1 (m + 1) := by
      intro a ha
      rw [Finset.mem_Icc]
      rw [Nat.mem_divisors] at ha
      exact ⟨Nat.pos_of_dvd_of_pos ha.1 (Nat.succ_pos m),
        Nat.le_of_dvd (Nat.succ_pos m) ha.1⟩
    have hcard : (m + 1).divisors.card ≤ m + 1 := by
      calc (m + 1).divisors.card ≤ (Finset.Icc 1 (m + 1)).card := Finset.card_le_card hsub
        _ = m + 1 := by simp
    exact_mod_cast hcard
  have hdom : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * Real.exp (-s * (m + 1 : ℝ))) := by
    have hr : ‖Real.exp (-(s / 2))‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : Summable (fun m : ℕ => (8 / s ^ 2) * (Real.exp (-(s / 2))) ^ (m + 1)) :=
      ((summable_geometric_of_norm_lt_one hr).comp_injective Nat.succ_injective).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hgeom
    have hx : 0 ≤ (s / 2) * (m + 1 : ℝ) := by positivity
    have hexp : ((s / 2) * (m + 1 : ℝ)) ^ 2 / 2 ≤ Real.exp ((s / 2) * (m + 1 : ℝ)) := by
      have h := Real.sum_le_exp_of_nonneg hx 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      linarith
    have hsq : (m + 1 : ℝ) ^ 2 ≤ (8 / s ^ 2) * Real.exp ((s / 2) * (m + 1 : ℝ)) := by
      have hpos : 0 < s ^ 2 := sq_pos_of_pos hs
      have h1 : (s ^ 2 / 8) * (m + 1 : ℝ) ^ 2 ≤ Real.exp ((s / 2) * (m + 1 : ℝ)) := by
        linarith
      calc (m + 1 : ℝ) ^ 2 = (8 / s ^ 2) * ((s ^ 2 / 8) * (m + 1 : ℝ) ^ 2) := by
            field_simp [hpos.ne']
        _ ≤ (8 / s ^ 2) * Real.exp ((s / 2) * (m + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (m + 1 : ℝ) ^ 2 * Real.exp (-s * (m + 1 : ℝ))
        ≤ ((8 / s ^ 2) * Real.exp ((s / 2) * (m + 1 : ℝ))) * Real.exp (-s * (m + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = (8 / s ^ 2) * (Real.exp (-(s / 2))) ^ (m + 1) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hdom
  have h1 : (m + 1 : ℝ) * (d (m + 1) : ℝ) ≤ (m + 1 : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hle m) (by positivity)
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

lemma tsum_exp_succ {u : ℝ} (hu : 0 < u) :
    (∑' b : ℕ, Real.exp (-u * (b + 1 : ℝ))) = 1 / (Real.exp u - 1) := by
  have hr : ‖Real.exp (-u)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : (∑' b : ℕ, Real.exp (-u * (b + 1 : ℝ))) =
      Real.exp (-u) * ∑' b : ℕ, (Real.exp (-u)) ^ b := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro b
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [h1, tsum_geometric_of_norm_lt_one hr]
  have heu : 0 < Real.exp u := Real.exp_pos u
  have hsub : Real.exp u - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hu]
  rw [Real.exp_neg]
  field_simp [heu.ne', hsub]

lemma tsum_succ_mul_exp_succ {u : ℝ} (hu : 0 < u) :
    (∑' b : ℕ, ((b + 1 : ℕ) : ℝ) * Real.exp (-u * (b + 1 : ℝ))) =
      Real.exp u / (Real.exp u - 1) ^ 2 := by
  have hr : ‖Real.exp (-u)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).tsum_eq
  have hshift : (∑' b : ℕ, ((b + 1 : ℕ) : ℝ) * (Real.exp (-u)) ^ (b + 1)) =
      Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 := by
    rw [← h0]
    have hsplit := ((hasSum_coe_mul_geometric_of_norm_lt_one hr).summable).tsum_eq_zero_add
    rw [hsplit]
    simp
  have hcongr : (∑' b : ℕ, ((b + 1 : ℕ) : ℝ) * Real.exp (-u * (b + 1 : ℝ))) =
      ∑' b : ℕ, ((b + 1 : ℕ) : ℝ) * (Real.exp (-u)) ^ (b + 1) := by
    apply tsum_congr
    intro b
    rw [← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [hcongr, hshift]
  have heu : 0 < Real.exp u := Real.exp_pos u
  have hsub : Real.exp u - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hu]
  rw [Real.exp_neg]
  field_simp [heu.ne', hsub]

lemma L_eq_tsum {s : ℝ} (hs : 0 < s) :
    L s = ∑' a : ℕ, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1) := by
  unfold L
  have h := tsum_divisor_weighted (g := fun n => Real.exp (-s * (n : ℝ))) (summable_prod_exp hs)
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [h]
  apply tsum_congr
  intro a
  have hu : 0 < s * (a + 1 : ℝ) := by positivity
  rw [← tsum_exp_succ hu]
  apply tsum_congr
  intro b
  congr 1
  push_cast
  ring

lemma L1_eq_tsum {s : ℝ} (hs : 0 < s) :
    L1 s = ∑' a : ℕ, (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) /
      (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2 := by
  unfold L1
  have h := tsum_divisor_weighted (g := fun n => (n : ℝ) * Real.exp (-s * (n : ℝ)))
    (summable_prod_mul_exp hs)
  have hcongr : (∑' m : ℕ, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * Real.exp (-s * (m + 1 : ℝ))) =
      ∑' m : ℕ, (d (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * Real.exp (-s * ((m + 1 : ℕ) : ℝ))) := by
    apply tsum_congr
    intro m
    push_cast
    ring
  rw [hcongr, h]
  apply tsum_congr
  intro a
  have hu : 0 < s * (a + 1 : ℝ) := by positivity
  have hmul : (∑' b : ℕ, (((a + 1) * (b + 1) : ℕ) : ℝ) *
      Real.exp (-s * (((a + 1) * (b + 1) : ℕ) : ℝ))) =
      (a + 1 : ℝ) * ∑' b : ℕ, ((b + 1 : ℕ) : ℝ) * Real.exp (-(s * (a + 1 : ℝ)) * (b + 1 : ℝ)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro b
    push_cast
    ring_nf
  rw [hmul, tsum_succ_mul_exp_succ hu]
  ring

lemma summable_inv_exp_sub_one {s : ℝ} (hs : 0 < s) :
    Summable (fun a : ℕ => 1 / (Real.exp (s * (a + 1 : ℝ)) - 1)) := by
  have hr : ‖Real.exp (-s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hdom : Summable (fun a : ℕ => (1 / (1 - Real.exp (-s))) * (Real.exp (-s)) ^ (a + 1)) :=
    ((summable_geometric_of_norm_lt_one hr).comp_injective Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) hdom
  · have : 1 < Real.exp (s * (a + 1 : ℝ)) := Real.one_lt_exp_iff.mpr (by positivity)
    exact div_nonneg zero_le_one (by linarith)
  · have ha : s ≤ s * (a + 1 : ℝ) := by nlinarith
    have h1 : Real.exp (-(s * (a + 1 : ℝ))) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    have h2 : 0 < 1 - Real.exp (-s) := by linarith [Real.exp_lt_one_iff.mpr (show -s < 0 by linarith)]
    have h3 : 1 - Real.exp (-s) ≤ 1 - Real.exp (-(s * (a + 1 : ℝ))) := by linarith
    have hepos : 0 < Real.exp (s * (a + 1 : ℝ)) := Real.exp_pos _
    have hsub : 0 < Real.exp (s * (a + 1 : ℝ)) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr (show 0 < s * (a + 1 : ℝ) by positivity)]
    have hlhs : 1 / (Real.exp (s * (a + 1 : ℝ)) - 1) =
        Real.exp (-(s * (a + 1 : ℝ))) / (1 - Real.exp (-(s * (a + 1 : ℝ)))) := by
      rw [Real.exp_neg]
      field_simp [hepos.ne', hsub.ne']
    have hpow : (Real.exp (-s)) ^ (a + 1) = Real.exp (-(s * (a + 1 : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hlhs, hpow, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le h2 h3

lemma summable_L1_term {s : ℝ} (hs : 0 < s) :
    Summable (fun a : ℕ => (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) /
      (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2) := by
  have hr : ‖Real.exp (-s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hdom : Summable (fun a : ℕ =>
      (1 / (1 - Real.exp (-s)) ^ 2) * (((a + 1 : ℕ) : ℝ) * (Real.exp (-s)) ^ (a + 1))) :=
    (h0.comp_injective Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) hdom
  have ha : s ≤ s * (a + 1 : ℝ) := by nlinarith
  have h1 : Real.exp (-(s * (a + 1 : ℝ))) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have h2 : 0 < 1 - Real.exp (-s) := by linarith [Real.exp_lt_one_iff.mpr (show -s < 0 by linarith)]
  have h3 : (1 - Real.exp (-s)) ^ 2 ≤ (1 - Real.exp (-(s * (a + 1 : ℝ)))) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have hepos : 0 < Real.exp (s * (a + 1 : ℝ)) := Real.exp_pos _
  have hsub : 0 < Real.exp (s * (a + 1 : ℝ)) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show 0 < s * (a + 1 : ℝ) by positivity)]
  have hlhs : (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) / (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2 =
      ((a + 1 : ℝ) * Real.exp (-(s * (a + 1 : ℝ)))) / (1 - Real.exp (-(s * (a + 1 : ℝ)))) ^ 2 := by
    rw [Real.exp_neg]
    field_simp [hepos.ne', hsub.ne']
  have hpow : (Real.exp (-s)) ^ (a + 1) = Real.exp (-(s * (a + 1 : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hlhs, hpow, one_div_mul_eq_div]
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h2) h3

lemma L_lower {s : ℝ} (hs : 0 < s) (_hs2 : s ≤ 1 / 2) :
    (1 / s) * (Real.log (1 / s) - 1) ≤ L s := by
  rw [L_eq_tsum hs]
  let N : ℕ := ⌊1 / s⌋₊
  have hsum_le : (∑ a ∈ Finset.range N, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1)) ≤
      ∑' a : ℕ, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1) := by
    apply Summable.sum_le_tsum (Finset.range N)
    · intro a _
      have : 1 < Real.exp (s * (a + 1 : ℝ)) := Real.one_lt_exp_iff.mpr (by positivity)
      exact div_nonneg zero_le_one (by linarith)
    · exact summable_inv_exp_sub_one hs
  have hterm : ∀ a ∈ Finset.range N,
      1 / (s * (a + 1 : ℝ)) - 1 ≤ 1 / (Real.exp (s * (a + 1 : ℝ)) - 1) := by
    intro a _
    have hu : 0 < s * (a + 1 : ℝ) := by positivity
    have hsub : 0 < Real.exp (s * (a + 1 : ℝ)) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr hu]
    have hexp : 1 - s * (a + 1 : ℝ) ≤ Real.exp (-(s * (a + 1 : ℝ))) := by
      linarith [Real.add_one_le_exp (-(s * (a + 1 : ℝ)))]
    have hmul : (1 - s * (a + 1 : ℝ)) * Real.exp (s * (a + 1 : ℝ)) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (s * (a + 1 : ℝ))).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    rw [sub_le_iff_le_add, div_le_iff₀ hu]
    have hkey : (1 - s * (a + 1 : ℝ)) * (Real.exp (s * (a + 1 : ℝ)) - 1) ≤ s * (a + 1 : ℝ) := by
      nlinarith
    have hkey2 : 1 - s * (a + 1 : ℝ) ≤ s * (a + 1 : ℝ) / (Real.exp (s * (a + 1 : ℝ)) - 1) := by
      rwa [le_div_iff₀ hsub]
    have hkey4 : (1 / (Real.exp (s * (a + 1 : ℝ)) - 1) + 1) * (s * (a + 1 : ℝ)) =
        s * (a + 1 : ℝ) / (Real.exp (s * (a + 1 : ℝ)) - 1) + s * (a + 1 : ℝ) := by ring
    linarith
  have h1 : (∑ a ∈ Finset.range N, (1 / (s * (a + 1 : ℝ)) - 1)) ≤
      ∑ a ∈ Finset.range N, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1) :=
    Finset.sum_le_sum hterm
  have h2 : ∑ a ∈ Finset.range N, (1 / (s * (a + 1 : ℝ)) - 1) =
      (1 / s) * (∑ a ∈ Finset.range N, (1 : ℝ) / ((a + 1 : ℕ) : ℝ)) - (N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    push_cast
    rw [one_div_mul_one_div]
  have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hN_gt : 1 / s < ((N + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (1 / s)
  have hlog : Real.log (1 / s) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hN_gt.le
  have hharm := harmonic_lower N
  have h3 : (1 / s) * (Real.log (1 / s) - 1) ≤
      (1 / s) * (∑ a ∈ Finset.range N, (1 : ℝ) / ((a + 1 : ℕ) : ℝ)) - (N : ℝ) := by
    have h4 : (1 / s) * Real.log (1 / s) ≤
        (1 / s) * (∑ a ∈ Finset.range N, (1 : ℝ) / ((a + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (hlog.trans hharm) (by positivity)
    linarith
  linarith

lemma L_upper {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    L s ≤ (1 / s) * (Real.log (1 / s) + 3) := by
  rw [L_eq_tsum hs]
  let N : ℕ := ⌊1 / s⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one, one_le_div hs]; linarith)
  have hsplit := (summable_inv_exp_sub_one hs).sum_add_tsum_nat_add N
  rw [← hsplit]
  have hpart1 : (∑ a ∈ Finset.range N, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1)) ≤
      (1 / s) * (Real.log (1 / s) + 1) := by
    have hterm : ∀ a ∈ Finset.range N,
        1 / (Real.exp (s * (a + 1 : ℝ)) - 1) ≤ (1 / s) * (1 / ((a + 1 : ℕ) : ℝ)) := by
      intro a _
      have hu : 0 < s * (a + 1 : ℝ) := by positivity
      have hexp : s * (a + 1 : ℝ) ≤ Real.exp (s * (a + 1 : ℝ)) - 1 := by
        linarith [Real.add_one_le_exp (s * (a + 1 : ℝ))]
      calc 1 / (Real.exp (s * (a + 1 : ℝ)) - 1)
          ≤ 1 / (s * (a + 1 : ℝ)) := one_div_le_one_div_of_le hu hexp
        _ = (1 / s) * (1 / ((a + 1 : ℕ) : ℝ)) := by push_cast; rw [one_div_mul_one_div]
    calc (∑ a ∈ Finset.range N, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1))
        ≤ ∑ a ∈ Finset.range N, (1 / s) * (1 / ((a + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
      _ = (1 / s) * ∑ a ∈ Finset.range N, (1 : ℝ) / ((a + 1 : ℕ) : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (1 / s) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_upper N hN1) (by positivity)
      _ ≤ (1 / s) * (Real.log (1 / s) + 1) := by
          have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
          have hlog : Real.log (N : ℝ) ≤ Real.log (1 / s) :=
            Real.log_le_log (by positivity) hN_le
          have h0 : 0 ≤ 1 / s := by positivity
          nlinarith
  have hpart2 : (∑' a : ℕ, 1 / (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1)) ≤ 2 / s := by
    have hdom : Summable (fun a : ℕ => 2 * Real.exp (-s * (a + 1 : ℝ))) := by
      have hr : ‖Real.exp (-s)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have h := ((summable_geometric_of_norm_lt_one hr).comp_injective Nat.succ_injective).mul_left 2
      refine h.congr fun a => ?_
      simp only [Function.comp_apply]
      rw [← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hle : (∑' a : ℕ, 1 / (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1)) ≤
        ∑' a : ℕ, 2 * Real.exp (-s * (a + 1 : ℝ)) := by
      have hs_shift : Summable (fun a : ℕ => 1 / (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1)) :=
        (summable_inv_exp_sub_one hs).comp_injective (add_left_injective N)
      apply Summable.tsum_le_tsum _ hs_shift hdom
      intro a
      have hu1 : 1 ≤ s * ((a + N : ℕ) + 1 : ℝ) := by
        have hN_gt : 1 / s < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
        have h1 : 1 < s * ((N : ℝ) + 1) := by rwa [div_lt_iff₀ hs, mul_comm] at hN_gt
        have h2 : (N : ℝ) + 1 ≤ ((a + N : ℕ) + 1 : ℝ) := by push_cast; linarith
        nlinarith
      have he2 : 2 ≤ Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) := by
        linarith [Real.add_one_le_exp (s * ((a + N : ℕ) + 1 : ℝ))]
      have hsub : 0 < Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1 := by linarith
      have hinv : 1 / (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1) ≤
          2 * Real.exp (-(s * ((a + N : ℕ) + 1 : ℝ))) := by
        rw [Real.exp_neg, div_le_iff₀ hsub]
        have hpos : 0 < Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) := Real.exp_pos _
        have hkey : 1 * Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) ≤
            2 * (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1) := by linarith
        have hdiv := div_le_div_of_nonneg_right hkey hpos.le
        rw [mul_div_cancel_right₀ _ hpos.ne'] at hdiv
        calc (1 : ℝ) ≤ 2 * (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1) /
              Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) := hdiv
          _ = 2 * (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)))⁻¹ *
              (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1) := by ring
      have hmon : Real.exp (-(s * ((a + N : ℕ) + 1 : ℝ))) ≤ Real.exp (-s * (a + 1 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
      linarith
    calc (∑' a : ℕ, 1 / (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1))
        ≤ ∑' a : ℕ, 2 * Real.exp (-s * (a + 1 : ℝ)) := hle
      _ = 2 * ∑' a : ℕ, Real.exp (-s * (a + 1 : ℝ)) := tsum_mul_left
      _ = 2 * (1 / (Real.exp s - 1)) := by rw [tsum_exp_succ hs]
      _ ≤ 2 * (1 / s) := by
          have hexp : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
          exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hs hexp) (by norm_num)
      _ = 2 / s := by ring
  have hsum_eq : (1 / s) * (Real.log (1 / s) + 1) + 2 / s = (1 / s) * (Real.log (1 / s) + 3) := by
    ring
  linarith

lemma L_upper_all {s : ℝ} (hs : 0 < s) :
    L s ≤ (1 / s) * (max (Real.log (1 / s)) 0 + 3) := by
  by_cases hs2 : s ≤ 1 / 2
  · have h := L_upper hs hs2
    have hmax : Real.log (1 / s) ≤ max (Real.log (1 / s)) 0 := le_max_left _ _
    have h0 : 0 ≤ 1 / s := by positivity
    nlinarith
  · push Not at hs2
    rw [L_eq_tsum hs]
    have hdom : Summable (fun a : ℕ => 3 * Real.exp (-s * (a + 1 : ℝ))) := by
      have hr : ‖Real.exp (-s)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have h := ((summable_geometric_of_norm_lt_one hr).comp_injective Nat.succ_injective).mul_left 3
      refine h.congr fun a => ?_
      simp only [Function.comp_apply]
      rw [← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hle : (∑' a : ℕ, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1)) ≤
        ∑' a : ℕ, 3 * Real.exp (-s * (a + 1 : ℝ)) := by
      apply Summable.tsum_le_tsum _ (summable_inv_exp_sub_one hs) hdom
      intro a
      have hu : 1 / 2 ≤ s * (a + 1 : ℝ) := by nlinarith
      have he : 3 / 2 ≤ Real.exp (s * (a + 1 : ℝ)) := by
        linarith [Real.add_one_le_exp (s * (a + 1 : ℝ))]
      have hsub : 0 < Real.exp (s * (a + 1 : ℝ)) - 1 := by linarith
      have hpos : 0 < Real.exp (s * (a + 1 : ℝ)) := Real.exp_pos _
      rw [show -s * (a + 1 : ℝ) = -(s * (a + 1 : ℝ)) by ring, Real.exp_neg, div_le_iff₀ hsub]
      have hkey : 1 * Real.exp (s * (a + 1 : ℝ)) ≤ 3 * (Real.exp (s * (a + 1 : ℝ)) - 1) := by linarith
      have hdiv := div_le_div_of_nonneg_right hkey hpos.le
      rw [mul_div_cancel_right₀ _ hpos.ne'] at hdiv
      calc (1 : ℝ) ≤ 3 * (Real.exp (s * (a + 1 : ℝ)) - 1) / Real.exp (s * (a + 1 : ℝ)) := hdiv
        _ = 3 * (Real.exp (s * (a + 1 : ℝ)))⁻¹ * (Real.exp (s * (a + 1 : ℝ)) - 1) := by ring
    have hbound : (∑' a : ℕ, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1)) ≤ 3 / s := by
      calc (∑' a : ℕ, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1))
          ≤ ∑' a : ℕ, 3 * Real.exp (-s * (a + 1 : ℝ)) := hle
        _ = 3 * ∑' a : ℕ, Real.exp (-s * (a + 1 : ℝ)) := tsum_mul_left
        _ = 3 * (1 / (Real.exp s - 1)) := by rw [tsum_exp_succ hs]
        _ ≤ 3 * (1 / s) := by
            have hexp : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
            exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hs hexp) (by norm_num)
        _ = 3 / s := by ring
    have hmax : (0 : ℝ) ≤ max (Real.log (1 / s)) 0 := le_max_right _ _
    have h0 : 0 ≤ 1 / s := by positivity
    have h3 : 3 / s = (1 / s) * 3 := by ring
    nlinarith

lemma L1_lower {s : ℝ} (hs : 0 < s) (_hs2 : s ≤ 1 / 2) :
    (1 / s ^ 2) * (Real.log (1 / s) - 1) ≤ L1 s := by
  rw [L1_eq_tsum hs]
  let N : ℕ := ⌊1 / s⌋₊
  have hsum_le : (∑ a ∈ Finset.range N,
      (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) / (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2) ≤
      ∑' a : ℕ, (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) /
        (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2 :=
    Summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity) (summable_L1_term hs)
  have hterm : ∀ a ∈ Finset.range N,
      1 / (s ^ 2 * (a + 1 : ℝ)) - 1 / s ≤
        (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) / (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2 := by
    intro a _
    set u : ℝ := s * (a + 1 : ℝ)
    have hu : 0 < u := by positivity
    have hsub : 0 < Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.mpr hu]
    have h1 : Real.exp u - 1 ≤ u * Real.exp u := by
      have hexp : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos u).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have hsq : (Real.exp u - 1) ^ 2 ≤ (u * Real.exp u) ^ 2 :=
      sq_le_sq' (by linarith) h1
    have hge1 : Real.exp (-u) / u ^ 2 ≤ Real.exp u / (Real.exp u - 1) ^ 2 := by
      have hpos1 : 0 < (Real.exp u - 1) ^ 2 := sq_pos_of_pos hsub
      have hpos2 : 0 < u ^ 2 := sq_pos_of_pos hu
      rw [div_le_div_iff₀ hpos2 hpos1, Real.exp_neg]
      have hepos : 0 < Real.exp u := Real.exp_pos u
      have hkey : (Real.exp u)⁻¹ * (Real.exp u - 1) ^ 2 ≤ (Real.exp u)⁻¹ * (u * Real.exp u) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hepos.le)
      have hsimp : (Real.exp u)⁻¹ * (u * Real.exp u) ^ 2 = Real.exp u * u ^ 2 := by
        field_simp [hepos.ne']
      linarith
    have hge2 : (1 - u) / u ^ 2 ≤ Real.exp (-u) / u ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg u)
      linarith [Real.add_one_le_exp (-u)]
    have hge3 := hge2.trans hge1
    have hmul := mul_le_mul_of_nonneg_left hge3 (show (0 : ℝ) ≤ (a + 1 : ℝ) by positivity)
    have hlhs : (a + 1 : ℝ) * ((1 - u) / u ^ 2) = 1 / (s ^ 2 * (a + 1 : ℝ)) - 1 / s := by
      simp only [u]
      have ha : (a + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hs.ne', ha]
    have hrhs : (a + 1 : ℝ) * (Real.exp u / (Real.exp u - 1) ^ 2) =
        (a + 1 : ℝ) * Real.exp u / (Real.exp u - 1) ^ 2 := by ring
    linarith
  have h1 := Finset.sum_le_sum hterm
  have h2 : ∑ a ∈ Finset.range N, (1 / (s ^ 2 * (a + 1 : ℝ)) - 1 / s) =
      (1 / s ^ 2) * (∑ a ∈ Finset.range N, (1 : ℝ) / ((a + 1 : ℕ) : ℝ)) - (N : ℝ) / s := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro a _
      push_cast
      rw [one_div_mul_one_div]
    · ring
  have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hN_div : (N : ℝ) / s ≤ 1 / s ^ 2 := by
    calc (N : ℝ) / s ≤ (1 / s) / s := div_le_div_of_nonneg_right hN_le hs.le
      _ = 1 / s ^ 2 := by ring
  have hN_gt : 1 / s < ((N + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (1 / s)
  have hlog : Real.log (1 / s) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hN_gt.le
  have hharm := harmonic_lower N
  have h3 : (1 / s ^ 2) * Real.log (1 / s) ≤
      (1 / s ^ 2) * (∑ a ∈ Finset.range N, (1 : ℝ) / ((a + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (hlog.trans hharm) (by positivity)
  linarith

lemma L1_upper {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    L1 s ≤ (1 / s ^ 2) * (Real.log (1 / s) + 15) := by
  rw [L1_eq_tsum hs]
  let N : ℕ := ⌊1 / s⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one, one_le_div hs]; linarith)
  have hsplit := (summable_L1_term hs).sum_add_tsum_nat_add N
  rw [← hsplit]
  have hpart1 : (∑ a ∈ Finset.range N,
      (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) / (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2) ≤
      (1 / s ^ 2) * (Real.log (1 / s) + 3) := by
    have hterm : ∀ a ∈ Finset.range N,
        (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) / (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2 ≤
          (1 / s ^ 2) * (1 / ((a + 1 : ℕ) : ℝ)) + 2 / s := by
      intro a ha
      rw [Finset.mem_range] at ha
      set u : ℝ := s * (a + 1 : ℝ)
      have hu0 : 0 < u := by positivity
      have hu1 : u ≤ 1 := by
        have haN : (a + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast ha
        have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
        have : (a + 1 : ℝ) ≤ 1 / s := haN.trans hN_le
        rwa [le_div_iff₀ hs, mul_comm] at this
      have hexp1 : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
      have hexp2 : Real.exp u ≤ 1 + 2 * u := exp_le_one_add_two_mul hu0.le hu1
      have hsq : u ^ 2 ≤ (Real.exp u - 1) ^ 2 := sq_le_sq' (by linarith) hexp1
      have hdiv : Real.exp u / (Real.exp u - 1) ^ 2 ≤ (1 + 2 * u) / u ^ 2 := by
        calc Real.exp u / (Real.exp u - 1) ^ 2
            ≤ (1 + 2 * u) / (Real.exp u - 1) ^ 2 :=
              div_le_div_of_nonneg_right hexp2 (sq_nonneg _)
          _ ≤ (1 + 2 * u) / u ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hu0) hsq
      have hmul := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ (a + 1 : ℝ) by positivity)
      have hrhs : (a + 1 : ℝ) * ((1 + 2 * u) / u ^ 2) =
          (1 / s ^ 2) * (1 / ((a + 1 : ℕ) : ℝ)) + 2 / s := by
        simp only [u]
        have ha0 : (a + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hs.ne', ha0]
      have hlhs : (a + 1 : ℝ) * (Real.exp u / (Real.exp u - 1) ^ 2) =
          (a + 1 : ℝ) * Real.exp u / (Real.exp u - 1) ^ 2 := by ring
      linarith
    have h1 := Finset.sum_le_sum hterm
    have h2 : ∑ a ∈ Finset.range N, ((1 / s ^ 2) * (1 / ((a + 1 : ℕ) : ℝ)) + 2 / s) =
        (1 / s ^ 2) * (∑ a ∈ Finset.range N, (1 : ℝ) / ((a + 1 : ℕ) : ℝ)) + 2 * (N : ℝ) / s := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    have hlog : Real.log (N : ℝ) ≤ Real.log (1 / s) :=
      Real.log_le_log (by positivity) hN_le
    have hharm := harmonic_upper N hN1
    have hN2 : 2 * (N : ℝ) / s ≤ 2 / s ^ 2 := by
      calc 2 * (N : ℝ) / s ≤ 2 * (1 / s) / s :=
            div_le_div_of_nonneg_right (by linarith) hs.le
        _ = 2 / s ^ 2 := by ring
    have h3 : (1 / s ^ 2) * (∑ a ∈ Finset.range N, (1 : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
        (1 / s ^ 2) * (Real.log (1 / s) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsum_eq : (1 / s ^ 2) * (Real.log (1 / s) + 1) + 2 / s ^ 2 =
        (1 / s ^ 2) * (Real.log (1 / s) + 3) := by ring
    linarith
  have hpart2 : (∑' a : ℕ, ((a + N : ℕ) + 1 : ℝ) * Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) /
      (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1) ^ 2) ≤ 12 / s ^ 2 := by
    have hdom : Summable (fun a : ℕ =>
        4 * (((a + N : ℕ) + 1 : ℝ) * Real.exp (-s * ((a + N : ℕ) + 1 : ℝ)))) := by
      have hr : ‖Real.exp (-s)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
      have hshift : Summable (fun a : ℕ =>
          (((a + N + 1 : ℕ) : ℝ) * (Real.exp (-s)) ^ (a + N + 1))) :=
        h0.comp_injective (fun x y h => by omega)
      refine (hshift.mul_left 4).congr fun a => ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      congr 2
      ring
    have hle1 : (∑' a : ℕ, ((a + N : ℕ) + 1 : ℝ) * Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) /
        (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1) ^ 2) ≤
        ∑' a : ℕ, 4 * (((a + N : ℕ) + 1 : ℝ) * Real.exp (-s * ((a + N : ℕ) + 1 : ℝ))) := by
      have hs_shift : Summable (fun a : ℕ =>
          ((a + N : ℕ) + 1 : ℝ) * Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) /
            (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1) ^ 2) :=
        (summable_L1_term hs).comp_injective (add_left_injective N)
      apply Summable.tsum_le_tsum _ hs_shift hdom
      intro a
      set u : ℝ := s * ((a + N : ℕ) + 1 : ℝ)
      have hu1 : 1 ≤ u := by
        have hN_gt : 1 / s < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
        have h1 : 1 < s * ((N : ℝ) + 1) := by rwa [div_lt_iff₀ hs, mul_comm] at hN_gt
        have h2 : (N : ℝ) + 1 ≤ ((a + N : ℕ) + 1 : ℝ) := by push_cast; linarith
        nlinarith
      have he2 : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hsub : Real.exp u / 2 ≤ Real.exp u - 1 := by linarith
      have hsq : (Real.exp u / 2) ^ 2 ≤ (Real.exp u - 1) ^ 2 :=
        sq_le_sq' (by linarith [Real.exp_pos u]) hsub
      have hkey : Real.exp u / (Real.exp u - 1) ^ 2 ≤ 4 * Real.exp (-u) := by
        have hpos : 0 < (Real.exp u / 2) ^ 2 := by positivity
        calc Real.exp u / (Real.exp u - 1) ^ 2
            ≤ Real.exp u / (Real.exp u / 2) ^ 2 :=
              div_le_div_of_nonneg_left (Real.exp_pos u).le hpos hsq
          _ = 4 * Real.exp (-u) := by
              rw [Real.exp_neg]
              field_simp [(Real.exp_pos u).ne']
              norm_num
      have hmul := mul_le_mul_of_nonneg_left hkey (show (0 : ℝ) ≤ ((a + N : ℕ) + 1 : ℝ) by positivity)
      have hrhs : ((a + N : ℕ) + 1 : ℝ) * (4 * Real.exp (-u)) =
          4 * (((a + N : ℕ) + 1 : ℝ) * Real.exp (-s * ((a + N : ℕ) + 1 : ℝ))) := by
        simp only [u]
        ring_nf
      have hlhs : ((a + N : ℕ) + 1 : ℝ) * (Real.exp u / (Real.exp u - 1) ^ 2) =
          ((a + N : ℕ) + 1 : ℝ) * Real.exp u / (Real.exp u - 1) ^ 2 := by ring
      linarith
    have hdom_all : Summable (fun b : ℕ => ((b + 1 : ℕ) : ℝ) * Real.exp (-s * (b + 1 : ℝ))) := by
      have hr : ‖Real.exp (-s)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
      refine (h0.comp_injective Nat.succ_injective).congr fun b => ?_
      simp only [Function.comp_apply]
      rw [← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have htail_le : (∑' a : ℕ, ((a + N : ℕ) + 1 : ℝ) * Real.exp (-s * ((a + N : ℕ) + 1 : ℝ))) ≤
        ∑' b : ℕ, ((b + 1 : ℕ) : ℝ) * Real.exp (-s * (b + 1 : ℝ)) := by
      have hsp := hdom_all.sum_add_tsum_nat_add N
      have hnonneg : 0 ≤ ∑ b ∈ Finset.range N, ((b + 1 : ℕ) : ℝ) * Real.exp (-s * (b + 1 : ℝ)) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hcongr : (∑' a : ℕ, ((a + N : ℕ) + 1 : ℝ) * Real.exp (-s * ((a + N : ℕ) + 1 : ℝ))) =
          ∑' a : ℕ, (((a + N) + 1 : ℕ) : ℝ) * Real.exp (-s * ((a + N : ℕ) + 1 : ℝ)) := by
        apply tsum_congr
        intro a
        push_cast
        ring
      rw [hcongr]
      linarith
    have he3 : Real.exp s ≤ 3 := by
      calc Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hsub : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    have hsq : s ^ 2 ≤ (Real.exp s - 1) ^ 2 := sq_le_sq' (by linarith) hsub
    have hbound : Real.exp s / (Real.exp s - 1) ^ 2 ≤ 3 / s ^ 2 := by
      calc Real.exp s / (Real.exp s - 1) ^ 2
          ≤ 3 / (Real.exp s - 1) ^ 2 := div_le_div_of_nonneg_right he3 (sq_nonneg _)
        _ ≤ 3 / s ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hs) hsq
    calc (∑' a : ℕ, ((a + N : ℕ) + 1 : ℝ) * Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) /
          (Real.exp (s * ((a + N : ℕ) + 1 : ℝ)) - 1) ^ 2)
        ≤ ∑' a : ℕ, 4 * (((a + N : ℕ) + 1 : ℝ) * Real.exp (-s * ((a + N : ℕ) + 1 : ℝ))) := hle1
      _ = 4 * ∑' a : ℕ, ((a + N : ℕ) + 1 : ℝ) * Real.exp (-s * ((a + N : ℕ) + 1 : ℝ)) :=
          tsum_mul_left
      _ ≤ 4 * ∑' b : ℕ, ((b + 1 : ℕ) : ℝ) * Real.exp (-s * (b + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left htail_le (by norm_num)
      _ = 4 * (Real.exp s / (Real.exp s - 1) ^ 2) := by rw [tsum_succ_mul_exp_succ hs]
      _ ≤ 4 * (3 / s ^ 2) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = 12 / s ^ 2 := by ring
  have hsum_eq : (1 / s ^ 2) * (Real.log (1 / s) + 3) + 12 / s ^ 2 =
      (1 / s ^ 2) * (Real.log (1 / s) + 15) := by ring
  linarith

lemma L1_upper_all {s : ℝ} (hs : 0 < s) :
    L1 s ≤ (1 / s ^ 2) * (max (Real.log (1 / s)) 0 + 54) := by
  by_cases hs2 : s ≤ 1 / 2
  · have h := L1_upper hs hs2
    have hmax : Real.log (1 / s) ≤ max (Real.log (1 / s)) 0 := le_max_left _ _
    have h0 : 0 ≤ 1 / s ^ 2 := by positivity
    nlinarith
  · push Not at hs2
    rw [L1_eq_tsum hs]
    have hdom : Summable (fun a : ℕ => 9 * (((a + 1 : ℕ) : ℝ) * Real.exp (-s * (a + 1 : ℝ)))) := by
      have hr : ‖Real.exp (-s)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
      refine ((h0.comp_injective Nat.succ_injective).mul_left 9).congr fun a => ?_
      simp only [Function.comp_apply]
      rw [← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hle : (∑' a : ℕ, (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) /
        (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2) ≤
        ∑' a : ℕ, 9 * (((a + 1 : ℕ) : ℝ) * Real.exp (-s * (a + 1 : ℝ))) := by
      apply Summable.tsum_le_tsum _ (summable_L1_term hs) hdom
      intro a
      set u : ℝ := s * (a + 1 : ℝ)
      have hu : 1 / 2 ≤ u := by simp only [u]; nlinarith
      have he : 3 / 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hsub : Real.exp u / 3 ≤ Real.exp u - 1 := by linarith
      have hsq : (Real.exp u / 3) ^ 2 ≤ (Real.exp u - 1) ^ 2 :=
        sq_le_sq' (by linarith [Real.exp_pos u]) hsub
      have hkey : Real.exp u / (Real.exp u - 1) ^ 2 ≤ 9 * Real.exp (-u) := by
        have hpos : 0 < (Real.exp u / 3) ^ 2 := by positivity
        calc Real.exp u / (Real.exp u - 1) ^ 2
            ≤ Real.exp u / (Real.exp u / 3) ^ 2 :=
              div_le_div_of_nonneg_left (Real.exp_pos u).le hpos hsq
          _ = 9 * Real.exp (-u) := by
              rw [Real.exp_neg]
              field_simp [(Real.exp_pos u).ne']
              norm_num
      have hmul := mul_le_mul_of_nonneg_left hkey (show (0 : ℝ) ≤ (a + 1 : ℝ) by positivity)
      have hrhs : (a + 1 : ℝ) * (9 * Real.exp (-u)) =
          9 * (((a + 1 : ℕ) : ℝ) * Real.exp (-s * (a + 1 : ℝ))) := by
        simp only [u]; push_cast; ring_nf
      have hlhs : (a + 1 : ℝ) * (Real.exp u / (Real.exp u - 1) ^ 2) =
          (a + 1 : ℝ) * Real.exp u / (Real.exp u - 1) ^ 2 := by ring
      linarith
    have hes : 3 / 2 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have hsub1 : Real.exp s / 3 ≤ Real.exp s - 1 := by linarith
    have hsub2 : s ^ 2 / 2 ≤ Real.exp s - 1 := by
      have h := Real.sum_le_exp_of_nonneg hs.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      linarith
    have hbound1 : Real.exp s / (Real.exp s - 1) ^ 2 ≤ 6 / s ^ 2 := by
      have hsub_pos : 0 < Real.exp s - 1 := by linarith
      have h1 : Real.exp s / (Real.exp s - 1) ≤ 3 := by
        rw [div_le_iff₀ hsub_pos]
        linarith
      have h2 : 1 / (Real.exp s - 1) ≤ 2 / s ^ 2 := by
        rw [div_le_div_iff₀ hsub_pos (sq_pos_of_pos hs)]
        linarith
      calc Real.exp s / (Real.exp s - 1) ^ 2
          = (Real.exp s / (Real.exp s - 1)) * (1 / (Real.exp s - 1)) := by
              rw [sq, div_mul_div_comm, mul_one]
        _ ≤ 3 * (2 / s ^ 2) := mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = 6 / s ^ 2 := by ring
    have hbound : (∑' a : ℕ, (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) /
        (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2) ≤ 54 / s ^ 2 := by
      calc _ ≤ ∑' a : ℕ, 9 * (((a + 1 : ℕ) : ℝ) * Real.exp (-s * (a + 1 : ℝ))) := hle
        _ = 9 * ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) * Real.exp (-s * (a + 1 : ℝ)) := tsum_mul_left
        _ = 9 * (Real.exp s / (Real.exp s - 1) ^ 2) := by rw [tsum_succ_mul_exp_succ hs]
        _ ≤ 9 * (6 / s ^ 2) := mul_le_mul_of_nonneg_left hbound1 (by norm_num)
        _ = 54 / s ^ 2 := by ring
    have hmax : (0 : ℝ) ≤ max (Real.log (1 / s)) 0 := le_max_right _ _
    have h0 : 0 ≤ 1 / s ^ 2 := by positivity
    have h54 : 54 / s ^ 2 = (1 / s ^ 2) * 54 := by ring
    nlinarith

lemma tendsto_L_mul (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ => L ((k : ℝ) * t) / (Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (k : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_atTop : Tendsto (fun t : ℝ => Real.log (1 / t))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp hinv
  have h1 : Tendsto (fun t : ℝ => (1 / (k : ℝ)) * (1 - (Real.log (k : ℝ) + 1) / Real.log (1 / t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (k : ℝ))) := by
    have h0 := (tendsto_const_nhds (x := Real.log (k : ℝ) + 1)).div_atTop hlog_atTop
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa using hsub.const_mul (1 / (k : ℝ))
  have h2 : Tendsto (fun t : ℝ => (1 / (k : ℝ)) * (1 + (3 - Real.log (k : ℝ)) / Real.log (1 / t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (k : ℝ))) := by
    have h0 := (tendsto_const_nhds (x := 3 - Real.log (k : ℝ))).div_atTop hlog_atTop
    have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add h0
    simpa using hadd.const_mul (1 / (k : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * (k : ℝ) + 2) by positivity)] with t ht
    have ht0 : 0 < t := ht.1
    have hkt0 : 0 < (k : ℝ) * t := mul_pos hkpos ht0
    have hkt2 : (k : ℝ) * t ≤ 1 / 2 := by
      have : t < 1 / (2 * (k : ℝ) + 2) := ht.2
      have hpos : 0 < 2 * (k : ℝ) + 2 := by positivity
      rw [lt_div_iff₀ hpos] at this
      nlinarith
    have h1t : 1 < 1 / t := by
      rw [one_lt_div ht0]
      have : 1 / (2 * (k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith [ht.2]
    have hlogpos : 0 < Real.log (1 / t) := Real.log_pos h1t
    have hL := L_lower hkt0 hkt2
    have hlogeq : Real.log (1 / ((k : ℝ) * t)) = Real.log (1 / t) - Real.log (k : ℝ) := by
      rw [show 1 / ((k : ℝ) * t) = (1 / t) / (k : ℝ) by ring]
      exact Real.log_div (by positivity) hkpos.ne'
    rw [hlogeq] at hL
    have hdiv := div_le_div_of_nonneg_right hL (show 0 ≤ Real.log (1 / t) / t by positivity)
    convert hdiv using 1
    field_simp [hkpos.ne', ht0.ne', hlogpos.ne']
    ring
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * (k : ℝ) + 2) by positivity)] with t ht
    have ht0 : 0 < t := ht.1
    have hkt0 : 0 < (k : ℝ) * t := mul_pos hkpos ht0
    have hkt2 : (k : ℝ) * t ≤ 1 / 2 := by
      have : t < 1 / (2 * (k : ℝ) + 2) := ht.2
      have hpos : 0 < 2 * (k : ℝ) + 2 := by positivity
      rw [lt_div_iff₀ hpos] at this
      nlinarith
    have h1t : 1 < 1 / t := by
      rw [one_lt_div ht0]
      have : 1 / (2 * (k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith [ht.2]
    have hlogpos : 0 < Real.log (1 / t) := Real.log_pos h1t
    have hL := L_upper hkt0 hkt2
    have hlogeq : Real.log (1 / ((k : ℝ) * t)) = Real.log (1 / t) - Real.log (k : ℝ) := by
      rw [show 1 / ((k : ℝ) * t) = (1 / t) / (k : ℝ) by ring]
      exact Real.log_div (by positivity) hkpos.ne'
    rw [hlogeq] at hL
    have hdiv := div_le_div_of_nonneg_right hL (show 0 ≤ Real.log (1 / t) / t by positivity)
    convert hdiv using 1
    field_simp [hkpos.ne', ht0.ne', hlogpos.ne']
    ring

lemma tendsto_L1_mul (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ => L1 ((k : ℝ) * t) / (Real.log (1 / t) / t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (k : ℝ) ^ 2)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_atTop : Tendsto (fun t : ℝ => Real.log (1 / t))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp hinv
  have h1 : Tendsto (fun t : ℝ => (1 / (k : ℝ) ^ 2) * (1 - (Real.log (k : ℝ) + 1) / Real.log (1 / t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (k : ℝ) ^ 2)) := by
    have h0 := (tendsto_const_nhds (x := Real.log (k : ℝ) + 1)).div_atTop hlog_atTop
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hmul := hsub.const_mul (1 / (k : ℝ) ^ 2)
    simpa only [sub_zero, mul_one] using hmul
  have h2 : Tendsto (fun t : ℝ => (1 / (k : ℝ) ^ 2) * (1 + (15 - Real.log (k : ℝ)) / Real.log (1 / t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (k : ℝ) ^ 2)) := by
    have h0 := (tendsto_const_nhds (x := 15 - Real.log (k : ℝ))).div_atTop hlog_atTop
    have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have hmul := hadd.const_mul (1 / (k : ℝ) ^ 2)
    simpa only [add_zero, mul_one] using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * (k : ℝ) + 2) by positivity)] with t ht
    have ht0 : 0 < t := ht.1
    have hkt0 : 0 < (k : ℝ) * t := mul_pos hkpos ht0
    have hkt2 : (k : ℝ) * t ≤ 1 / 2 := by
      have : t < 1 / (2 * (k : ℝ) + 2) := ht.2
      have hpos : 0 < 2 * (k : ℝ) + 2 := by positivity
      rw [lt_div_iff₀ hpos] at this
      nlinarith
    have h1t : 1 < 1 / t := by
      rw [one_lt_div ht0]
      have : 1 / (2 * (k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith [ht.2]
    have hlogpos : 0 < Real.log (1 / t) := Real.log_pos h1t
    have hL := L1_lower hkt0 hkt2
    have hlogeq : Real.log (1 / ((k : ℝ) * t)) = Real.log (1 / t) - Real.log (k : ℝ) := by
      rw [show 1 / ((k : ℝ) * t) = (1 / t) / (k : ℝ) by ring]
      exact Real.log_div (by positivity) hkpos.ne'
    rw [hlogeq] at hL
    have hdiv := div_le_div_of_nonneg_right hL (show 0 ≤ Real.log (1 / t) / t ^ 2 by positivity)
    convert hdiv using 1
    field_simp [hkpos.ne', ht0.ne', hlogpos.ne']
    ring
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * (k : ℝ) + 2) by positivity)] with t ht
    have ht0 : 0 < t := ht.1
    have hkt0 : 0 < (k : ℝ) * t := mul_pos hkpos ht0
    have hkt2 : (k : ℝ) * t ≤ 1 / 2 := by
      have : t < 1 / (2 * (k : ℝ) + 2) := ht.2
      have hpos : 0 < 2 * (k : ℝ) + 2 := by positivity
      rw [lt_div_iff₀ hpos] at this
      nlinarith
    have h1t : 1 < 1 / t := by
      rw [one_lt_div ht0]
      have : 1 / (2 * (k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith [ht.2]
    have hlogpos : 0 < Real.log (1 / t) := Real.log_pos h1t
    have hL := L1_upper hkt0 hkt2
    have hlogeq : Real.log (1 / ((k : ℝ) * t)) = Real.log (1 / t) - Real.log (k : ℝ) := by
      rw [show 1 / ((k : ℝ) * t) = (1 / t) / (k : ℝ) by ring]
      exact Real.log_div (by positivity) hkpos.ne'
    rw [hlogeq] at hL
    have hdiv := div_le_div_of_nonneg_right hL (show 0 ≤ Real.log (1 / t) / t ^ 2 by positivity)
    convert hdiv using 1
    field_simp [hkpos.ne', ht0.ne', hlogpos.ne']
    ring

/-! ### Section 3: Asymptotics of `F(t)` and `G(t)` -/

/-- Log-generating function `F(t) = sum_{m >= 1} d(m) log ((1 + exp(-t m)) / (1 - exp(-t m)))`. -/
noncomputable def F (t : ℝ) : ℝ :=
  ∑' m : ℕ, (d (m + 1) : ℝ) *
    Real.log ((1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ))))

/-- Mean-value sum `G(t) = sum_{m >= 1} m d(m) (u/(1+u) + u/(1-u))` at `u = exp(-t m)`. -/
noncomputable def G (t : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
    (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
      Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))

lemma summable_F_outer {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ => (2 / ((2 * j + 1 : ℕ) : ℝ)) * L (((2 * j + 1 : ℕ) : ℝ) * t)) := by
  have hdom : Summable (fun j : ℕ =>
      ((max (Real.log (1 / t)) 0 + 3) / t) * ((2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_odd_inv_sq.mul_left _
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity))) (fun j => ?_) hdom
  have hkt : 0 < ((2 * j + 1 : ℕ) : ℝ) * t := by positivity
  have hL := L_upper_all hkt
  have hlog : max (Real.log (1 / (((2 * j + 1 : ℕ) : ℝ) * t))) 0 ≤ max (Real.log (1 / t)) 0 := by
    apply max_le_max_right
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hkt ht]
    have h1 : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * j)
    nlinarith
  have hL' : L (((2 * j + 1 : ℕ) : ℝ) * t) ≤
      (1 / (((2 * j + 1 : ℕ) : ℝ) * t)) * (max (Real.log (1 / t)) 0 + 3) := by
    have h0 : 0 ≤ 1 / (((2 * j + 1 : ℕ) : ℝ) * t) := by positivity
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hL' (show (0 : ℝ) ≤ 2 / ((2 * j + 1 : ℕ) : ℝ) by positivity)
  refine hmul.trans (le_of_eq ?_)
  ring

lemma summable_F_double {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ =>
      (2 / ((2 * p.1 + 1 : ℕ) : ℝ)) *
        ((d (p.2 + 1) : ℝ) * Real.exp (-(((2 * p.1 + 1 : ℕ) : ℝ) * t) * (p.2 + 1 : ℝ)))) := by
  rw [summable_prod_of_nonneg (fun p => by positivity)]
  constructor
  · intro j
    dsimp only
    exact (summable_L (by positivity)).mul_left _
  · refine (summable_F_outer ht).congr fun j => ?_
    dsimp only
    rw [tsum_mul_left]
    rfl

lemma summable_F {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => (d (m + 1) : ℝ) *
      Real.log ((1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ))))) := by
  have h1et : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]
  have hdom : Summable (fun m : ℕ =>
      (2 / (1 - Real.exp (-t))) * ((d (m + 1) : ℝ) * Real.exp (-t * (m + 1 : ℝ)))) :=
    (summable_L ht).mul_left _
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hdom
  · have hu : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1 : 1 ≤ (1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ))) := by
      rw [one_le_div (by linarith)]
      linarith [Real.exp_pos (-t * (m + 1 : ℝ))]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
  · set u : ℝ := Real.exp (-t * (m + 1 : ℝ))
    have hu0 : 0 < u := Real.exp_pos _
    have hu_le : u ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
    have h1u : 0 < 1 - u := by linarith
    have hlog : Real.log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1 + u by linarith) h1u)
      have heq : (1 + u) / (1 - u) - 1 = 2 * u / (1 - u) := by
        field_simp [h1u.ne']
        ring
      linarith
    have hdiv : 2 * u / (1 - u) ≤ (2 / (1 - Real.exp (-t))) * u := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) h1et (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hlog.trans hdiv) (Nat.cast_nonneg (d (m + 1)))
    linarith

lemma F_eq_tsum_L {t : ℝ} (ht : 0 < t) :
    F t = ∑' j : ℕ, (2 / ((2 * j + 1 : ℕ) : ℝ)) * L (((2 * j + 1 : ℕ) : ℝ) * t) := by
  have hcomm := Summable.tsum_comm
    (f := fun j m : ℕ => (2 / ((2 * j + 1 : ℕ) : ℝ)) *
      ((d (m + 1) : ℝ) * Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ))))
    (summable_F_double ht)
  have hlhs : (∑' j : ℕ, ∑' m : ℕ, (2 / ((2 * j + 1 : ℕ) : ℝ)) *
      ((d (m + 1) : ℝ) * Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) =
      ∑' j : ℕ, (2 / ((2 * j + 1 : ℕ) : ℝ)) * L (((2 * j + 1 : ℕ) : ℝ) * t) := by
    apply tsum_congr
    intro j
    rw [tsum_mul_left]
    rfl
  have hrhs : (∑' m : ℕ, ∑' j : ℕ, (2 / ((2 * j + 1 : ℕ) : ℝ)) *
      ((d (m + 1) : ℝ) * Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) = F t := by
    unfold F
    apply tsum_congr
    intro m
    have hu0 : 0 ≤ Real.exp (-t * (m + 1 : ℝ)) := (Real.exp_pos _).le
    have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hsum := (hasSum_log_ratio hu0 hu1).mul_left (d (m + 1) : ℝ)
    rw [← hsum.tsum_eq]
    apply tsum_congr
    intro j
    have hexp : Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)) =
        (Real.exp (-t * (m + 1 : ℝ))) ^ (2 * j + 1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    ring
  linarith

lemma summable_G_outer {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ => 2 * L1 (((2 * j + 1 : ℕ) : ℝ) * t)) := by
  have hdom : Summable (fun j : ℕ =>
      ((max (Real.log (1 / t)) 0 + 54) / t ^ 2) * ((2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_odd_inv_sq.mul_left _
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by norm_num) (tsum_nonneg (fun _ => by positivity))) (fun j => ?_) hdom
  have hkt : 0 < ((2 * j + 1 : ℕ) : ℝ) * t := by positivity
  have hL := L1_upper_all hkt
  have hlog : max (Real.log (1 / (((2 * j + 1 : ℕ) : ℝ) * t))) 0 ≤ max (Real.log (1 / t)) 0 := by
    apply max_le_max_right
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hkt ht]
    have h1 : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * j)
    nlinarith
  have hL' : L1 (((2 * j + 1 : ℕ) : ℝ) * t) ≤
      (1 / (((2 * j + 1 : ℕ) : ℝ) * t) ^ 2) * (max (Real.log (1 / t)) 0 + 54) := by
    have h0 : 0 ≤ 1 / (((2 * j + 1 : ℕ) : ℝ) * t) ^ 2 := by positivity
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hL' (by norm_num : (0 : ℝ) ≤ 2)
  refine hmul.trans (le_of_eq ?_)
  ring

lemma summable_G_double {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ =>
      2 * (((p.2 + 1 : ℝ) * (d (p.2 + 1) : ℝ)) *
        Real.exp (-(((2 * p.1 + 1 : ℕ) : ℝ) * t) * (p.2 + 1 : ℝ)))) := by
  rw [summable_prod_of_nonneg (fun p => by positivity)]
  constructor
  · intro j
    dsimp only
    exact (summable_L1 (by positivity)).mul_left _
  · refine (summable_G_outer ht).congr fun j => ?_
    dsimp only
    rw [tsum_mul_left]
    rfl

lemma summable_G {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
      (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
        Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))) := by
  have h1et : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]
  have hdom : Summable (fun m : ℕ =>
      (2 / (1 - Real.exp (-t))) *
        (((m + 1 : ℝ) * (d (m + 1) : ℝ)) * Real.exp (-t * (m + 1 : ℝ)))) :=
    (summable_L1 ht).mul_left _
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hdom
  · have hu : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact mul_nonneg (by positivity)
      (add_nonneg (by positivity) (div_nonneg (Real.exp_pos _).le (by linarith)))
  · set u : ℝ := Real.exp (-t * (m + 1 : ℝ))
    have hu0 : 0 < u := Real.exp_pos _
    have hu_le : u ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
    have h1u : 0 < 1 - u := by linarith
    have hdiv1 : u / (1 + u) ≤ u / (1 - Real.exp (-t)) :=
      div_le_div_of_nonneg_left hu0.le h1et (by linarith [Real.exp_pos (-t)])
    have hdiv2 : u / (1 - u) ≤ u / (1 - Real.exp (-t)) :=
      div_le_div_of_nonneg_left hu0.le h1et (by linarith)
    have hsum : u / (1 + u) + u / (1 - u) ≤ (2 / (1 - Real.exp (-t))) * u := by
      have : u / (1 - Real.exp (-t)) + u / (1 - Real.exp (-t)) = (2 / (1 - Real.exp (-t))) * u := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum
      (show (0 : ℝ) ≤ (m + 1 : ℝ) * (d (m + 1) : ℝ) by positivity)
    linarith

lemma G_eq_tsum_L1 {t : ℝ} (ht : 0 < t) :
    G t = ∑' j : ℕ, 2 * L1 (((2 * j + 1 : ℕ) : ℝ) * t) := by
  have hcomm := Summable.tsum_comm
    (f := fun j m : ℕ => 2 * (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
      Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ))))
    (summable_G_double ht)
  have hlhs : (∑' j : ℕ, ∑' m : ℕ, 2 * (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
      Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) =
      ∑' j : ℕ, 2 * L1 (((2 * j + 1 : ℕ) : ℝ) * t) := by
    apply tsum_congr
    intro j
    rw [tsum_mul_left]
    rfl
  have hrhs : (∑' m : ℕ, ∑' j : ℕ, 2 * (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
      Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) = G t := by
    unfold G
    apply tsum_congr
    intro m
    have hu0 : 0 ≤ Real.exp (-t * (m + 1 : ℝ)) := (Real.exp_pos _).le
    have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hsum := (hasSum_two_div_one_sub_sq hu0 hu1).mul_left ((m + 1 : ℝ) * (d (m + 1) : ℝ))
    rw [← hsum.tsum_eq]
    apply tsum_congr
    intro j
    have hexp : Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)) =
        (Real.exp (-t * (m + 1 : ℝ))) ^ (2 * j + 1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    ring
  linarith

lemma tendsto_F :
    Tendsto (fun t : ℝ => F t / (Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 4)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsum_tendsto : Tendsto (fun K : ℕ => ∑ j ∈ Finset.range K,
      (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) atTop (nhds (Real.pi ^ 2 / 4)) := by
    rw [← tsum_odd_inv_sq]
    exact summable_odd_inv_sq.hasSum.tendsto_sum_nat
  have hKev := Metric.tendsto_nhds.mp hsum_tendsto (ε / 4) (by linarith)
  rcases hKev.exists with ⟨K, hK⟩
  rw [Real.dist_eq] at hK
  set tail : ℝ := ∑' j : ℕ, (2 : ℝ) / ((2 * (j + K) + 1 : ℕ) : ℝ) ^ 2
  have htail_eq : tail = Real.pi ^ 2 / 4 -
      ∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
    have hsp := summable_odd_inv_sq.sum_add_tsum_nat_add K
    rw [tsum_odd_inv_sq] at hsp
    have : tail = ∑' j : ℕ, (2 : ℝ) / ((2 * (j + K) + 1 : ℕ) : ℝ) ^ 2 := rfl
    linarith
  have htail_lt : tail < ε / 4 := by
    have h1 := (abs_lt.mp hK).1
    linarith
  have htail_nn : 0 ≤ tail := tsum_nonneg (fun _ => by positivity)
  have hfin : Tendsto (fun t : ℝ =>
      ∑ j ∈ Finset.range K, (2 / ((2 * j + 1 : ℕ) : ℝ)) *
        (L (((2 * j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := tendsto_finsetSum (Finset.range K) fun j _ =>
      (tendsto_L_mul (2 * j + 1) (Nat.succ_pos _)).const_mul (2 / ((2 * j + 1 : ℕ) : ℝ))
    convert h using 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hlog_atTop : Tendsto (fun t : ℝ => Real.log (1 / t))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp hinv
  have hev_fin1 := hfin.eventually (Ioi_mem_nhds (show Real.pi ^ 2 / 4 - ε <
    ∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 by linarith [(abs_lt.mp hK).1]))
  have hev_fin2 := hfin.eventually (Iio_mem_nhds (show
    ∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 < Real.pi ^ 2 / 4 + ε / 4 by
      linarith [(abs_lt.mp hK).2]))
  have hev_log := hlog_atTop.eventually (eventually_ge_atTop (3 : ℝ))
  filter_upwards [hev_fin1, hev_fin2, hev_log,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht1 ht2 hlog3 ht
  have ht0 : 0 < t := ht.1
  have hlogpos : 0 < Real.log (1 / t) := by linarith
  have hden : 0 < Real.log (1 / t) / t := div_pos hlogpos ht0
  have hsL : Summable (fun j : ℕ =>
      (2 / ((2 * j + 1 : ℕ) : ℝ)) * L (((2 * j + 1 : ℕ) : ℝ) * t)) :=
    summable_F_outer ht0
  have hsplit := hsL.sum_add_tsum_nat_add K
  rw [← F_eq_tsum_L ht0] at hsplit
  have htail_tsum_nn : 0 ≤ ∑' j : ℕ, (2 / ((2 * (j + K) + 1 : ℕ) : ℝ)) *
      L (((2 * (j + K) + 1 : ℕ) : ℝ) * t) :=
    tsum_nonneg (fun j => mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity)))
  have hge : ∑ j ∈ Finset.range K, (2 / ((2 * j + 1 : ℕ) : ℝ)) *
      (L (((2 * j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)) ≤
      F t / (Real.log (1 / t) / t) := by
    have h1 : ∑ j ∈ Finset.range K, (2 / ((2 * j + 1 : ℕ) : ℝ)) *
        L (((2 * j + 1 : ℕ) : ℝ) * t) ≤ F t := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hden.le
    rw [Finset.sum_div] at h2
    simpa [mul_div_assoc] using h2
  have htail_le : (∑' j : ℕ, (2 / ((2 * (j + K) + 1 : ℕ) : ℝ)) *
      L (((2 * (j + K) + 1 : ℕ) : ℝ) * t)) ≤
      ((Real.log (1 / t) + 3) / t) * tail := by
    rw [← tsum_mul_left]
    have hdom : Summable (fun j : ℕ =>
        ((Real.log (1 / t) + 3) / t) * ((2 : ℝ) / ((2 * (j + K) + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_odd_inv_sq.comp_injective (add_left_injective K)).mul_left _
    have hs_shift : Summable (fun j : ℕ => (2 / ((2 * (j + K) + 1 : ℕ) : ℝ)) *
        L (((2 * (j + K) + 1 : ℕ) : ℝ) * t)) :=
      hsL.comp_injective (add_left_injective K)
    apply Summable.tsum_le_tsum _ hs_shift hdom
    intro j
    have hkt : 0 < ((2 * (j + K) + 1 : ℕ) : ℝ) * t := by positivity
    have hL := L_upper_all hkt
    have hlog_le : max (Real.log (1 / (((2 * (j + K) + 1 : ℕ) : ℝ) * t))) 0 ≤ Real.log (1 / t) := by
      apply max_le _ hlogpos.le
      apply Real.log_le_log (by positivity)
      rw [div_le_div_iff₀ hkt ht0]
      have h1 : (1 : ℝ) ≤ ((2 * (j + K) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      nlinarith
    have hL' : L (((2 * (j + K) + 1 : ℕ) : ℝ) * t) ≤
        (1 / (((2 * (j + K) + 1 : ℕ) : ℝ) * t)) * (Real.log (1 / t) + 3) := by
      have h0 : 0 ≤ 1 / (((2 * (j + K) + 1 : ℕ) : ℝ) * t) := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hL' (show (0 : ℝ) ≤ 2 / ((2 * (j + K) + 1 : ℕ) : ℝ) by positivity)
    refine hmul.trans (le_of_eq ?_)
    ring
  have hle : F t / (Real.log (1 / t) / t) ≤
      ∑ j ∈ Finset.range K, (2 / ((2 * j + 1 : ℕ) : ℝ)) *
        (L (((2 * j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)) + 2 * tail := by
    have h1 : F t ≤ ∑ j ∈ Finset.range K, (2 / ((2 * j + 1 : ℕ) : ℝ)) *
        L (((2 * j + 1 : ℕ) : ℝ) * t) + ((Real.log (1 / t) + 3) / t) * tail := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hden.le
    rw [add_div, Finset.sum_div] at h2
    have hratio : ((Real.log (1 / t) + 3) / t) * tail / (Real.log (1 / t) / t) ≤ 2 * tail := by
      have heq : ((Real.log (1 / t) + 3) / t) * tail / (Real.log (1 / t) / t) =
          (1 + 3 / Real.log (1 / t)) * tail := by
        field_simp [ht0.ne', hlogpos.ne']
      rw [heq]
      have h3 : 3 / Real.log (1 / t) ≤ 1 := by rw [div_le_one hlogpos]; linarith
      nlinarith
    have hsum_eq : ∑ j ∈ Finset.range K,
        (2 / ((2 * j + 1 : ℕ) : ℝ)) * L (((2 * j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t) =
        ∑ j ∈ Finset.range K,
        (2 / ((2 * j + 1 : ℕ) : ℝ)) * (L (((2 * j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma tendsto_G :
    Tendsto (fun t : ℝ => G t / (Real.log (1 / t) / t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 4)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsum_tendsto : Tendsto (fun K : ℕ => ∑ j ∈ Finset.range K,
      (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) atTop (nhds (Real.pi ^ 2 / 4)) := by
    rw [← tsum_odd_inv_sq]
    exact summable_odd_inv_sq.hasSum.tendsto_sum_nat
  have hKev := Metric.tendsto_nhds.mp hsum_tendsto (ε / 4) (by linarith)
  rcases hKev.exists with ⟨K, hK⟩
  rw [Real.dist_eq] at hK
  set tail : ℝ := ∑' j : ℕ, (2 : ℝ) / ((2 * (j + K) + 1 : ℕ) : ℝ) ^ 2
  have htail_eq : tail = Real.pi ^ 2 / 4 -
      ∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
    have hsp := summable_odd_inv_sq.sum_add_tsum_nat_add K
    rw [tsum_odd_inv_sq] at hsp
    have : tail = ∑' j : ℕ, (2 : ℝ) / ((2 * (j + K) + 1 : ℕ) : ℝ) ^ 2 := rfl
    linarith
  have htail_lt : tail < ε / 4 := by
    have h1 := (abs_lt.mp hK).1
    linarith
  have htail_nn : 0 ≤ tail := tsum_nonneg (fun _ => by positivity)
  have hfin : Tendsto (fun t : ℝ =>
      ∑ j ∈ Finset.range K, 2 * (L1 (((2 * j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := tendsto_finsetSum (Finset.range K) fun j _ =>
      (tendsto_L1_mul (2 * j + 1) (Nat.succ_pos _)).const_mul (2 : ℝ)
    convert h using 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hlog_atTop : Tendsto (fun t : ℝ => Real.log (1 / t))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp hinv
  have hev_fin1 := hfin.eventually (Ioi_mem_nhds (show Real.pi ^ 2 / 4 - ε <
    ∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 by linarith [(abs_lt.mp hK).1]))
  have hev_fin2 := hfin.eventually (Iio_mem_nhds (show
    ∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 < Real.pi ^ 2 / 4 + ε / 4 by
      linarith [(abs_lt.mp hK).2]))
  have hev_log := hlog_atTop.eventually (eventually_ge_atTop (54 : ℝ))
  filter_upwards [hev_fin1, hev_fin2, hev_log,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht1 ht2 hlog54 ht
  have ht0 : 0 < t := ht.1
  have hlogpos : 0 < Real.log (1 / t) := by linarith
  have hden : 0 < Real.log (1 / t) / t ^ 2 := div_pos hlogpos (sq_pos_of_pos ht0)
  have hsL : Summable (fun j : ℕ => 2 * L1 (((2 * j + 1 : ℕ) : ℝ) * t)) :=
    summable_G_outer ht0
  have hsplit := hsL.sum_add_tsum_nat_add K
  rw [← G_eq_tsum_L1 ht0] at hsplit
  have htail_tsum_nn : 0 ≤ ∑' j : ℕ, 2 * L1 (((2 * (j + K) + 1 : ℕ) : ℝ) * t) :=
    tsum_nonneg (fun j => mul_nonneg (by norm_num) (tsum_nonneg (fun _ => by positivity)))
  have hge : ∑ j ∈ Finset.range K,
      2 * (L1 (((2 * j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)) ≤
      G t / (Real.log (1 / t) / t ^ 2) := by
    have h1 : ∑ j ∈ Finset.range K, 2 * L1 (((2 * j + 1 : ℕ) : ℝ) * t) ≤ G t := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hden.le
    rw [Finset.sum_div] at h2
    simpa [mul_div_assoc] using h2
  have htail_le : (∑' j : ℕ, 2 * L1 (((2 * (j + K) + 1 : ℕ) : ℝ) * t)) ≤
      ((Real.log (1 / t) + 54) / t ^ 2) * tail := by
    rw [← tsum_mul_left]
    have hdom : Summable (fun j : ℕ =>
        ((Real.log (1 / t) + 54) / t ^ 2) * ((2 : ℝ) / ((2 * (j + K) + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_odd_inv_sq.comp_injective (add_left_injective K)).mul_left _
    have hs_shift : Summable (fun j : ℕ => 2 * L1 (((2 * (j + K) + 1 : ℕ) : ℝ) * t)) :=
      hsL.comp_injective (add_left_injective K)
    apply Summable.tsum_le_tsum _ hs_shift hdom
    intro j
    have hkt : 0 < ((2 * (j + K) + 1 : ℕ) : ℝ) * t := by positivity
    have hL := L1_upper_all hkt
    have hlog_le : max (Real.log (1 / (((2 * (j + K) + 1 : ℕ) : ℝ) * t))) 0 ≤ Real.log (1 / t) := by
      apply max_le _ hlogpos.le
      apply Real.log_le_log (by positivity)
      rw [div_le_div_iff₀ hkt ht0]
      have h1 : (1 : ℝ) ≤ ((2 * (j + K) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      nlinarith
    have hL' : L1 (((2 * (j + K) + 1 : ℕ) : ℝ) * t) ≤
        (1 / (((2 * (j + K) + 1 : ℕ) : ℝ) * t) ^ 2) * (Real.log (1 / t) + 54) := by
      have h0 : 0 ≤ 1 / (((2 * (j + K) + 1 : ℕ) : ℝ) * t) ^ 2 := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hL' (by norm_num : (0 : ℝ) ≤ 2)
    refine hmul.trans (le_of_eq ?_)
    ring
  have hle : G t / (Real.log (1 / t) / t ^ 2) ≤
      ∑ j ∈ Finset.range K,
        2 * (L1 (((2 * j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)) + 2 * tail := by
    have h1 : G t ≤ ∑ j ∈ Finset.range K, 2 * L1 (((2 * j + 1 : ℕ) : ℝ) * t) +
        ((Real.log (1 / t) + 54) / t ^ 2) * tail := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hden.le
    rw [add_div, Finset.sum_div] at h2
    have hratio : ((Real.log (1 / t) + 54) / t ^ 2) * tail / (Real.log (1 / t) / t ^ 2) ≤
        2 * tail := by
      have heq : ((Real.log (1 / t) + 54) / t ^ 2) * tail / (Real.log (1 / t) / t ^ 2) =
          (1 + 54 / Real.log (1 / t)) * tail := by
        field_simp [ht0.ne', hlogpos.ne']
      rw [heq]
      have h54 : 54 / Real.log (1 / t) ≤ 1 := by rw [div_le_one hlogpos]; linarith
      nlinarith
    have hsum_eq : ∑ j ∈ Finset.range K,
        2 * L1 (((2 * j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2) =
        ∑ j ∈ Finset.range K,
        2 * (L1 (((2 * j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma F_tail_le {t C : ℝ} (ht : 0 < t) (hC2 : 2 ≤ C) (M : ℕ) (hM : C - 1 ≤ t * (M : ℝ)) :
    F t - ∑ m ∈ Finset.range M, (d (m + 1) : ℝ) *
        Real.log ((1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤
      3 * Real.exp (-(C - 1) / 2) * L (t / 2) := by
  have hsplit := (summable_F ht).sum_add_tsum_nat_add M
  have hdiff : F t - ∑ m ∈ Finset.range M, (d (m + 1) : ℝ) *
        Real.log ((1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ)))) =
      ∑' m : ℕ, (d ((m + M) + 1) : ℝ) *
        Real.log ((1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))) /
          (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)))) := by
    unfold F
    linarith [hsplit]
  rw [hdiff]
  have hsF_shift : Summable (fun m : ℕ => (d ((m + M) + 1) : ℝ) *
      Real.log ((1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))) /
        (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) :=
    (summable_F ht).comp_injective (add_left_injective M)
  have hdom : Summable (fun m : ℕ =>
      (3 * Real.exp (-(C - 1) / 2)) *
        ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)))) :=
    ((summable_L (by linarith)).comp_injective (add_left_injective M)).mul_left _
  have h1 : (∑' m : ℕ, (d ((m + M) + 1) : ℝ) *
        Real.log ((1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))) /
          (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) ≤
      ∑' m : ℕ, (3 * Real.exp (-(C - 1) / 2)) *
        ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := by
    apply Summable.tsum_le_tsum _ hsF_shift hdom
    intro m
    set u : ℝ := Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))
    have htm : 1 ≤ t * ((m + M : ℕ) + 1 : ℝ) := by
      have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    have hu_le : u ≤ 1 / 2 := by
      have he : 2 ≤ Real.exp (t * ((m + M : ℕ) + 1 : ℝ)) := by
        linarith [Real.add_one_le_exp (t * ((m + M : ℕ) + 1 : ℝ))]
      have : u = (Real.exp (t * ((m + M : ℕ) + 1 : ℝ)))⁻¹ := by
        simp only [u]; rw [← Real.exp_neg]; congr 1; ring
      rw [this, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
      simpa [Nat.cast_add] using he
    have hu_pos : 0 < u := Real.exp_pos _
    have hlog : Real.log ((1 + u) / (1 - u)) ≤ 3 * u := by
      have hlog1 : Real.log (1 + u) ≤ u := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)]
      have hlog2 : -Real.log (1 - u) ≤ 2 * u := by
        have : -Real.log (1 - u) = Real.log ((1 - u)⁻¹) := (Real.log_inv (1 - u)).symm
        rw [this]
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - u by linarith))
        have hsub : (1 - u)⁻¹ - 1 = u / (1 - u) := by
          field_simp [show 1 - u ≠ 0 by linarith]
          ring
        have h4 : u / (1 - u) ≤ 2 * u := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      rw [Real.log_div (by linarith) (by linarith)]
      linarith
    have hexp : u ≤ Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := by
      simp only [u]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left
      (hlog.trans (show 3 * u ≤ 3 * (Real.exp (-(C - 1) / 2) *
        Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) by linarith))
      (Nat.cast_nonneg (d ((m + M) + 1)))
    linarith
  have htail : (∑' m : ℕ, (d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) ≤
      L (t / 2) := by
    have hsp := (summable_L (show 0 < t / 2 by linarith)).sum_add_tsum_nat_add M
    have hnn : 0 ≤ ∑ m ∈ Finset.range M, (d (m + 1) : ℝ) * Real.exp (-(t / 2) * (m + 1 : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    unfold L
    linarith
  calc _ ≤ ∑' m : ℕ, (3 * Real.exp (-(C - 1) / 2)) *
          ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := h1
    _ = (3 * Real.exp (-(C - 1) / 2)) *
          ∑' m : ℕ, (d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) :=
        tsum_mul_left
    _ ≤ (3 * Real.exp (-(C - 1) / 2)) * L (t / 2) :=
        mul_le_mul_of_nonneg_left htail (by positivity)

lemma G_tail_le {t C : ℝ} (ht : 0 < t) (hC2 : 2 ≤ C) (M : ℕ) (hM : C - 1 ≤ t * (M : ℝ)) :
    G t - ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
          Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤
      3 * Real.exp (-(C - 1) / 2) * L1 (t / 2) := by
  have hsplit := (summable_G ht).sum_add_tsum_nat_add M
  have hdiff : G t - ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
          Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) =
      ∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))) +
          Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)))) := by
    unfold G
    linarith [hsplit]
  rw [hdiff]
  have hsG_shift : Summable (fun m : ℕ =>
      (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))) +
          Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) :=
    (summable_G ht).comp_injective (add_left_injective M)
  have hdom : Summable (fun m : ℕ =>
      (3 * Real.exp (-(C - 1) / 2)) *
        ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
          Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)))) :=
    ((summable_L1 (by linarith)).comp_injective (add_left_injective M)).mul_left _
  have h1 : (∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))) +
          Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) ≤
      ∑' m : ℕ, (3 * Real.exp (-(C - 1) / 2)) *
        ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
          Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := by
    apply Summable.tsum_le_tsum _ hsG_shift hdom
    intro m
    set u : ℝ := Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))
    have htm : 1 ≤ t * ((m + M : ℕ) + 1 : ℝ) := by
      have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    have hu_le : u ≤ 1 / 2 := by
      have he : 2 ≤ Real.exp (t * ((m + M : ℕ) + 1 : ℝ)) := by
        linarith [Real.add_one_le_exp (t * ((m + M : ℕ) + 1 : ℝ))]
      have : u = (Real.exp (t * ((m + M : ℕ) + 1 : ℝ)))⁻¹ := by
        simp only [u]; rw [← Real.exp_neg]; congr 1; ring
      rw [this, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
      simpa [Nat.cast_add] using he
    have hu_pos : 0 < u := Real.exp_pos _
    have hdiv1 : u / (1 + u) ≤ u := div_le_self hu_pos.le (by linarith)
    have hdiv2 : u / (1 - u) ≤ 2 * u := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hexp : u ≤ Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := by
      simp only [u]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left (show u / (1 + u) + u / (1 - u) ≤
        3 * (Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) by linarith)
      (show (0 : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ) by positivity)
    linarith
  have htail : (∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) ≤ L1 (t / 2) := by
    have hsp := (summable_L1 (show 0 < t / 2 by linarith)).sum_add_tsum_nat_add M
    have hnn : 0 ≤ ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        Real.exp (-(t / 2) * (m + 1 : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    unfold L1
    linarith
  calc _ ≤ ∑' m : ℕ, (3 * Real.exp (-(C - 1) / 2)) *
          ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
            Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := h1
    _ = (3 * Real.exp (-(C - 1) / 2)) *
          ∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
            Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := tsum_mul_left
    _ ≤ (3 * Real.exp (-(C - 1) / 2)) * L1 (t / 2) :=
        mul_le_mul_of_nonneg_left htail (by positivity)

/-! ### Section 4: Bridging truncated lists to `PowerSeries ℕ`, upper and lower bounds -/

/-- Evaluation of a truncated coefficient list at `x`. -/
def evalT (n : ℕ) (f : List ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (f.getD m 0 : ℝ) * x ^ m

lemma evalT_nonneg (n : ℕ) (f : List ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evalT n f x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

lemma getD_mul_pow_le_evalT (n : ℕ) (f : List ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (f.getD n 0 : ℝ) * x ^ n ≤ evalT n f x :=
  Finset.single_le_sum (f := fun m => (f.getD m 0 : ℝ) * x ^ m)
    (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _))
    (Finset.mem_range.mpr (Nat.lt_succ_self n))

lemma getD_oneT (n m : ℕ) (hm : m ≤ n) :
    (oneT n).getD m 0 = if m = 0 then 1 else 0 := by
  unfold oneT
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hm)]
  rfl

lemma getD_mulT (n : ℕ) (f g : List ℕ) (m : ℕ) (hm : m ≤ n) :
    (mulT n f g).getD m 0 = ∑ i ∈ Finset.range (m + 1), f.getD i 0 * g.getD (m - i) 0 := by
  unfold mulT
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hm)]
  rfl

lemma getD_factor (n k m : ℕ) (hm : m ≤ n) :
    (factor n k).getD m 0 = if m = 0 then 1 else if k ∣ m then 2 else 0 := by
  unfold factor
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hm)]
  rfl

lemma evalT_oneT (n : ℕ) (x : ℝ) : evalT n (oneT n) x = 1 := by
  unfold evalT
  rw [Finset.sum_eq_single 0]
  · rw [getD_oneT n 0 (Nat.zero_le n)]
    simp
  · intro m hm h0
    rw [getD_oneT n m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), if_neg h0]
    simp
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

lemma evalT_mulT_le (n : ℕ) (f g : List ℕ) {x : ℝ} (hx : 0 ≤ x) :
    evalT n (mulT n f g) x ≤ evalT n f x * evalT n g x := by
  unfold evalT
  have hlhs : ∑ m ∈ Finset.range (n + 1), ((mulT n f g).getD m 0 : ℝ) * x ^ m =
      ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1),
        ((f.getD i 0 : ℝ) * x ^ i) * ((g.getD (m - i) 0 : ℝ) * x ^ (m - i)) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [getD_mulT n f g m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_mul, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le him]
  rw [hlhs, Finset.sum_mul_sum]
  have hsub : ((Finset.range (n + 1)).sigma (fun m => Finset.range (m + 1))).image
      (fun p => (p.2, p.1 - p.2)) ⊆ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨m, i⟩, hmi, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hmi
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun p : (m : ℕ) × ℕ => (p.2, p.1 - p.2))
      ↑((Finset.range (n + 1)).sigma (fun m => Finset.range (m + 1))) := by
    intro ⟨m1, i1⟩ h1 ⟨m2, i2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h1 h2
    simp only [Prod.mk.injEq] at heq
    have hm : m1 = m2 := by omega
    subst hm
    exact Sigma.ext rfl (heq_of_eq heq.1)
  calc ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1),
          ((f.getD i 0 : ℝ) * x ^ i) * ((g.getD (m - i) 0 : ℝ) * x ^ (m - i))
      = ∑ p ∈ (Finset.range (n + 1)).sigma (fun m => Finset.range (m + 1)),
          ((f.getD p.2 0 : ℝ) * x ^ p.2) * ((g.getD (p.1 - p.2) 0 : ℝ) * x ^ (p.1 - p.2)) := by
        rw [Finset.sum_sigma]
    _ = ∑ q ∈ ((Finset.range (n + 1)).sigma (fun m => Finset.range (m + 1))).image
            (fun p => (p.2, p.1 - p.2)),
          ((f.getD q.1 0 : ℝ) * x ^ q.1) * ((g.getD q.2 0 : ℝ) * x ^ q.2) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ q ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
          ((f.getD q.1 0 : ℝ) * x ^ q.1) * ((g.getD q.2 0 : ℝ) * x ^ q.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((f.getD i 0 : ℝ) * x ^ i) * ((g.getD j 0 : ℝ) * x ^ j) := by
        rw [Finset.sum_product]

lemma evalT_powT_le (n : ℕ) (f : List ℕ) (e : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    evalT n (powT n f e) x ≤ (evalT n f x) ^ e := by
  induction e with
  | zero =>
    simp [powT, evalT_oneT]
  | succ e ih =>
    unfold powT at ih ⊢
    rw [Function.iterate_succ_apply', pow_succ']
    exact (evalT_mulT_le n f _ hx).trans
      (mul_le_mul_of_nonneg_left ih (evalT_nonneg n f hx))

lemma evalT_factor_le (n k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    evalT n (factor n k) x ≤ (1 + x ^ k) / (1 - x ^ k) := by
  have hxk0 : 0 ≤ x ^ k := pow_nonneg hx0 k
  have hxk1 : x ^ k < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  have h1xk : 0 < 1 - x ^ k := by linarith
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ((factor n k).getD m 0 : ℝ) * x ^ m =
        if m = 0 then 1 else if k ∣ m then 2 * x ^ m else 0 := by
    intro m hm
    rw [getD_factor n k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    split_ifs with h1 h2 <;> simp [h1]
  unfold evalT
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.succ_ne_zero]
  have hfilter : ∑ m ∈ Finset.range n, (if k ∣ (m + 1) then 2 * x ^ (m + 1) else 0) ≤
      ∑ j ∈ Finset.range n, 2 * (x ^ k) ^ (j + 1) := by
    rw [← Finset.sum_filter]
    have hsub : (Finset.filter (fun m => k ∣ m + 1) (Finset.range n)).image
        (fun m => (m + 1) / k - 1) ⊆ Finset.range n := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hm
      rw [Finset.mem_range]
      have hdiv : (m + 1) / k ≤ m + 1 := Nat.div_le_self _ _
      rcases hm.2 with ⟨q, hq⟩
      have hq0 : 0 < q := by
        by_contra h
        simp only [not_lt, Nat.le_zero] at h
        rw [h, mul_zero] at hq
        omega
      have hqeq : (m + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left _ hk]
      omega
    have hinj : Set.InjOn (fun m => (m + 1) / k - 1)
        ↑(Finset.filter (fun m => k ∣ m + 1) (Finset.range n)) := by
      intro m1 h1 m2 h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
      rcases h1.2 with ⟨q1, hq1⟩
      rcases h2.2 with ⟨q2, hq2⟩
      have hq10 : 0 < q1 := by
        by_contra h; simp only [not_lt, Nat.le_zero] at h; rw [h, mul_zero] at hq1; omega
      have hq20 : 0 < q2 := by
        by_contra h; simp only [not_lt, Nat.le_zero] at h; rw [h, mul_zero] at hq2; omega
      have he1 : (m1 + 1) / k = q1 := by rw [hq1, Nat.mul_div_cancel_left _ hk]
      have he2 : (m2 + 1) / k = q2 := by rw [hq2, Nat.mul_div_cancel_left _ hk]
      dsimp only at heq
      rw [he1, he2] at heq
      have hqeq : q1 = q2 := by omega
      rw [hqeq] at hq1
      omega
    have hrewrite : ∑ m ∈ Finset.filter (fun m => k ∣ m + 1) (Finset.range n), 2 * x ^ (m + 1) =
        ∑ m ∈ Finset.filter (fun m => k ∣ m + 1) (Finset.range n),
          2 * (x ^ k) ^ ((m + 1) / k - 1 + 1) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_filter] at hm
      rcases hm.2 with ⟨q, hq⟩
      have hq0 : 0 < q := by
        by_contra h; simp only [not_lt, Nat.le_zero] at h; rw [h, mul_zero] at hq; omega
      have hdiv : (m + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left _ hk]
      rw [hdiv, show q - 1 + 1 = q by omega, ← pow_mul, ← hq]
    rw [hrewrite, ← Finset.sum_image (f := fun j => 2 * (x ^ k) ^ (j + 1)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hgeom : ∑ j ∈ Finset.range n, 2 * (x ^ k) ^ (j + 1) ≤ 2 * x ^ k / (1 - x ^ k) := by
    have h1 : ∑ j ∈ Finset.range n, 2 * (x ^ k) ^ (j + 1) =
        (2 * x ^ k) * ∑ j ∈ Finset.range n, (x ^ k) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ']
      ring
    rw [h1]
    have h2 : ∑ j ∈ Finset.range n, (x ^ k) ^ j ≤ 1 / (1 - x ^ k) := by
      have hg := geom_sum_mul (x ^ k) n
      rw [le_div_iff₀ h1xk]
      have hnn : 0 ≤ (x ^ k) ^ n := pow_nonneg hxk0 n
      linarith
    calc (2 * x ^ k) * ∑ j ∈ Finset.range n, (x ^ k) ^ j
        ≤ (2 * x ^ k) * (1 / (1 - x ^ k)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * x ^ k / (1 - x ^ k) := by ring
  have hsum : 1 + 2 * x ^ k / (1 - x ^ k) = (1 + x ^ k) / (1 - x ^ k) := by
    field_simp [h1xk.ne']
    ring
  linarith

lemma evalT_foldl_le (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∀ (l : List ℕ) (acc : List ℕ),
      evalT n (l.foldl (fun acc k => mulT n acc (powT n (factor n (k + 1)) (d (k + 1)))) acc) x ≤
        evalT n acc x * (l.map (fun k => ((1 + x ^ (k + 1)) / (1 - x ^ (k + 1))) ^ d (k + 1))).prod := by
  intro l
  induction l with
  | nil =>
    intro acc
    simp
  | cons k ks ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have h1 := ih (mulT n acc (powT n (factor n (k + 1)) (d (k + 1))))
    have h2 : evalT n (mulT n acc (powT n (factor n (k + 1)) (d (k + 1)))) x ≤
        evalT n acc x * ((1 + x ^ (k + 1)) / (1 - x ^ (k + 1))) ^ d (k + 1) := by
      calc evalT n (mulT n acc (powT n (factor n (k + 1)) (d (k + 1)))) x
          ≤ evalT n acc x * evalT n (powT n (factor n (k + 1)) (d (k + 1))) x :=
            evalT_mulT_le n _ _ hx0
        _ ≤ evalT n acc x * (evalT n (factor n (k + 1)) x) ^ d (k + 1) :=
            mul_le_mul_of_nonneg_left (evalT_powT_le n _ _ hx0) (evalT_nonneg n acc hx0)
        _ ≤ evalT n acc x * ((1 + x ^ (k + 1)) / (1 - x ^ (k + 1))) ^ d (k + 1) := by
            apply mul_le_mul_of_nonneg_left _ (evalT_nonneg n acc hx0)
            exact pow_le_pow_left₀ (evalT_nonneg n _ hx0)
              (evalT_factor_le n (k + 1) (Nat.succ_pos k) hx0 hx1) _
    have hprod_nn : 0 ≤ (ks.map (fun j => ((1 + x ^ (j + 1)) / (1 - x ^ (j + 1))) ^ d (j + 1))).prod := by
      apply List.prod_nonneg
      intro y hy
      rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
      have hxj : x ^ (j + 1) < 1 := pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero j)
      exact pow_nonneg (div_nonneg (by positivity) (by linarith)) _
    calc evalT n (ks.foldl _ (mulT n acc _)) x
        ≤ evalT n (mulT n acc _) x * _ := h1
      _ ≤ (evalT n acc x * ((1 + x ^ (k + 1)) / (1 - x ^ (k + 1))) ^ d (k + 1)) * _ :=
          mul_le_mul_of_nonneg_right h2 hprod_nn
      _ = evalT n acc x * (((1 + x ^ (k + 1)) / (1 - x ^ (k + 1))) ^ d (k + 1) * _) := by ring

lemma list_prod_range_eq_finset_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      Finset.prod_range_succ, ih]

lemma log_a_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (a n : ℝ) ≤ t * (n : ℝ) + F t := by
  by_cases ha : a n = 0
  · rw [ha, Nat.cast_zero, Real.log_zero]
    have hF : 0 ≤ F t := tsum_nonneg fun m => by
      have hu : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have h1 : 1 ≤ (1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ))) := by
        rw [one_le_div (by linarith)]
        linarith [Real.exp_pos (-t * (m + 1 : ℝ))]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
    positivity
  · have hapos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    set x : ℝ := Real.exp (-t)
    have hx0 : 0 < x := Real.exp_pos _
    have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have heval : (a n : ℝ) * x ^ n ≤
        ∏ k ∈ Finset.range n,
          ((1 + Real.exp (-t * (k + 1 : ℝ))) / (1 - Real.exp (-t * (k + 1 : ℝ)))) ^ d (k + 1) := by
      have h1 : (a n : ℝ) * x ^ n ≤ evalT n (prodT n) x := getD_mul_pow_le_evalT n (prodT n) hx0.le
      have h2 := evalT_foldl_le n hx0.le hx1 (List.range n) (oneT n)
      rw [evalT_oneT, one_mul] at h2
      have hprod_eq : ((List.range n).map
          (fun k => ((1 + x ^ (k + 1)) / (1 - x ^ (k + 1))) ^ d (k + 1))).prod =
          ∏ k ∈ Finset.range n,
            ((1 + Real.exp (-t * (k + 1 : ℝ))) / (1 - Real.exp (-t * (k + 1 : ℝ)))) ^ d (k + 1) := by
        rw [list_prod_range_eq_finset_prod]
        apply Finset.prod_congr rfl
        intro k _
        have hxk : x ^ (k + 1) = Real.exp (-t * (k + 1 : ℝ)) := by
          simp only [x]
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hxk]
      rw [hprod_eq] at h2
      exact h1.trans h2
    have hlog := Real.log_le_log (mul_pos hapos (pow_pos hx0 n)) heval
    rw [Real.log_mul hapos.ne' (pow_pos hx0 n).ne', Real.log_pow, Real.log_exp] at hlog
    rw [Real.log_prod (fun k _ => by
      have hu : Real.exp (-t * (k + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact pow_ne_zero _ (div_pos (by positivity) (by linarith)).ne')] at hlog
    simp_rw [Real.log_pow] at hlog
    have hsum_le : (∑ k ∈ Finset.range n, (d (k + 1) : ℝ) *
        Real.log ((1 + Real.exp (-t * (k + 1 : ℝ))) / (1 - Real.exp (-t * (k + 1 : ℝ))))) ≤ F t := by
      unfold F
      apply Summable.sum_le_tsum (Finset.range n) _ (summable_F ht)
      intro k _
      have hu : Real.exp (-t * (k + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have h1 : 1 ≤ (1 + Real.exp (-t * (k + 1 : ℝ))) / (1 - Real.exp (-t * (k + 1 : ℝ))) := by
        rw [one_le_div (by linarith)]
        linarith [Real.exp_pos (-t * (k + 1 : ℝ))]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
    linarith

/-! #### PowerSeries bridge and mode bounds for the lower bound -/

/-- Geometric formal power series `sum_{j >= 0} X^(k j)`. -/
noncomputable def geomPS (k : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun m => if k ∣ m then 1 else 0

/-- Factor formal power series `(1 + X^k) * geomPS k`. -/
noncomputable def facPS (k : ℕ) : PowerSeries ℕ :=
  ((1 : PowerSeries ℕ) + PowerSeries.X ^ k) * geomPS k

lemma coeff_geomPS (k m : ℕ) :
    PowerSeries.coeff m (geomPS k) = if k ∣ m then 1 else 0 := by
  simp [geomPS]

lemma coeff_facPS (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    PowerSeries.coeff m (facPS k) = if m = 0 then 1 else if k ∣ m then 2 else 0 := by
  unfold facPS
  rw [add_mul, one_mul, map_add, coeff_geomPS]
  have hX : PowerSeries.coeff m (PowerSeries.X ^ k * geomPS k) =
      if k ≤ m then if k ∣ (m - k) then 1 else 0 else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases h : k ≤ m
    · simp only [h, ↓reduceIte, coeff_geomPS]
    · simp [h]
  rw [hX]
  by_cases hm0 : m = 0
  · subst hm0
    have hnot : ¬ k ≤ 0 := by omega
    simp [hnot]
  · simp only [hm0, ↓reduceIte]
    by_cases hdvd : k ∣ m
    · have hkm : k ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
      have hdvd' : k ∣ (m - k) := Nat.dvd_sub_self_right.mpr (Or.inl hdvd)
      simp [hdvd, hkm, hdvd']
    · by_cases hkm : k ≤ m
      · have hndvd' : ¬ k ∣ (m - k) := fun h => hdvd (by
          have := Nat.dvd_add h (dvd_refl k)
          rwa [Nat.sub_add_cancel hkm] at this)
        simp [hdvd, hkm, hndvd']
      · simp [hdvd, hkm]

lemma getD_mulT_eq_coeff (n : ℕ) (f g : List ℕ) (F G : PowerSeries ℕ)
    (hf : ∀ m ≤ n, f.getD m 0 = PowerSeries.coeff m F)
    (hg : ∀ m ≤ n, g.getD m 0 = PowerSeries.coeff m G) :
    ∀ m ≤ n, (mulT n f g).getD m 0 = PowerSeries.coeff m (F * G) := by
  intro m hm
  rw [getD_mulT n f g m hm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G)]
  apply Finset.sum_congr rfl
  intro i hi
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i (him.trans hm), hg (m - i) ((Nat.sub_le m i).trans hm)]

lemma getD_powT_eq_coeff (n : ℕ) (f : List ℕ) (F : PowerSeries ℕ) (e : ℕ)
    (hf : ∀ m ≤ n, f.getD m 0 = PowerSeries.coeff m F) :
    ∀ m ≤ n, (powT n f e).getD m 0 = PowerSeries.coeff m (F ^ e) := by
  induction e with
  | zero =>
    intro m hm
    simp only [powT, Function.iterate_zero, id_eq, pow_zero, PowerSeries.coeff_one]
    rw [getD_oneT n m hm]
  | succ e ih =>
    unfold powT at ih ⊢
    rw [Function.iterate_succ_apply', pow_succ']
    exact getD_mulT_eq_coeff n f _ F (F ^ e) hf ih

lemma getD_foldl_eq_coeff (n : ℕ) :
    ∀ (l : List ℕ) (acc : List ℕ) (Acc : PowerSeries ℕ),
      (∀ m ≤ n, acc.getD m 0 = PowerSeries.coeff m Acc) →
      ∀ m ≤ n,
        (l.foldl (fun acc k => mulT n acc (powT n (factor n (k + 1)) (d (k + 1)))) acc).getD m 0 =
        PowerSeries.coeff m (Acc * (l.map (fun k => facPS (k + 1) ^ d (k + 1))).prod) := by
  intro l
  induction l with
  | nil =>
    intro acc Acc hacc m hm
    simpa using hacc m hm
  | cons k ks ih =>
    intro acc Acc hacc m hm
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    apply ih (mulT n acc (powT n (factor n (k + 1)) (d (k + 1)))) (Acc * facPS (k + 1) ^ d (k + 1))
    · refine getD_mulT_eq_coeff n acc _ Acc _ hacc ?_
      refine getD_powT_eq_coeff n (factor n (k + 1)) (facPS (k + 1)) (d (k + 1)) ?_
      intro j hj
      rw [getD_factor n (k + 1) j hj, coeff_facPS (k + 1) (Nat.succ_pos k) j]
    · exact hm

lemma a_eq_coeff_prod (n : ℕ) :
    a n = PowerSeries.coeff n (∏ k ∈ Finset.range n, facPS (k + 1) ^ d (k + 1)) := by
  unfold a prodT
  have h := getD_foldl_eq_coeff n (List.range n) (oneT n) 1
    (fun m hm => by rw [getD_oneT n m hm, PowerSeries.coeff_one]) n le_rfl
  rw [one_mul, list_prod_range_eq_finset_prod] at h
  exact h

lemma coeff_mul_ge_ps (P Q : PowerSeries ℕ) (i j : ℕ) :
    PowerSeries.coeff i P * PowerSeries.coeff j Q ≤ PowerSeries.coeff (i + j) (P * Q) := by
  rw [PowerSeries.coeff_mul]
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by simp
  exact Finset.single_le_sum (f := fun x => PowerSeries.coeff x.1 P * PowerSeries.coeff x.2 Q)
    (fun _ _ => Nat.zero_le _) hmem

lemma coeff_finset_prod_ge_ps {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℕ) (c : ι → ℕ) :
    (∏ i ∈ s, PowerSeries.coeff (c i) (f i)) ≤ PowerSeries.coeff (∑ i ∈ s, c i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans
      (coeff_mul_ge_ps (f a) (∏ i ∈ s, f i) (c a) (∑ i ∈ s, c i))

lemma coeff_one_add_X_pow_ge_ps (k D j : ℕ) (hj : j ≤ D) :
    Nat.choose D j ≤ PowerSeries.coeff (k * j) (((1 : PowerSeries ℕ) + PowerSeries.X ^ k) ^ D) := by
  rw [add_comm, add_pow, map_sum]
  have hmem : j ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have h := Finset.single_le_sum
    (f := fun i => PowerSeries.coeff (k * j)
      ((PowerSeries.X ^ k) ^ i * (1 : PowerSeries ℕ) ^ (D - i) * (Nat.choose D i : PowerSeries ℕ)))
    (fun _ _ => Nat.zero_le _) hmem
  refine le_trans (le_of_eq ?_) h
  rw [one_pow, mul_one, ← pow_mul, ← map_natCast PowerSeries.C,
    mul_comm (PowerSeries.X ^ (k * j)), PowerSeries.coeff_C_mul_X_pow]
  simp

lemma sum_choose_hockey (D v : ℕ) :
    ∑ j ∈ Finset.range (v + 1), Nat.choose (j + D) j = Nat.choose (v + D + 1) v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (v + D + 1) v
    have h1 : v + D + 1 + 1 = v + 1 + D + 1 := by omega
    have h2 : v + 1 + D = v + D + 1 := by omega
    rw [h1, h2] at *
    linarith

lemma coeff_geomPS_pow_ge (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) (v : ℕ) :
    Nat.choose (v + D - 1) v ≤ PowerSeries.coeff (k * v) (geomPS k ^ D) := by
  induction D, hD using Nat.le_induction generalizing v with
  | base =>
    simp [coeff_geomPS]
  | succ D hD ih =>
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (geomPS k ^ D) * PowerSeries.coeff j (geomPS k))]
    have hsub : (Finset.range (v + 1)).image (fun j => k * j) ⊆ Finset.range (k * v + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢
      have : k * j ≤ k * v := Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp hj)
      omega
    have hinj : Set.InjOn (fun j => k * j) ↑(Finset.range (v + 1)) := by
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hk h
    have hge : ∑ j ∈ Finset.range (v + 1),
        PowerSeries.coeff (k * j) (geomPS k ^ D) * PowerSeries.coeff (k * v - k * j) (geomPS k) ≤
        ∑ i ∈ Finset.range (k * v + 1),
          PowerSeries.coeff i (geomPS k ^ D) * PowerSeries.coeff (k * v - i) (geomPS k) := by
      rw [← Finset.sum_image
        (f := fun i => PowerSeries.coeff i (geomPS k ^ D) * PowerSeries.coeff (k * v - i) (geomPS k)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hsum : ∑ j ∈ Finset.range (v + 1), Nat.choose (j + D - 1) j ≤
        ∑ j ∈ Finset.range (v + 1),
          PowerSeries.coeff (k * j) (geomPS k ^ D) * PowerSeries.coeff (k * v - k * j) (geomPS k) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjv : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdvd : k ∣ (k * v - k * j) := by
        rw [← Nat.mul_sub_left_distrib]
        exact dvd_mul_right k (v - j)
      rw [coeff_geomPS, if_pos hdvd, mul_one]
      exact ih j
    have hhk : ∑ j ∈ Finset.range (v + 1), Nat.choose (j + D - 1) j = Nat.choose (v + (D + 1) - 1) v := by
      have h1 : ∀ j, j + D - 1 = j + (D - 1) := fun j => by omega
      simp_rw [h1]
      rw [sum_choose_hockey (D - 1) v]
      congr 1
      omega
    exact (le_of_eq hhk.symm).trans (hsum.trans hge)

lemma prod_choose_le_a (n M : ℕ) (u v : ℕ → ℕ)
    (hMn : M ≤ n) (hM1 : 1 ≤ M)
    (hu : ∀ m ∈ Finset.Ico 1 M, u m ≤ d (m + 1))
    (hS : ∑ m ∈ Finset.Ico 1 M, (m + 1) * (u m + v m) ≤ n) :
    (∏ m ∈ Finset.Ico 1 M,
      (Nat.choose (d (m + 1)) (u m) * Nat.choose (v m + d (m + 1) - 1) (v m))) ≤ a n := by
  set S : ℕ := ∑ m ∈ Finset.Ico 1 M, (m + 1) * (u m + v m)
  let c : ℕ → ℕ := fun m =>
    if m = 0 then n - S
    else if m < M then (m + 1) * (u m + v m)
    else 0
  let f : ℕ → PowerSeries ℕ := fun m => facPS (m + 1) ^ d (m + 1)
  have hsum : ∑ m ∈ Finset.range n, c m = n := by
    have h0mem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hsplit1 : Finset.range n = insert 0 ((Finset.range n).erase 0) :=
      (Finset.insert_erase h0mem).symm
    have hsub : Finset.Ico 1 M ⊆ (Finset.range n).erase 0 := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_erase, Finset.mem_range]
      omega
    have hsplit2 : (Finset.range n).erase 0 =
        Finset.Ico 1 M ∪ (((Finset.range n).erase 0) \ Finset.Ico 1 M) :=
      (Finset.union_sdiff_of_subset hsub).symm
    rw [hsplit1, Finset.sum_insert (Finset.notMem_erase 0 _), hsplit2,
      Finset.sum_union Finset.disjoint_sdiff]
    have hc0 : c 0 = n - S := by simp [c]
    have h1 : ∑ m ∈ Finset.Ico 1 M, c m = S := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_Ico] at hm
      simp [c, show m ≠ 0 by omega, hm.2]
    have h2 : ∑ m ∈ ((Finset.range n).erase 0) \ Finset.Ico 1 M, c m = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_range, Finset.mem_Ico] at hm
      simp [c, hm.1.1, show ¬ m < M by omega]
    rw [hc0, h1, h2, add_zero]
    omega
  have hge := coeff_finset_prod_ge_ps (Finset.range n) f c
  rw [hsum, ← a_eq_coeff_prod] at hge
  refine le_trans ?_ hge
  have hsub : Finset.Ico 1 M ⊆ Finset.range n := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_range]
    omega
  have hsplit : Finset.range n = Finset.Ico 1 M ∪ (Finset.range n \ Finset.Ico 1 M) :=
    (Finset.union_sdiff_of_subset hsub).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  have hprod1 : (∏ m ∈ Finset.Ico 1 M,
      (Nat.choose (d (m + 1)) (u m) * Nat.choose (v m + d (m + 1) - 1) (v m))) ≤
      ∏ m ∈ Finset.Ico 1 M, PowerSeries.coeff (c m) (f m) := by
    apply Finset.prod_le_prod'
    intro m hm
    have hm' := Finset.mem_Ico.mp hm
    simp only [c, if_neg (show m ≠ 0 by omega), if_pos hm'.2, f, facPS, mul_pow]
    have hd1 : 1 ≤ d (m + 1) := by
      unfold d
      exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.succ_ne_zero m⟩⟩
    have h1 := coeff_one_add_X_pow_ge_ps (m + 1) (d (m + 1)) (u m) (hu m hm)
    have h2 := coeff_geomPS_pow_ge (m + 1) (d (m + 1)) (Nat.succ_pos m) hd1 (v m)
    have hmul := Nat.mul_le_mul h1 h2
    have hadd : (m + 1) * (u m + v m) = (m + 1) * u m + (m + 1) * v m := by ring
    rw [hadd]
    exact hmul.trans (coeff_mul_ge_ps _ _ _ _)
  have hprod2 : 1 ≤ ∏ m ∈ Finset.range n \ Finset.Ico 1 M, PowerSeries.coeff (c m) (f m) := by
    apply Finset.one_le_prod'
    intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hm
    by_cases hm0 : m = 0
    · subst hm0
      have hd1 : d 1 = 1 := by decide
      simp only [c, ↓reduceIte, f, Nat.zero_add, hd1, pow_one]
      rw [coeff_facPS 1 le_rfl (n - S)]
      split_ifs <;> omega
    · have hnot : ¬ m < M := by omega
      simp only [c, if_neg hm0, if_neg hnot, f, facPS, mul_pow]
      have hd1 : 1 ≤ d (m + 1) := by
        unfold d
        exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.succ_ne_zero m⟩⟩
      have h1 := coeff_one_add_X_pow_ge_ps (m + 1) (d (m + 1)) 0 (Nat.zero_le _)
      have h2 := coeff_geomPS_pow_ge (m + 1) (d (m + 1)) (Nat.succ_pos m) hd1 0
      simp only [mul_zero, Nat.choose_zero_right] at h1 h2
      have h3 := (Nat.mul_le_mul h1 h2).trans (coeff_mul_ge_ps _ _ 0 0)
      simpa using h3
  calc (∏ m ∈ Finset.Ico 1 M,
        (Nat.choose (d (m + 1)) (u m) * Nat.choose (v m + d (m + 1) - 1) (v m)))
      = (∏ m ∈ Finset.Ico 1 M,
        (Nat.choose (d (m + 1)) (u m) * Nat.choose (v m + d (m + 1) - 1) (v m))) * 1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul hprod1 hprod2

lemma binomial_mode_ineq (D : ℕ) {x : ℝ} (hx : 0 < x) :
    let p : ℝ := x / (1 + x)
    let k : ℕ := min D ⌊((D : ℝ) + 1) * p⌋₊
    (1 + x) ^ D / ((D : ℝ) + 1) ≤ (Nat.choose D k : ℝ) * x ^ k := by
  intro p k
  let w : ℕ → ℝ := fun j => (Nat.choose D j : ℝ) * x ^ j
  have h1x : 0 < 1 + x := by linarith
  have hinc : ∀ j < k, w j ≤ w (j + 1) := by
    intro j hj
    have hjD : j < D := lt_of_lt_of_le hj (min_le_left _ _)
    have hjfl : j + 1 ≤ ⌊((D : ℝ) + 1) * p⌋₊ :=
      Nat.succ_le_of_lt (lt_of_lt_of_le hj (min_le_right _ _))
    have hjp : ((j + 1 : ℕ) : ℝ) ≤ ((D : ℝ) + 1) * p :=
      (Nat.le_floor_iff (by positivity)).mp hjfl
    have hmul : ((j + 1 : ℕ) : ℝ) * (1 + x) ≤ ((D : ℝ) + 1) * x := by
      have h := mul_le_mul_of_nonneg_right hjp h1x.le
      simp only [p] at h
      rwa [mul_assoc, div_mul_cancel₀ _ h1x.ne'] at h
    have hratio : ((j + 1 : ℕ) : ℝ) ≤ ((D - j : ℕ) : ℝ) * x := by
      rw [Nat.cast_sub hjD.le]
      push_cast at hmul ⊢
      linarith
    have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose D (j + 1) : ℝ) =
        ((D - j : ℕ) : ℝ) * (Nat.choose D j : ℝ) := by
      have h := Nat.choose_succ_right_eq D j
      exact_mod_cast (by linarith : (j + 1) * Nat.choose D (j + 1) = (D - j) * Nat.choose D j)
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((j + 1 : ℕ) : ℝ) * w j ≤ ((j + 1 : ℕ) : ℝ) * w (j + 1) := by
      simp only [w, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose D j : ℝ) * x ^ j)
          ≤ (((D - j : ℕ) : ℝ) * x) * ((Nat.choose D j : ℝ) * x ^ j) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (((D - j : ℕ) : ℝ) * (Nat.choose D j : ℝ)) * (x ^ j * x) := by ring
        _ = (((j + 1 : ℕ) : ℝ) * (Nat.choose D (j + 1) : ℝ)) * (x ^ j * x) := by rw [hch]
        _ = ((j + 1 : ℕ) : ℝ) * ((Nat.choose D (j + 1) : ℝ) * (x ^ j * x)) := by ring
    exact le_of_mul_le_mul_left hstep hpos
  have hdec : ∀ j, k ≤ j → j < D → w (j + 1) ≤ w j := by
    intro j hkj hjD
    have hkD : k < D := lt_of_le_of_lt hkj hjD
    have hk_eq : k = ⌊((D : ℝ) + 1) * p⌋₊ := by
      simp only [k] at hkD ⊢
      exact min_eq_right (le_of_not_ge fun h => by
        rw [min_eq_left h] at hkD
        exact lt_irrefl D hkD)
    have hjp : ((D : ℝ) + 1) * p < ((j + 1 : ℕ) : ℝ) := by
      have h1 : ((D : ℝ) + 1) * p < (k : ℝ) + 1 := by
        rw [hk_eq]
        exact Nat.lt_floor_add_one _
      have h2 : (k : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hkj
      linarith
    have hmul : ((D : ℝ) + 1) * x < ((j + 1 : ℕ) : ℝ) * (1 + x) := by
      have h := mul_lt_mul_of_pos_right hjp h1x
      simp only [p] at h
      rwa [mul_assoc, div_mul_cancel₀ _ h1x.ne'] at h
    have hratio : ((D - j : ℕ) : ℝ) * x ≤ ((j + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjD.le]
      push_cast at hmul ⊢
      linarith
    have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose D (j + 1) : ℝ) =
        ((D - j : ℕ) : ℝ) * (Nat.choose D j : ℝ) := by
      have h := Nat.choose_succ_right_eq D j
      exact_mod_cast (by linarith : (j + 1) * Nat.choose D (j + 1) = (D - j) * Nat.choose D j)
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((j + 1 : ℕ) : ℝ) * w (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * w j := by
      simp only [w, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose D (j + 1) : ℝ) * (x ^ j * x))
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose D (j + 1) : ℝ)) * (x ^ j * x) := by ring
        _ = (((D - j : ℕ) : ℝ) * (Nat.choose D j : ℝ)) * (x ^ j * x) := by rw [hch]
        _ = (((D - j : ℕ) : ℝ) * x) * ((Nat.choose D j : ℝ) * x ^ j) := by ring
        _ ≤ ((j + 1 : ℕ) : ℝ) * ((Nat.choose D j : ℝ) * x ^ j) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
    exact le_of_mul_le_mul_left hstep hpos
  have hmax : ∀ j ≤ D, w j ≤ w k := by
    intro j hjD
    rcases le_total j k with hjk | hkj
    · have haux : ∀ m, j ≤ m → m ≤ k → w j ≤ w m := by
        intro m hjm hmk
        induction m, hjm using Nat.le_induction with
        | base => exact le_rfl
        | succ m _ ih => exact (ih (Nat.le_of_succ_le hmk)).trans (hinc m hmk)
      exact haux k hjk le_rfl
    · induction j, hkj using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact (hdec m hm hjD).trans (ih (Nat.le_of_succ_le hjD))
  have hbinom : (1 + x) ^ D = ∑ j ∈ Finset.range (D + 1), w j := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp [w, mul_comm]
  have hsum_le : ∑ j ∈ Finset.range (D + 1), w j ≤ ((D : ℝ) + 1) * w k := by
    calc ∑ j ∈ Finset.range (D + 1), w j
        ≤ ∑ _j ∈ Finset.range (D + 1), w k :=
          Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((D : ℝ) + 1) * w k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma hasSum_neg_binom (D : ℕ) (hD : 1 ≤ D) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun v : ℕ => (Nat.choose (v + D - 1) v : ℝ) * x ^ v) ((1 - x)⁻¹ ^ D) := by
  induction D, hD using Nat.le_induction with
  | base =>
    simpa using hasSum_geometric_of_lt_one hx0 hx1
  | succ D hD ih =>
    have hg := hasSum_geometric_of_lt_one hx0 hx1
    have hnorm1 : Summable (fun v : ℕ => ‖(Nat.choose (v + D - 1) v : ℝ) * x ^ v‖) :=
      ih.summable.abs
    have hnorm2 : Summable (fun v : ℕ => ‖x ^ v‖) := hg.summable.abs
    have hsum_anti :=
      summable_sum_mul_antidiagonal_of_summable_norm' hnorm1 ih.summable hnorm2 hg.summable
    have htsum_anti :=
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm' hnorm1 ih.summable hnorm2 hg.summable
    rw [ih.tsum_eq, hg.tsum_eq, ← pow_succ] at htsum_anti
    have hcauchy : HasSum (fun v : ℕ => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal v,
        ((Nat.choose (kl.1 + D - 1) kl.1 : ℝ) * x ^ kl.1) * x ^ kl.2) ((1 - x)⁻¹ ^ (D + 1)) := by
      rw [htsum_anti]
      exact hsum_anti.hasSum
    refine hcauchy.congr_fun fun v => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((Nat.choose (a + D - 1) a : ℝ) * x ^ a) * x ^ b)]
    have h1 : ∑ j ∈ Finset.range (v + 1),
        (Nat.choose (j + D - 1) j : ℝ) * x ^ j * x ^ (v - j) =
        (∑ j ∈ Finset.range (v + 1), (Nat.choose (j + D - 1) j : ℝ)) * x ^ v := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hjv : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjv]
    rw [h1]
    congr 1
    have h2 : ∑ j ∈ Finset.range (v + 1), Nat.choose (j + D - 1) j =
        Nat.choose (v + (D + 1) - 1) v := by
      have ha : ∀ j, j + D - 1 = j + (D - 1) := fun j => by omega
      simp_rw [ha]
      rw [sum_choose_hockey (D - 1) v]
      congr 1
      omega
    exact_mod_cast h2.symm

lemma hasSum_neg_binom_mean (D : ℕ) (hD : 1 ≤ D) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun v : ℕ => (v : ℝ) * ((Nat.choose (v + D - 1) v : ℝ) * x ^ v))
      ((D : ℝ) * (x / (1 - x)) * (1 - x)⁻¹ ^ D) := by
  have h1 := (hasSum_neg_binom (D + 1) (by omega) hx0 hx1).mul_left ((D : ℝ) * x)
  have hval : (D : ℝ) * x * (1 - x)⁻¹ ^ (D + 1) = (D : ℝ) * (x / (1 - x)) * (1 - x)⁻¹ ^ D := by
    rw [pow_succ']
    ring
  rw [hval] at h1
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine h1.congr_fun fun j => ?_
  have hch : (j + 1) * Nat.choose (j + D) (j + 1) = D * Nat.choose (j + D) j := by
    have h := Nat.choose_succ_right_eq (j + D) j
    have hsub : j + D - j = D := by omega
    rw [hsub] at h
    linarith
  have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose (j + D) (j + 1) : ℝ) =
      (D : ℝ) * (Nat.choose (j + D) j : ℝ) := by exact_mod_cast hch
  have hidx1 : j + 1 + D - 1 = j + D := by omega
  have hidx2 : j + (D + 1) - 1 = j + D := by omega
  rw [hidx1, hidx2, pow_succ]
  push_cast
  symm
  calc (D : ℝ) * x * ((Nat.choose (j + D) j : ℝ) * x ^ j)
      = ((D : ℝ) * (Nat.choose (j + D) j : ℝ)) * (x ^ j * x) := by ring
    _ = (((j + 1 : ℕ) : ℝ) * (Nat.choose (j + D) (j + 1) : ℝ)) * (x ^ j * x) := by rw [hchR]
    _ = ((j : ℝ) + 1) * ((Nat.choose (j + D) (j + 1) : ℝ) * (x ^ j * x)) := by push_cast; ring

lemma neg_binomial_mode_ineq (D : ℕ) (hD : 1 ≤ D) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let v0 : ℕ := ⌊((D : ℝ) - 1) * x / (1 - x)⌋₊
    (1 - x)⁻¹ ^ D / (2 * (2 * (D : ℝ) * x / (1 - x) + 1)) ≤
      (Nat.choose (v0 + D - 1) v0 : ℝ) * x ^ v0 := by
  intro v0
  let w : ℕ → ℝ := fun v => (Nat.choose (v + D - 1) v : ℝ) * x ^ v
  have h1x : 0 < 1 - x := by linarith
  have hD1 : (0 : ℝ) ≤ (D : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hch_step : ∀ v : ℕ, ((v + 1 : ℕ) : ℝ) * (Nat.choose (v + D) (v + 1) : ℝ) =
      ((v + D : ℕ) : ℝ) * (Nat.choose (v + D - 1) v : ℝ) := by
    intro v
    have hsucc := Nat.add_one_mul_choose_eq (v + D - 1) v
    have heq : v + D - 1 + 1 = v + D := by omega
    rw [heq] at hsucc
    exact_mod_cast (by linarith : (v + 1) * Nat.choose (v + D) (v + 1) = (v + D) * Nat.choose (v + D - 1) v)
  have hinc : ∀ v < v0, w v ≤ w (v + 1) := by
    intro v hv
    have hvfl : v + 1 ≤ ⌊((D : ℝ) - 1) * x / (1 - x)⌋₊ := Nat.succ_le_of_lt hv
    have hvp : ((v + 1 : ℕ) : ℝ) ≤ ((D : ℝ) - 1) * x / (1 - x) :=
      (Nat.le_floor_iff (by positivity)).mp hvfl
    have hmul : ((v + 1 : ℕ) : ℝ) * (1 - x) ≤ ((D : ℝ) - 1) * x :=
      (le_div_iff₀ h1x).mp hvp
    have hratio : ((v + 1 : ℕ) : ℝ) ≤ ((v + D : ℕ) : ℝ) * x := by
      push_cast at hmul ⊢
      linarith
    have hpos : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((v + 1 : ℕ) : ℝ) * w v ≤ ((v + 1 : ℕ) : ℝ) * w (v + 1) := by
      simp only [w, show v + 1 + D - 1 = v + D by omega, pow_succ]
      calc ((v + 1 : ℕ) : ℝ) * ((Nat.choose (v + D - 1) v : ℝ) * x ^ v)
          ≤ (((v + D : ℕ) : ℝ) * x) * ((Nat.choose (v + D - 1) v : ℝ) * x ^ v) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (((v + D : ℕ) : ℝ) * (Nat.choose (v + D - 1) v : ℝ)) * (x ^ v * x) := by ring
        _ = (((v + 1 : ℕ) : ℝ) * (Nat.choose (v + D) (v + 1) : ℝ)) * (x ^ v * x) := by
            rw [← hch_step v]
        _ = ((v + 1 : ℕ) : ℝ) * ((Nat.choose (v + D) (v + 1) : ℝ) * (x ^ v * x)) := by ring
    exact le_of_mul_le_mul_left hstep hpos
  have hdec : ∀ v, v0 ≤ v → w (v + 1) ≤ w v := by
    intro v hv
    have hvp : ((D : ℝ) - 1) * x / (1 - x) < ((v + 1 : ℕ) : ℝ) := by
      have h1 : ((D : ℝ) - 1) * x / (1 - x) < (v0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (v0 : ℝ) + 1 ≤ ((v + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hv
      linarith
    have hmul : ((D : ℝ) - 1) * x < ((v + 1 : ℕ) : ℝ) * (1 - x) :=
      (div_lt_iff₀ h1x).mp hvp
    have hratio : ((v + D : ℕ) : ℝ) * x ≤ ((v + 1 : ℕ) : ℝ) := by
      push_cast at hmul ⊢
      linarith
    have hpos : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((v + 1 : ℕ) : ℝ) * w (v + 1) ≤ ((v + 1 : ℕ) : ℝ) * w v := by
      simp only [w, show v + 1 + D - 1 = v + D by omega, pow_succ]
      calc ((v + 1 : ℕ) : ℝ) * ((Nat.choose (v + D) (v + 1) : ℝ) * (x ^ v * x))
          = (((v + 1 : ℕ) : ℝ) * (Nat.choose (v + D) (v + 1) : ℝ)) * (x ^ v * x) := by ring
        _ = (((v + D : ℕ) : ℝ) * (Nat.choose (v + D - 1) v : ℝ)) * (x ^ v * x) := by
            rw [hch_step v]
        _ = (((v + D : ℕ) : ℝ) * x) * ((Nat.choose (v + D - 1) v : ℝ) * x ^ v) := by ring
        _ ≤ ((v + 1 : ℕ) : ℝ) * ((Nat.choose (v + D - 1) v : ℝ) * x ^ v) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
    exact le_of_mul_le_mul_left hstep hpos
  have hmax : ∀ v : ℕ, w v ≤ w v0 := by
    intro v
    rcases le_total v v0 with hle | hge
    · have haux : ∀ m, v ≤ m → m ≤ v0 → w v ≤ w m := by
        intro m hvm hm0
        induction m, hvm using Nat.le_induction with
        | base => exact le_rfl
        | succ m _ ih => exact (ih (Nat.le_of_succ_le hm0)).trans (hinc m hm0)
      exact haux v0 hle le_rfl
    · induction v, hge using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact (hdec m hm).trans ih
  let V : ℕ := ⌊2 * (D : ℝ) * x / (1 - x)⌋₊ + 1
  have hV_gt : 2 * (D : ℝ) * x / (1 - x) < (V : ℝ) := by
    simp only [V]
    push_cast
    exact Nat.lt_floor_add_one _
  have hV_le : (V : ℝ) ≤ 2 * (D : ℝ) * x / (1 - x) + 1 := by
    simp only [V]
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * (D : ℝ) * x / (1 - x) by positivity)]
  have hVpos : (0 : ℝ) < (V : ℝ) := by positivity
  have hs_w := (hasSum_neg_binom D hD hx0.le hx1).summable
  have hs_mw := (hasSum_neg_binom_mean D hD hx0.le hx1).summable
  have htail_markov : (V : ℝ) * (∑' v : ℕ, w (v + V)) ≤
      (D : ℝ) * (x / (1 - x)) * (1 - x)⁻¹ ^ D := by
    rw [← tsum_mul_left, ← (hasSum_neg_binom_mean D hD hx0.le hx1).tsum_eq]
    have hsp := hs_mw.sum_add_tsum_nat_add V
    have hnn : 0 ≤ ∑ v ∈ Finset.range V, (v : ℝ) * w v :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have h1 : (∑' v : ℕ, (V : ℝ) * w (v + V)) ≤ ∑' v : ℕ, ((v + V : ℕ) : ℝ) * w (v + V) := by
      apply Summable.tsum_le_tsum _ ((hs_w.comp_injective (add_left_injective V)).mul_left _)
        (hs_mw.comp_injective (add_left_injective V))
      intro v
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le _))
    linarith
  have htail_le : (∑' v : ℕ, w (v + V)) ≤ (1 / 2 : ℝ) * (1 - x)⁻¹ ^ D := by
    have h1 : (∑' v : ℕ, w (v + V)) ≤ ((D : ℝ) * (x / (1 - x)) / (V : ℝ)) * (1 - x)⁻¹ ^ D := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hVpos, mul_comm]
      exact htail_markov
    have h2 : (D : ℝ) * (x / (1 - x)) / (V : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hVpos (by norm_num : (0 : ℝ) < 2)]
      have : 2 * ((D : ℝ) * (x / (1 - x))) = 2 * (D : ℝ) * x / (1 - x) := by ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hhead_ge : (1 / 2 : ℝ) * (1 - x)⁻¹ ^ D ≤ ∑ v ∈ Finset.range V, w v := by
    have hsp := hs_w.sum_add_tsum_nat_add V
    rw [(hasSum_neg_binom D hD hx0.le hx1).tsum_eq] at hsp
    linarith
  have hhead_le : ∑ v ∈ Finset.range V, w v ≤ (V : ℝ) * w v0 := by
    calc ∑ v ∈ Finset.range V, w v
        ≤ ∑ _v ∈ Finset.range V, w v0 := Finset.sum_le_sum (fun v _ => hmax v)
      _ = (V : ℝ) * w v0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbound1 : (1 - x)⁻¹ ^ D / (2 * (V : ℝ)) ≤ w v0 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hbound2 : (1 - x)⁻¹ ^ D / (2 * (2 * (D : ℝ) * x / (1 - x) + 1)) ≤
      (1 - x)⁻¹ ^ D / (2 * (V : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact hbound2.trans hbound1

lemma sum_divisors_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Finset.range M, (d (m + 1) : ℝ)) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hcount : ∑ m ∈ Finset.range M, d (m + 1) ≤ ∑ a ∈ Finset.range M, M / (a + 1) := by
    have hlhs : ∑ m ∈ Finset.range M, d (m + 1) =
        ((Finset.range M ×ˢ Finset.range M).filter
          (fun p : ℕ × ℕ => (p.2 + 1) ∣ (p.1 + 1))).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_range] at hm
      unfold d
      rw [← Finset.card_filter]
      apply Finset.card_bij (fun a _ => a - 1)
      · intro a ha
        rw [Nat.mem_divisors] at ha
        rw [Finset.mem_filter, Finset.mem_range]
        have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha.1 (Nat.succ_pos m)
        have ham : a ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) ha.1
        refine ⟨by omega, ?_⟩
        simpa [show a - 1 + 1 = a by omega] using ha.1
      · intro a1 ha1 a2 ha2 heq
        rw [Nat.mem_divisors] at ha1 ha2
        have h1 : 0 < a1 := Nat.pos_of_dvd_of_pos ha1.1 (Nat.succ_pos m)
        have h2 : 0 < a2 := Nat.pos_of_dvd_of_pos ha2.1 (Nat.succ_pos m)
        omega
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_range] at ha
        refine ⟨a + 1, Nat.mem_divisors.mpr ⟨ha.2, Nat.succ_ne_zero m⟩, by omega⟩
    rw [hlhs, Finset.card_filter, Finset.sum_product_right]
    apply Finset.sum_le_sum
    intro a _
    rw [← Finset.card_filter]
    have hinj : (Finset.filter (fun m => (a + 1) ∣ (m + 1)) (Finset.range M)).card ≤
        (Finset.range (M / (a + 1))).card := by
      apply Finset.card_le_card_of_injOn (fun m => (m + 1) / (a + 1) - 1)
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hm ⊢
        rcases hm.2 with ⟨q, hq⟩
        have hq0 : 0 < q := by
          by_contra h
          simp only [not_lt, Nat.le_zero] at h
          rw [h, mul_zero] at hq
          omega
        have hdiv : (m + 1) / (a + 1) = q := by
          rw [hq, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
        have hqle : q ≤ M / (a + 1) := by
          rw [Nat.le_div_iff_mul_le (Nat.succ_pos a)]
          linarith
        omega
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hm1 hm2
        dsimp only at heq
        rcases hm1.2 with ⟨q1, hq1⟩
        rcases hm2.2 with ⟨q2, hq2⟩
        have hq10 : 0 < q1 := by
          by_contra h; simp only [not_lt, Nat.le_zero] at h; rw [h, mul_zero] at hq1; omega
        have hq20 : 0 < q2 := by
          by_contra h; simp only [not_lt, Nat.le_zero] at h; rw [h, mul_zero] at hq2; omega
        have h1 : (m1 + 1) / (a + 1) = q1 := by rw [hq1, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
        have h2 : (m2 + 1) / (a + 1) = q2 := by rw [hq2, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
        rw [h1, h2] at heq
        have hqeq : q1 = q2 := by omega
        rw [hqeq] at hq1
        omega
    simpa using hinj
  have hcast : (∑ m ∈ Finset.range M, (d (m + 1) : ℝ)) ≤
      ∑ a ∈ Finset.range M, ((M / (a + 1) : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hdiv : ∑ a ∈ Finset.range M, ((M / (a + 1) : ℕ) : ℝ) ≤
      (M : ℝ) * ∑ a ∈ Finset.range M, (1 : ℝ) / ((a + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have h := Nat.cast_div_le (m := M) (n := a + 1) (α := ℝ)
    simpa [div_eq_mul_inv] using h
  exact (hcast.trans hdiv).trans
    (mul_le_mul_of_nonneg_left (harmonic_upper M hM) (Nat.cast_nonneg M))

lemma sum_log_divisors_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.range M, Real.log ((d (m + 1) : ℝ) + 1) ≤
      (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1) := by
  set B : ℝ := Real.log (M : ℝ) + 2
  have hB : 0 < B := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
    linarith
  have hterm : ∀ m ∈ Finset.range M,
      Real.log ((d (m + 1) : ℝ) + 1) ≤ Real.log B + ((d (m + 1) : ℝ) + 1) / B := by
    intro m _
    have hy : 0 < (d (m + 1) : ℝ) + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hy hB)
    rw [Real.log_div hy.ne' hB.ne'] at h
    linarith
  calc ∑ m ∈ Finset.range M, Real.log ((d (m + 1) : ℝ) + 1)
      ≤ ∑ m ∈ Finset.range M, (Real.log B + ((d (m + 1) : ℝ) + 1) / B) :=
        Finset.sum_le_sum hterm
    _ = (M : ℝ) * Real.log B +
          ((∑ m ∈ Finset.range M, (d (m + 1) : ℝ)) + (M : ℝ)) / B := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
    _ ≤ (M : ℝ) * Real.log B + ((M : ℝ) * (1 + Real.log (M : ℝ)) + (M : ℝ)) / B := by
        have h := sum_divisors_le M hM
        have hdiv := div_le_div_of_nonneg_right (by linarith :
          (∑ m ∈ Finset.range M, (d (m + 1) : ℝ)) + (M : ℝ) ≤
            (M : ℝ) * (1 + Real.log (M : ℝ)) + (M : ℝ)) hB.le
        linarith
    _ = (M : ℝ) * (Real.log B + 1) := by
        have hnum : (M : ℝ) * (1 + Real.log (M : ℝ)) + (M : ℝ) = (M : ℝ) * B := by
          simp only [B]; ring
        rw [hnum, mul_div_cancel_right₀ _ hB.ne']
        ring

/-! ### Section 5: Asymptotic limits and main theorem -/

/-- Optimal Rankin saddle parameter `t_n = pi * sqrt (log n / (8 * n))`. -/
noncomputable def tn (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (Real.log (n : ℝ) / (8 * (n : ℝ)))

lemma tendsto_log_div_nat :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  simp only [one_mul, add_zero, pow_one] at h
  exact h.comp tendsto_natCast_atTop_atTop

lemma tendsto_tn_nhdsGT :
    Tendsto tn atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (8 * (n : ℝ))) atTop (nhds 0) := by
      have h := tendsto_log_div_nat.const_mul (1 / 8 : ℝ)
      simp only [mul_zero] at h
      refine h.congr fun n => ?_
      ring
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    have h3 := h2.const_mul Real.pi
    rw [mul_zero] at h3
    exact h3
  · filter_upwards [eventually_ge_atTop 2] with n hn
    show 0 < tn n
    unfold tn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))

lemma tendsto_c_tn_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * tn n) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (tendsto_nhdsWithin_iff.mp tendsto_tn_nhdsGT).1.const_mul c
    simpa using h
  · filter_upwards [(tendsto_nhdsWithin_iff.mp tendsto_tn_nhdsGT).2] with n hn
    show 0 < c * tn n
    exact mul_pos hc hn

lemma tendsto_log_inv_tn_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (1 / (c * tn n)) / Real.log (n : ℝ))
      atTop (nhds (1 / 2 : ℝ)) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    simp only [one_mul, add_zero, pow_one] at h
    exact h.comp hlogn
  have hconst : Tendsto (fun n : ℕ =>
      (Real.log (Real.sqrt 8 / (c * Real.pi))) / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogn
  have hlim : Tendsto (fun n : ℕ =>
      Real.log (Real.sqrt 8 / (c * Real.pi)) / Real.log (n : ℝ) +
        (1 / 2 : ℝ) * (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (nhds (1 / 2 : ℝ)) := by
    have h := hconst.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hloglog).const_mul (1 / 2 : ℝ))
    simpa using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have htn : 1 / (c * tn n) =
      (Real.sqrt 8 / (c * Real.pi)) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    unfold tn
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8),
      Real.sqrt_div hn0.le]
    field_simp [hc.ne', hpi, (Real.sqrt_pos.mpr hlogpos).ne', (Real.sqrt_pos.mpr hn0).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne']
  rw [htn, Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_div hn0.ne' hlogpos.ne']
  field_simp [hlogpos.ne']

lemma tn_mul_n_div_denom {n : ℕ} (hn2 : 2 ≤ n) :
    tn n * (n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) = Real.pi / 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  unfold tn
  rw [Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8),
    Real.sqrt_div (by positivity), Real.sqrt_mul hn0.le]
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h8]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogpos).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
  field_simp [hsn, hsl, hs2]
  nlinarith [hsqn]

lemma log_div_tn_div_denom {n : ℕ} (hn2 : 2 ≤ n) :
    (Real.log (n : ℝ) / tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) = 4 / Real.pi := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  unfold tn
  rw [Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8),
    Real.sqrt_div (by positivity), Real.sqrt_mul hn0.le]
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h8]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogpos).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsql : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlogpos.le
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hsn, hsl, hs2, hpi]
  rw [hsq2, hsql]
  ring

lemma eventually_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (a n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) < Real.pi + ε := by
  have hF : Tendsto (fun n : ℕ => F (tn n) / (Real.log (1 / tn n) / tn n))
      atTop (nhds (Real.pi ^ 2 / 4)) :=
    tendsto_F.comp tendsto_tn_nhdsGT
  have hlog := tendsto_log_inv_tn_div_log (c := 1) one_pos
  simp only [one_mul] at hlog
  have hprod : Tendsto (fun n : ℕ =>
      (Real.pi / 2) + (F (tn n) / (Real.log (1 / tn n) / tn n)) *
        (Real.log (1 / tn n) / Real.log (n : ℝ)) * (4 / Real.pi))
      atTop (nhds Real.pi) := by
    have h := (tendsto_const_nhds (x := Real.pi / 2)).add ((hF.mul hlog).mul_const (4 / Real.pi))
    have hval : Real.pi / 2 + Real.pi ^ 2 / 4 * (1 / 2) * (4 / Real.pi) = Real.pi := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
      ring
    rwa [hval] at h
  have hev := hprod.eventually (Iio_mem_nhds (by linarith : Real.pi < Real.pi + ε))
  filter_upwards [hev, eventually_ge_atTop 2,
    tendsto_tn_nhdsGT.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn_lim hn2 htn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have htnpos : 0 < tn n := htn.1
  have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hle := div_le_div_of_nonneg_right (log_a_le n htnpos) hdenpos.le
  have hterm1 := tn_mul_n_div_denom hn2
  have hterm2 : F (tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) =
      (F (tn n) / (Real.log (1 / tn n) / tn n)) *
        (Real.log (1 / tn n) / Real.log (n : ℝ)) * (4 / Real.pi) := by
    have hratio := log_div_tn_div_denom hn2
    have hlog1 : 0 < Real.log (1 / tn n) := Real.log_pos (by rw [one_lt_div htnpos]; linarith [htn.2])
    rw [← hratio]
    field_simp [hlog1.ne', htnpos.ne', hlogpos.ne', hdenpos.ne']
  rw [add_div, hterm1, hterm2] at hle
  linarith

lemma tendsto_G_div_n {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => G (c * tn n) / (n : ℝ)) atTop (nhds (1 / c ^ 2)) := by
  have h1 := tendsto_G.comp (tendsto_c_tn_nhdsGT hc)
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc)).mul_const (8 / (Real.pi ^ 2 * c ^ 2))
  have hval : Real.pi ^ 2 / 4 * (1 / 2) * (8 / (Real.pi ^ 2 * c ^ 2)) = 1 / c ^ 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, hc.ne']
    ring
  rw [hval] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn2 htn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < c * tn n := htn.1
  have hlogt0 : 0 < Real.log (1 / (c * tn n)) := Real.log_pos (by rw [one_lt_div ht0]; linarith [htn.2])
  have htn_sq : tn n ^ 2 = Real.pi ^ 2 * (Real.log (n : ℝ) / (8 * (n : ℝ))) := by
    unfold tn
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  simp only [Function.comp_apply]
  field_simp [ht0.ne', hlogt0.ne', hlogpos.ne', hn0.ne', hpi, hc.ne']
  rw [htn_sq]
  field_simp [hn0.ne']

lemma tendsto_L1_half_div_n {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => L1 (c * tn n / 2) / (n : ℝ))
      atTop (nhds (16 / (Real.pi ^ 2 * c ^ 2))) := by
  have hc2 : 0 < c / 2 := by linarith
  have h1 := (tendsto_L1_mul 1 le_rfl).comp (tendsto_c_tn_nhdsGT hc2)
  simp only [Nat.cast_one, one_mul, one_pow, div_one] at h1
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc2)).mul_const (32 / (Real.pi ^ 2 * c ^ 2))
  have hval : 1 * (1 / 2 : ℝ) * (32 / (Real.pi ^ 2 * c ^ 2)) = 16 / (Real.pi ^ 2 * c ^ 2) := by
    ring
  rw [hval] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc2).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn2 htn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < c / 2 * tn n := htn.1
  have hlogt0 : 0 < Real.log (1 / (c / 2 * tn n)) := Real.log_pos (by rw [one_lt_div ht0]; linarith [htn.2])
  have hlogt0' : Real.log (2 / (c * tn n)) ≠ 0 := by
    rw [show 2 / (c * tn n) = 1 / (c / 2 * tn n) by ring]
    exact hlogt0.ne'
  have hceq : c * tn n / 2 = c / 2 * tn n := by ring
  simp only [Function.comp_apply]
  rw [hceq]
  have htn_sq : tn n ^ 2 = Real.pi ^ 2 * (Real.log (n : ℝ) / (8 * (n : ℝ))) := by
    unfold tn
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [ht0.ne', hlogt0.ne', hlogt0', hlogpos.ne', hn0.ne', hpi, hc.ne']
  rw [htn_sq]
  field_simp [hn0.ne']
  ring

lemma tendsto_F_c_div_denom {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => F (c * tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2))
      atTop (nhds (Real.pi / (2 * c))) := by
  have h1 := tendsto_F.comp (tendsto_c_tn_nhdsGT hc)
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc)).mul_const (4 / (Real.pi * c))
  have hval : Real.pi ^ 2 / 4 * (1 / 2) * (4 / (Real.pi * c)) = Real.pi / (2 * c) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, hc.ne']
  rw [hval] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn2 htn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < c * tn n := htn.1
  have htn_ne : tn n ≠ 0 := right_ne_zero_of_mul ht0.ne'
  have hlogt0 : 0 < Real.log (1 / (c * tn n)) := Real.log_pos (by rw [one_lt_div ht0]; linarith [htn.2])
  have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hratio : 4 / (Real.pi * c) =
      (Real.log (n : ℝ) / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) := by
    have h := log_div_tn_div_denom hn2
    rw [show 4 / (Real.pi * c) = (4 / Real.pi) / c by ring, ← h]
    field_simp [hc.ne', hdenpos.ne']
  simp only [Function.comp_apply]
  rw [hratio]
  field_simp [hlogt0.ne', ht0.ne', htn_ne, hlogpos.ne', hdenpos.ne']

lemma tendsto_L_half_div_denom {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => L (c * tn n / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2))
      atTop (nhds (4 / (Real.pi * c))) := by
  have hc2 : 0 < c / 2 := by linarith
  have h1 := (tendsto_L_mul 1 le_rfl).comp (tendsto_c_tn_nhdsGT hc2)
  simp only [Nat.cast_one, one_mul, div_one] at h1
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc2)).mul_const (8 / (Real.pi * c))
  have hval : 1 * (1 / 2 : ℝ) * (8 / (Real.pi * c)) = 4 / (Real.pi * c) := by ring
  rw [hval] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc2).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn2 htn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < c / 2 * tn n := htn.1
  have htn_ne : tn n ≠ 0 := right_ne_zero_of_mul ht0.ne'
  have hlogt0 : 0 < Real.log (1 / (c / 2 * tn n)) := Real.log_pos (by rw [one_lt_div ht0]; linarith [htn.2])
  have hlogt0' : Real.log (2 / (c * tn n)) ≠ 0 := by
    rw [show 2 / (c * tn n) = 1 / (c / 2 * tn n) by ring]
    exact hlogt0.ne'
  have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hceq : c * tn n / 2 = c / 2 * tn n := by ring
  simp only [Function.comp_apply]
  rw [hceq]
  have hratio : 8 / (Real.pi * c) =
      (Real.log (n : ℝ) / (c / 2 * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) := by
    have h := log_div_tn_div_denom hn2
    rw [show 8 / (Real.pi * c) = (4 / Real.pi) / (c / 2) by ring, ← h]
    field_simp [hc.ne', hdenpos.ne']
  rw [hratio]
  field_simp [hlogt0.ne', hlogt0', ht0.ne', htn_ne, hlogpos.ne', hdenpos.ne']

lemma tendsto_inv_t2_div_n {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (1 / (c * tn n) ^ 2) / (n : ℝ)) atTop (nhds 0) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun n : ℕ => (8 / (Real.pi ^ 2 * c ^ 2)) / Real.log (n : ℝ))
      atTop (nhds 0) := tendsto_const_nhds.div_atTop hlogn
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht_sq : (c * tn n) ^ 2 = c ^ 2 * Real.pi ^ 2 * (Real.log (n : ℝ) / (8 * (n : ℝ))) := by
    unfold tn
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [ht_sq]
  field_simp [hn0.ne', hlogpos.ne', hpi, hc.ne']

lemma tendsto_inv_t_div_denom {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (1 / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2))
      atTop (nhds 0) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun n : ℕ => (4 / (Real.pi * c)) / Real.log (n : ℝ))
      atTop (nhds 0) := tendsto_const_nhds.div_atTop hlogn
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have h := log_div_tn_div_denom hn2
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : (1 / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) =
      (1 / (c * Real.log (n : ℝ))) *
        ((Real.log (n : ℝ) / tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) := by
    field_simp [hc.ne', hlogpos.ne', hdenpos.ne']
  rw [h1, h]
  ring

lemma tendsto_M2_div_n {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    Tendsto (fun n : ℕ => ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ))
      atTop (nhds 0) := by
  have hdom := (tendsto_inv_t2_div_n hc).const_mul (2 * C ^ 2)
  simp only [mul_zero] at hdom
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop 2,
      (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < C / 2 by linarith))] with n hn2 htn
    have ht0 : 0 < c * tn n := htn.1
    have hMle : (⌊C / (c * tn n)⌋₊ : ℝ) ≤ C / (c * tn n) := Nat.floor_le (by positivity)
    have hMge : 1 ≤ (⌊C / (c * tn n)⌋₊ : ℝ) := by
      have h1 : (1 : ℝ) ≤ C / (c * tn n) := by rw [one_le_div ht0]; linarith [htn.2]
      exact_mod_cast Nat.le_floor (by simpa using h1)
    have hM2 : (⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ) ≤ 2 * (C / (c * tn n)) ^ 2 := by
      have : (⌊C / (c * tn n)⌋₊ : ℝ) ≤ (⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 := by nlinarith
      have : (⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 ≤ (C / (c * tn n)) ^ 2 := sq_le_sq' (by linarith) hMle
      linarith
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    calc ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ)
        ≤ (2 * (C / (c * tn n)) ^ 2) / (n : ℝ) := div_le_div_of_nonneg_right hM2 hn0.le
      _ = 2 * C ^ 2 * ((1 / (c * tn n) ^ 2) / (n : ℝ)) := by ring

lemma tendsto_err_div_denom {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    Tendsto (fun n : ℕ =>
      (⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) atTop (nhds 0) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ) + 2) + 1) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log (x + 2) / x) atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
      simp only [one_mul, add_zero, pow_one] at h
      have hcomp := h.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      have hrat : Tendsto (fun x : ℝ => (x + 2) / x) atTop (nhds 1) := by
        have h0 : Tendsto (fun x : ℝ => 1 + 2 / x) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at h0
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne']
      have hmul := hcomp.mul hrat
      simp only [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx2 : x + 2 ≠ 0 := by linarith
      simp only [Function.comp_apply, id_eq]
      field_simp [hx.ne', hx2]
    have h2 := (h1.comp hlogn).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlogn)
    simp only [add_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    ring
  have hdom := hlog_div.const_mul (4 * C / (Real.pi * c))
  simp only [mul_zero] at hdom
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [(tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < C / 2 by linarith))] with n htn
    have hMge : 1 ≤ ⌊C / (c * tn n)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div htn.1]; linarith [htn.2])
    have hM1 : (1 : ℝ) ≤ (⌊C / (c * tn n)⌋₊ : ℝ) := by exact_mod_cast hMge
    have hlogM : 0 ≤ Real.log (⌊C / (c * tn n)⌋₊ : ℝ) := Real.log_nonneg hM1
    have hlog2 : 0 ≤ Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) := Real.log_nonneg (by linarith)
    positivity
  · filter_upwards [eventually_ge_atTop 2,
      (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < C / 2 by linarith)),
      (tendsto_M2_div_n hc hC).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn2 htn hMn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hMge : 1 ≤ ⌊C / (c * tn n)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div htn.1]; linarith [htn.2])
    have hM1 : (1 : ℝ) ≤ (⌊C / (c * tn n)⌋₊ : ℝ) := by exact_mod_cast hMge
    have hMn_le : (⌊C / (c * tn n)⌋₊ : ℝ) ≤ (n : ℝ) := by
      have h1 : ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) < (n : ℝ) :=
        (div_lt_one hn0).mp hMn
      nlinarith
    have hlog_le : Real.log (⌊C / (c * tn n)⌋₊ : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hMn_le
    have hloglog_le : Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) ≤
        Real.log (Real.log (n : ℝ) + 2) :=
      Real.log_le_log (by linarith [Real.log_nonneg hM1]) (by linarith)
    have hMle : (⌊C / (c * tn n)⌋₊ : ℝ) ≤ C / (c * tn n) :=
      Nat.floor_le (div_nonneg (by linarith) htn.1.le)
    have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hratio : (C / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) =
        (4 * C / (Real.pi * c)) / Real.log (n : ℝ) := by
      have h := log_div_tn_div_denom hn2
      have h1 : (C / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) =
          (C / (c * Real.log (n : ℝ))) *
            ((Real.log (n : ℝ) / tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) := by
        field_simp [hc.ne', hlogpos.ne', hdenpos.ne']
      rw [h1, h]
      ring
    have hlog2nn : 0 ≤ Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 := by
      have := Real.log_nonneg (show 1 ≤ Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2 by
        linarith [Real.log_nonneg hM1])
      linarith
    have hnum_le : (⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1) ≤
        (C / (c * tn n)) * (Real.log (Real.log (n : ℝ) + 2) + 1) :=
      mul_le_mul hMle (by linarith) hlog2nn (div_nonneg (by linarith) htn.1.le)
    calc (⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)
        ≤ (C / (c * tn n)) * (Real.log (Real.log (n : ℝ) + 2) + 1) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) :=
          div_le_div_of_nonneg_right hnum_le hdenpos.le
      _ = ((C / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) *
            (Real.log (Real.log (n : ℝ) + 2) + 1) := by ring
      _ = (4 * C / (Real.pi * c)) *
            ((Real.log (Real.log (n : ℝ) + 2) + 1) / Real.log (n : ℝ)) := by
          rw [hratio]; ring

lemma log_a_lower_pointwise {n M : ℕ} {t C : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hC2 : 2 ≤ C)
    (hM1 : 1 ≤ M) (hMn : M ≤ n) (hCM : C - 1 ≤ t * (M : ℝ)) (hMC : (M : ℝ) ≤ C / t)
    (hS_ok : G t + (M : ℝ) ^ 2 ≤ (n : ℝ)) :
    t * (G t - 3 * Real.exp (-(C - 1) / 2) * L1 (t / 2) - (2 * C ^ 2 + C + 2) / t ^ 2) +
      (F t - 3 * Real.exp (-(C - 1) / 2) * L (t / 2)) -
      (2 * (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1) + (2 * C + 4 * Real.sqrt C + 2) / t + 1) ≤
      Real.log (a n : ℝ) := by
  let u : ℕ → ℕ := fun m =>
    min (d (m + 1)) ⌊(((d (m + 1) : ℝ) + 1) *
      (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))))⌋₊
  let v : ℕ → ℕ := fun m =>
    ⌊(((d (m + 1) : ℝ) - 1) *
      Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))⌋₊
  let S : ℕ := ∑ m ∈ Finset.Ico 1 M, (m + 1) * (u m + v m)
  have hd1 : ∀ m : ℕ, 1 ≤ d (m + 1) := fun m =>
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.succ_ne_zero m⟩⟩
  have hxp : ∀ m : ℕ, 0 < Real.exp (-t * (m + 1 : ℝ)) := fun _ => Real.exp_pos _
  have hx1 : ∀ m : ℕ, Real.exp (-t * (m + 1 : ℝ)) < 1 := fun m =>
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hdiv_bound : ∀ m : ℕ,
      Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))) ≤ 1 / (t * (m + 1 : ℝ)) := by
    intro m
    have htm : 0 < t * (m + 1 : ℝ) := by positivity
    have hepos : 0 < Real.exp (t * (m + 1 : ℝ)) := Real.exp_pos _
    have hsub : t * (m + 1 : ℝ) ≤ Real.exp (t * (m + 1 : ℝ)) - 1 := by
      linarith [Real.add_one_le_exp (t * (m + 1 : ℝ))]
    have heq : Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))) =
        1 / (Real.exp (t * (m + 1 : ℝ)) - 1) := by
      rw [show -t * (m + 1 : ℝ) = -(t * (m + 1 : ℝ)) by ring, Real.exp_neg]
      field_simp [hepos.ne', (show Real.exp (t * (m + 1 : ℝ)) - 1 ≠ 0 by linarith)]
    rw [heq]
    exact one_div_le_one_div_of_le htm hsub
  have hu_bounds : ∀ m : ℕ,
      (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) - 1 ≤ (u m : ℝ) ∧
      (u m : ℝ) ≤ (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) + 1 := by
    intro m
    set p : ℝ := Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := div_le_one_of_le₀ (by linarith [hxp m]) (by positivity)
    constructor
    · by_cases hmin : d (m + 1) ≤ ⌊((d (m + 1) : ℝ) + 1) * p⌋₊
      · have hkeq : u m = d (m + 1) := min_eq_left hmin
        rw [hkeq]
        have : (d (m + 1) : ℝ) * p ≤ (d (m + 1) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg _)
        linarith
      · have hkeq : u m = ⌊((d (m + 1) : ℝ) + 1) * p⌋₊ := min_eq_right (le_of_not_ge hmin)
        rw [hkeq]
        have hlt : ((d (m + 1) : ℝ) + 1) * p < (⌊((d (m + 1) : ℝ) + 1) * p⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        linarith
    · have hle1 : (u m : ℝ) ≤ (⌊((d (m + 1) : ℝ) + 1) * p⌋₊ : ℝ) :=
        Nat.cast_le.mpr (min_le_right _ _)
      have hle2 : (⌊((d (m + 1) : ℝ) + 1) * p⌋₊ : ℝ) ≤ ((d (m + 1) : ℝ) + 1) * p :=
        Nat.floor_le (by positivity)
      linarith
  have hv_bounds : ∀ m : ℕ,
      (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) -
        1 / (t * (m + 1 : ℝ)) - 1 ≤ (v m : ℝ) ∧
      (v m : ℝ) ≤ (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) := by
    intro m
    set x : ℝ := Real.exp (-t * (m + 1 : ℝ))
    have h1x : 0 < 1 - x := by linarith [hx1 m]
    have hd_ge : (1 : ℝ) ≤ (d (m + 1) : ℝ) := by exact_mod_cast hd1 m
    have hnn : 0 ≤ ((d (m + 1) : ℝ) - 1) * x / (1 - x) := by
      apply div_nonneg (mul_nonneg (by linarith) (hxp m).le) h1x.le
    constructor
    · have hlt : ((d (m + 1) : ℝ) - 1) * x / (1 - x) < (v m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsub : ((d (m + 1) : ℝ) - 1) * x / (1 - x) =
          (d (m + 1) : ℝ) * (x / (1 - x)) - x / (1 - x) := by ring
      have hdb := hdiv_bound m
      linarith
    · have hle : (v m : ℝ) ≤ ((d (m + 1) : ℝ) - 1) * x / (1 - x) := Nat.floor_le hnn
      have hsub : ((d (m + 1) : ℝ) - 1) * x / (1 - x) =
          (d (m + 1) : ℝ) * (x / (1 - x)) - x / (1 - x) := by ring
      have hxn : 0 ≤ x / (1 - x) := div_nonneg (hxp m).le h1x.le
      linarith
  have hsum_lin : ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
    calc ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ)
        ≤ ∑ _m ∈ Finset.range M, (M : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          exact_mod_cast Finset.mem_range.mp hm
      _ = (M : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  have hIco_sub : Finset.Ico 1 M ⊆ Finset.range M := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    exact Finset.mem_range.mpr hm.2
  have hS_upper : (S : ℝ) ≤ G t + (M : ℝ) ^ 2 := by
    have h1 : (S : ℝ) ≤ ∑ m ∈ Finset.Ico 1 M,
        (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
            Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) +
          ((m + 1 : ℕ) : ℝ)) := by
      simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply Finset.sum_le_sum
      intro m _
      have hu := (hu_bounds m).2
      have hv := (hv_bounds m).2
      have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (show (u m : ℝ) + (v m : ℝ) ≤
          (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
            Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) + 1 by linarith) hm
      linarith
    rw [Finset.sum_add_distrib] at h1
    have hG_ge : ∑ m ∈ Finset.Ico 1 M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
          Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤ G t := by
      have hnn_g : ∀ m : ℕ, 0 ≤ ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
            Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) := fun m => by
        have h1 := hx1 m
        have h2 := hxp m
        exact mul_nonneg (by positivity) (add_nonneg (by positivity) (div_nonneg h2.le (by linarith)))
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun m : ℕ => ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
            Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))))
        hIco_sub (fun m _ _ => hnn_g m)
      have htsum := Summable.sum_le_tsum (Finset.range M) (fun m _ => hnn_g m) (summable_G ht0)
      exact hsub.trans htsum
    have hlin : ∑ m ∈ Finset.Ico 1 M, ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub (fun _ _ _ => by positivity)).trans hsum_lin
    linarith
  have hS_le_n : S ≤ n := by
    have hreal : (S : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hreal
  have hS_lower : G t - 3 * Real.exp (-(C - 1) / 2) * L1 (t / 2) - (2 * C ^ 2 + C + 2) / t ^ 2 ≤ (S : ℝ) := by
    have h1 : ∑ m ∈ Finset.Ico 1 M,
        (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
            Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) -
          1 / t - 2 * ((m + 1 : ℕ) : ℝ)) ≤ (S : ℝ) := by
      simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply Finset.sum_le_sum
      intro m _
      have hu := (hu_bounds m).1
      have hv := (hv_bounds m).1
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (show
          (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
            Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) -
          1 / (t * ((m : ℝ) + 1)) - 2 ≤ (u m : ℝ) + (v m : ℝ) by linarith) hm.le
      have hcancel : ((m : ℝ) + 1) * (1 / (t * ((m : ℝ) + 1))) = 1 / t := by
        field_simp [ht0.ne', hm.ne']
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
    have hsplit0 : ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
          Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) =
        (((0 : ℕ) + 1 : ℝ) * (d (0 + 1) : ℝ)) *
          (Real.exp (-t * ((0 : ℕ) + 1 : ℝ)) / (1 + Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) +
            Real.exp (-t * ((0 : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((0 : ℕ) + 1 : ℝ)))) +
        ∑ m ∈ Finset.Ico 1 M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))) +
            Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) := by
      have hset : Finset.range M = insert 0 (Finset.Ico 1 M) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hset, Finset.sum_insert (by simp)]
    have hg0 : (((0 : ℕ) + 1 : ℝ) * (d (0 + 1) : ℝ)) *
        (Real.exp (-t * ((0 : ℕ) + 1 : ℝ)) / (1 + Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) +
          Real.exp (-t * ((0 : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((0 : ℕ) + 1 : ℝ)))) ≤ 2 / t ^ 2 := by
      have hd_one : d 1 = 1 := by decide
      have h1_le : Real.exp (-t * ((0 : ℕ) + 1 : ℝ)) / (1 + Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [hxp 0]) (by positivity)
      have h2_le : Real.exp (-t * ((0 : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) ≤ 1 / t := by
        have := hdiv_bound 0
        simpa using this
      have ht2_1 : (1 : ℝ) ≤ 1 / t ^ 2 := by rw [one_le_div (sq_pos_of_pos ht0)]; nlinarith
      have ht2_2 : 1 / t ≤ 1 / t ^ 2 := by
        rw [div_le_div_iff₀ ht0 (sq_pos_of_pos ht0)]; nlinarith
      have hsimp : (((0 : ℕ) + 1 : ℝ) * (d (0 + 1) : ℝ)) = 1 := by
        simp [hd_one]
      rw [hsimp, one_mul]
      have h2eq : 2 / t ^ 2 = 1 / t ^ 2 + 1 / t ^ 2 := by ring
      linarith
    have htail := G_tail_le ht0 hC2 M hCM
    have hsum1 : ∑ _m ∈ Finset.Ico 1 M, (1 / t : ℝ) ≤ C / t ^ 2 := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hle : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      calc ((M - 1 : ℕ) : ℝ) * (1 / t) ≤ (M : ℝ) * (1 / t) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ (C / t) * (1 / t) := mul_le_mul_of_nonneg_right hMC (by positivity)
        _ = C / t ^ 2 := by ring
    have hsum2 : ∑ m ∈ Finset.Ico 1 M, 2 * ((m + 1 : ℕ) : ℝ) ≤ 2 * C ^ 2 / t ^ 2 := by
      rw [← Finset.mul_sum]
      have hlin : ∑ m ∈ Finset.Ico 1 M, ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub (fun _ _ _ => by positivity)).trans hsum_lin
      have hM2 : (M : ℝ) ^ 2 ≤ (C / t) ^ 2 :=
        sq_le_sq' (by linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M, show 0 ≤ C / t by positivity]) hMC
      calc 2 * ∑ m ∈ Finset.Ico 1 M, ((m + 1 : ℕ) : ℝ)
          ≤ 2 * (M : ℝ) ^ 2 := by linarith
        _ ≤ 2 * (C / t) ^ 2 := by linarith
        _ = 2 * C ^ 2 / t ^ 2 := by ring
    have hcomb : (2 * C ^ 2 + C + 2) / t ^ 2 = 2 * C ^ 2 / t ^ 2 + C / t ^ 2 + 2 / t ^ 2 := by ring
    linarith
  have ha_ge := prod_choose_le_a n M u v hMn hM1 (fun m _ => min_le_left _ _) hS_le_n
  let nb_den : ℕ → ℝ := fun m =>
    2 * (2 * (d (m + 1) : ℝ) * Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))) + 1)
  have hnb_pos : ∀ m : ℕ, 0 < nb_den m := by
    intro m
    simp only [nb_den]
    have h1x : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith [hx1 m]
    have hnn : 0 ≤ 2 * (d (m + 1) : ℝ) * Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))) :=
      div_nonneg (by positivity) h1x.le
    linarith
  have hrat_pos : ∀ m : ℕ,
      0 < (1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ))) := fun m =>
    div_pos (by linarith [hxp m]) (by linarith [hx1 m])
  let term : ℕ → ℝ := fun m =>
    ((1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ^ d (m + 1) *
      Real.exp (t * (m + 1 : ℝ) * ((u m : ℝ) + (v m : ℝ))) /
      (((d (m + 1) : ℝ) + 1) * nb_den m)
  have hterm_pos : ∀ m : ℕ, 0 < term m := fun m =>
    div_pos (mul_pos (pow_pos (hrat_pos m) _) (Real.exp_pos _))
      (mul_pos (by positivity) (hnb_pos m))
  have hterm_ge : ∀ m ∈ Finset.Ico 1 M,
      term m ≤ (Nat.choose (d (m + 1)) (u m) : ℝ) * (Nat.choose (v m + d (m + 1) - 1) (v m) : ℝ) := by
    intro m _
    set x : ℝ := Real.exp (-t * (m + 1 : ℝ))
    have hxpos : 0 < x := hxp m
    have hxlt1 : x < 1 := hx1 m
    have h1x : 0 < 1 - x := by linarith
    have hbm := binomial_mode_ineq (d (m + 1)) hxpos
    have hnbm := neg_binomial_mode_ineq (d (m + 1)) (hd1 m) hxpos hxlt1
    have hnbm_nn : 0 ≤ (1 - x)⁻¹ ^ d (m + 1) / (2 * (2 * (d (m + 1) : ℝ) * x / (1 - x) + 1)) :=
      div_nonneg (pow_nonneg (inv_nonneg.mpr h1x.le) _) (hnb_pos m).le
    have hmul1 := mul_le_mul hbm hnbm hnbm_nn (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul1
      (Real.exp_pos (t * (m + 1 : ℝ) * ((u m : ℝ) + (v m : ℝ)))).le
    have hcancel : x ^ u m * x ^ v m * Real.exp (t * (m + 1 : ℝ) * ((u m : ℝ) + (v m : ℝ))) = 1 := by
      simp only [x]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      have h0 : (u m : ℝ) * (-t * (m + 1 : ℝ)) + (v m : ℝ) * (-t * (m + 1 : ℝ)) +
          t * (m + 1 : ℝ) * ((u m : ℝ) + (v m : ℝ)) = 0 := by ring
      rw [h0, Real.exp_zero]
    have hrhs_eq : (Nat.choose (d (m + 1)) (u m) : ℝ) * x ^ u m *
        ((Nat.choose (v m + d (m + 1) - 1) (v m) : ℝ) * x ^ v m) *
        Real.exp (t * (m + 1 : ℝ) * ((u m : ℝ) + (v m : ℝ))) =
        (Nat.choose (d (m + 1)) (u m) : ℝ) * (Nat.choose (v m + d (m + 1) - 1) (v m) : ℝ) := by
      calc _ = (Nat.choose (d (m + 1)) (u m) : ℝ) * (Nat.choose (v m + d (m + 1) - 1) (v m) : ℝ) *
            (x ^ u m * x ^ v m * Real.exp (t * (m + 1 : ℝ) * ((u m : ℝ) + (v m : ℝ)))) := by ring
        _ = _ := by rw [hcancel, mul_one]
    have hlhs_eq : (1 + x) ^ d (m + 1) / ((d (m + 1) : ℝ) + 1) *
        ((1 - x)⁻¹ ^ d (m + 1) / (2 * (2 * (d (m + 1) : ℝ) * x / (1 - x) + 1))) *
        Real.exp (t * (m + 1 : ℝ) * ((u m : ℝ) + (v m : ℝ))) = term m := by
      simp only [term, nb_den]
      rw [div_pow, inv_pow]
      have hdpos : ((d (m + 1) : ℝ) + 1) ≠ 0 := by positivity
      have hnbne : (2 * (2 * (d (m + 1) : ℝ) * x / (1 - x) + 1)) ≠ 0 := (hnb_pos m).ne'
      simp only [x] at hnbne ⊢
      field_simp [hdpos, hnbne]
    linarith
  have hprod_ge : (∏ m ∈ Finset.Ico 1 M, term m) ≤ (a n : ℝ) := by
    have h1 : (∏ m ∈ Finset.Ico 1 M, term m) ≤ ∏ m ∈ Finset.Ico 1 M,
        ((Nat.choose (d (m + 1)) (u m) : ℝ) * (Nat.choose (v m + d (m + 1) - 1) (v m) : ℝ)) :=
      Finset.prod_le_prod (fun m _ => (hterm_pos m).le) hterm_ge
    have h2 : (∏ m ∈ Finset.Ico 1 M,
        ((Nat.choose (d (m + 1)) (u m) : ℝ) * (Nat.choose (v m + d (m + 1) - 1) (v m) : ℝ))) ≤ (a n : ℝ) := by
      exact_mod_cast ha_ge
    exact h1.trans h2
  have hprod_pos : 0 < ∏ m ∈ Finset.Ico 1 M, term m :=
    Finset.prod_pos (fun m _ => hterm_pos m)
  have hlog_ge := Real.log_le_log hprod_pos hprod_ge
  rw [Real.log_prod (fun m _ => (hterm_pos m).ne')] at hlog_ge
  have hlog_expand : (∑ m ∈ Finset.Ico 1 M, Real.log (term m)) =
      t * (S : ℝ) +
      (∑ m ∈ Finset.Ico 1 M, (d (m + 1) : ℝ) *
        Real.log ((1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ))))) -
      (∑ m ∈ Finset.Ico 1 M, Real.log ((d (m + 1) : ℝ) + 1)) -
      (∑ m ∈ Finset.Ico 1 M, Real.log (nb_den m)) := by
    have hterm_log : ∀ m ∈ Finset.Ico 1 M,
        Real.log (term m) =
        t * (((m + 1 : ℕ) : ℝ) * ((u m : ℝ) + (v m : ℝ))) +
          (d (m + 1) : ℝ) *
            Real.log ((1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ)))) -
          Real.log ((d (m + 1) : ℝ) + 1) -
          Real.log (nb_den m) := by
      intro m _
      simp only [term]
      rw [Real.log_div (mul_pos (pow_pos (hrat_pos m) _) (Real.exp_pos _)).ne'
            (mul_pos (by positivity) (hnb_pos m)).ne',
          Real.log_mul (pow_pos (hrat_pos m) _).ne' (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (hnb_pos m).ne',
          Real.log_pow, Real.log_exp]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm_log, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 3
    simp [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_add]
  rw [hlog_expand] at hlog_ge
  have hF_split : ∑ m ∈ Finset.range M, (d (m + 1) : ℝ) *
      Real.log ((1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ)))) =
      (d (0 + 1) : ℝ) * Real.log ((1 + Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) /
        (1 - Real.exp (-t * ((0 : ℕ) + 1 : ℝ)))) +
      ∑ m ∈ Finset.Ico 1 M, (d (m + 1) : ℝ) *
        Real.log ((1 + Real.exp (-t * (m + 1 : ℝ))) / (1 - Real.exp (-t * (m + 1 : ℝ)))) := by
    have hset : Finset.range M = insert 0 (Finset.Ico 1 M) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_insert (by simp)]
  have hf0_le : (d (0 + 1) : ℝ) * Real.log ((1 + Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) /
      (1 - Real.exp (-t * ((0 : ℕ) + 1 : ℝ)))) ≤ 2 / t + 1 := by
    have hd_one : d (0 + 1) = 1 := by decide
    rw [hd_one, Nat.cast_one, one_mul]
    have h1 : Real.log ((1 + Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) /
        (1 - Real.exp (-t * ((0 : ℕ) + 1 : ℝ)))) ≤
        (1 + Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) / (1 - Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) - 1 :=
      Real.log_le_sub_one_of_pos (hrat_pos 0)
    have h2 : (1 + Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) / (1 - Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) - 1 =
        2 * (Real.exp (-t * ((0 : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((0 : ℕ) + 1 : ℝ)))) := by
      set u0 : ℝ := Real.exp (-t * ((0 : ℕ) + 1 : ℝ))
      have hne : 1 - u0 ≠ 0 := by linarith [hx1 0]
      field_simp [hne]
      ring
    have h3 : Real.exp (-t * ((0 : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((0 : ℕ) + 1 : ℝ))) ≤ 1 / t := by
      have := hdiv_bound 0
      simpa using this
    have h2t : 2 * (1 / t) = 2 / t := by ring
    linarith
  have hF_tail := F_tail_le ht0 hC2 M hCM
  have hdiv_log : ∑ m ∈ Finset.Ico 1 M, Real.log ((d (m + 1) : ℝ) + 1) ≤
      (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun m : ℕ => Real.log ((d (m + 1) : ℝ) + 1)) hIco_sub (fun m _ _ =>
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (d (m + 1) : ℝ) from Nat.cast_nonneg _]))
    exact hsub.trans (sum_log_divisors_le M hM1)
  have hnb_log : ∑ m ∈ Finset.Ico 1 M, Real.log (nb_den m) ≤
      (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1) + (2 * C + 4 * Real.sqrt C) / t := by
    have hterm_le : ∀ m ∈ Finset.Ico 1 M,
        Real.log (nb_den m) ≤
        2 + Real.log ((d (m + 1) : ℝ) + 1) + 2 / Real.sqrt (t * ((m + 1 : ℕ) : ℝ)) := by
      intro m _
      have hdb := hdiv_bound m
      have h1 : nb_den m ≤
          4 * ((d (m + 1) : ℝ) + 1) * (1 + 1 / (t * ((m + 1 : ℕ) : ℝ))) := by
        simp only [nb_den]
        have hpos_d : (0 : ℝ) ≤ (d (m + 1) : ℝ) := Nat.cast_nonneg _
        have hpos_t : (0 : ℝ) ≤ 1 / (t * ((m + 1 : ℕ) : ℝ)) := by positivity
        have hdb' : (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤
            (d (m + 1) : ℝ) * (1 / (t * ((m + 1 : ℕ) : ℝ))) := by
          push_cast
          exact mul_le_mul_of_nonneg_left hdb hpos_d
        have hmul_eq : 2 * (d (m + 1) : ℝ) * Real.exp (-t * (m + 1 : ℝ)) /
            (1 - Real.exp (-t * (m + 1 : ℝ))) =
            2 * ((d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))) := by ring
        nlinarith
      have hlog1 := Real.log_le_log (hnb_pos m) h1
      have hlog_rhs : Real.log (4 * ((d (m + 1) : ℝ) + 1) * (1 + 1 / (t * ((m + 1 : ℕ) : ℝ)))) =
          Real.log (4 : ℝ) + Real.log ((d (m + 1) : ℝ) + 1) +
            Real.log (1 + 1 / (t * ((m + 1 : ℕ) : ℝ))) := by
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity)]
      have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
        have he2 : (4 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at h
          linarith
        calc Real.log (4 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) he2
          _ = 2 := Real.log_exp 2
      have hlog_sqrt : Real.log (1 + 1 / (t * ((m + 1 : ℕ) : ℝ))) ≤
          2 / Real.sqrt (t * ((m + 1 : ℕ) : ℝ)) := by
        have h := log_one_add_le_two_sqrt (show (0 : ℝ) ≤ 1 / (t * ((m + 1 : ℕ) : ℝ)) by positivity)
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h
        have hmul : 2 * (1 / Real.sqrt (t * ((m + 1 : ℕ) : ℝ))) = 2 / Real.sqrt (t * ((m + 1 : ℕ) : ℝ)) := by ring
        linarith
      linarith
    have hsum1 := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum1
    have hpart1 : ∑ _m ∈ Finset.Ico 1 M, (2 : ℝ) ≤ 2 * C / t := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hle : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      have h2C : 2 * C / t = (C / t) * 2 := by ring
      linarith
    have hpart3 : ∑ m ∈ Finset.Ico 1 M, 2 / Real.sqrt (t * ((m + 1 : ℕ) : ℝ)) ≤
        4 * Real.sqrt C / t := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun m : ℕ => 2 / Real.sqrt (t * ((m + 1 : ℕ) : ℝ))) hIco_sub
        (fun m _ _ => div_nonneg (by norm_num) (Real.sqrt_nonneg _))
      have hfac : ∑ m ∈ Finset.range M, 2 / Real.sqrt (t * ((m + 1 : ℕ) : ℝ)) =
          (2 / Real.sqrt t) * ∑ m ∈ Finset.range M, (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [Real.sqrt_mul ht0.le]
        ring
      have hinv := sum_inv_sqrt_le M
      have hsqrtM : Real.sqrt (M : ℝ) ≤ Real.sqrt C / Real.sqrt t := by
        calc Real.sqrt (M : ℝ) ≤ Real.sqrt (C / t) := Real.sqrt_le_sqrt hMC
          _ = Real.sqrt C / Real.sqrt t := Real.sqrt_div (by linarith) t
      have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
      calc ∑ m ∈ Finset.Ico 1 M, 2 / Real.sqrt (t * ((m + 1 : ℕ) : ℝ))
          ≤ ∑ m ∈ Finset.range M, 2 / Real.sqrt (t * ((m + 1 : ℕ) : ℝ)) := hsub
        _ = (2 / Real.sqrt t) * ∑ m ∈ Finset.range M, (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) := hfac
        _ ≤ (2 / Real.sqrt t) * (2 * Real.sqrt (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ (2 / Real.sqrt t) * (2 * (Real.sqrt C / Real.sqrt t)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4 * Real.sqrt C / (Real.sqrt t * Real.sqrt t) := by ring
        _ = 4 * Real.sqrt C / t := by rw [hsqt]
    have hcomb : (2 * C + 4 * Real.sqrt C) / t = 2 * C / t + 4 * Real.sqrt C / t := by ring
    linarith
  have htS : t * (G t - 3 * Real.exp (-(C - 1) / 2) * L1 (t / 2) - (2 * C ^ 2 + C + 2) / t ^ 2) ≤
      t * (S : ℝ) := mul_le_mul_of_nonneg_left hS_lower ht0.le
  have hcomb2 : (2 * C + 4 * Real.sqrt C + 2) / t = (2 * C + 4 * Real.sqrt C) / t + 2 / t := by ring
  linarith

lemma eventually_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.pi - ε < Real.log (a n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) := by
  let η : ℝ := min (1 / 4) (ε / (4 * Real.pi))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hηε : η ≤ ε / (4 * Real.pi) := min_le_right _ _
  let c : ℝ := 1 + η
  have hc0 : 0 < c := by simp only [c]; linarith
  have hc1 : 1 < c := by simp only [c]; linarith
  let C : ℝ := 1 + 2 * Real.log (100 / min ε 1) + 4
  have hC2 : 2 ≤ C := by
    have hmin : 0 < min ε 1 := lt_min hε one_pos
    have h1 : 1 ≤ 100 / min ε 1 := by rw [one_le_div hmin]; linarith [min_le_right ε 1]
    have h2 : 0 ≤ Real.log (100 / min ε 1) := Real.log_nonneg h1
    simp only [C]; linarith
  have hC1 : 1 ≤ C := by linarith
  have hC_exp : Real.exp (-(C - 1) / 2) ≤ min ε 1 / 100 := by
    have hmin : 0 < min ε 1 := lt_min hε one_pos
    have harg : -(C - 1) / 2 = -Real.log (100 / min ε 1) - 2 := by simp only [C]; ring
    rw [harg, Real.exp_sub, Real.exp_neg, Real.exp_log (by positivity)]
    have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have h1 : (100 / min ε 1)⁻¹ = min ε 1 / 100 := by field_simp
    rw [h1]
    exact div_le_self (by positivity) he2
  let L_main : ℝ := Real.pi / c -
    3 * Real.exp (-(C - 1) / 2) * (c * (Real.pi / 2) * (16 / (Real.pi ^ 2 * c ^ 2)) +
      4 / (Real.pi * c))
  have hL_main_gt : Real.pi - ε < L_main := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : Real.pi - ε / 4 ≤ Real.pi / c := by
      have hdiff : Real.pi - Real.pi / c = Real.pi * η / c := by
        simp only [c]; field_simp [hc0.ne']; ring
      have hle : Real.pi * η / c ≤ Real.pi * η := div_le_self (by positivity) hc1.le
      have hle2 : Real.pi * η ≤ ε / 4 := by
        have h := mul_le_mul_of_nonneg_left hηε Real.pi_pos.le
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi] at h ⊢
        linarith
      linarith
    have hcoef : c * (Real.pi / 2) * (16 / (Real.pi ^ 2 * c ^ 2)) + 4 / (Real.pi * c) =
        12 / (Real.pi * c) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hc0.ne']
      ring
    have hcoef_le : 12 / (Real.pi * c) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hexp_le : 3 * Real.exp (-(C - 1) / 2) * (12 / (Real.pi * c)) ≤ 12 * (ε / 100) := by
      have h2 : Real.exp (-(C - 1) / 2) ≤ ε / 100 :=
        hC_exp.trans (div_le_div_of_nonneg_right (min_le_left ε 1) (by norm_num))
      calc 3 * Real.exp (-(C - 1) / 2) * (12 / (Real.pi * c))
          ≤ 3 * (ε / 100) * 4 := mul_le_mul (by linarith) hcoef_le (by positivity) (by positivity)
        _ = 12 * (ε / 100) := by ring
    simp only [L_main]
    rw [hcoef]
    linarith
  have hS_upper_lim : Tendsto (fun n : ℕ =>
      G (c * tn n) / (n : ℝ) + ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ))
      atTop (nhds (1 / c ^ 2)) := by
    simpa using (tendsto_G_div_n hc0).add (tendsto_M2_div_n hc0 hC1)
  have hS_lt1 : 1 / c ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have h1_denom : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2))
      atTop (nhds 0) := by
    apply tendsto_const_nhds.div_atTop
    have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ) / 2) atTop atTop := by
      have h := tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlogn
      simpa [div_eq_mul_inv] using h.atTop_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    exact Filter.tendsto_atTop_mono (fun n => le_rfl) (Real.tendsto_sqrt_atTop.comp hmul)
  have hmain_lim : Tendsto (fun n : ℕ =>
      c * (Real.pi / 2) *
        (G (c * tn n) / (n : ℝ) - 3 * Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
          (2 * C ^ 2 + C + 2) * ((1 / (c * tn n) ^ 2) / (n : ℝ))) +
      (F (c * tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) -
        3 * Real.exp (-(C - 1) / 2) * (L (c * tn n / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2))) -
      (2 * ((⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1) /
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) +
        (2 * C + 4 * Real.sqrt C + 2) * ((1 / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) +
        1 / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)))
      atTop (nhds L_main) := by
    have h1 := (((tendsto_G_div_n hc0).sub ((tendsto_L1_half_div_n hc0).const_mul (3 * Real.exp (-(C - 1) / 2)))).sub
      ((tendsto_inv_t2_div_n hc0).const_mul (2 * C ^ 2 + C + 2))).const_mul (c * (Real.pi / 2))
    have h2 := (tendsto_F_c_div_denom hc0).sub
      ((tendsto_L_half_div_denom hc0).const_mul (3 * Real.exp (-(C - 1) / 2)))
    have h3 := (((tendsto_err_div_denom hc0 hC1).const_mul 2).add
      ((tendsto_inv_t_div_denom hc0).const_mul (2 * C + 4 * Real.sqrt C + 2))).add h1_denom
    have h4 := (h1.add h2).sub h3
    have hval : c * (Real.pi / 2) *
        (1 / c ^ 2 - 3 * Real.exp (-(C - 1) / 2) * (16 / (Real.pi ^ 2 * c ^ 2)) -
          (2 * C ^ 2 + C + 2) * 0) +
        (Real.pi / (2 * c) - 3 * Real.exp (-(C - 1) / 2) * (4 / (Real.pi * c))) -
        (2 * 0 + (2 * C + 4 * Real.sqrt C + 2) * 0 + 0) = L_main := by
      simp only [L_main]
      field_simp [hc0.ne']
      ring
    rwa [hval] at h4
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc0).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (C / 2) by positivity)),
    hS_upper_lim.eventually (Iio_mem_nhds hS_lt1),
    (tendsto_M2_div_n hc0 hC1).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hmain_lim.eventually (Ioi_mem_nhds hL_main_gt)] with n hn2 htn hS_bound hMn_bound hmain_gt
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < c * tn n := htn.1
  have ht1 : c * tn n ≤ 1 := (lt_of_lt_of_le htn.2 (min_le_left _ _)).le
  have htC : c * tn n < C / 2 := lt_of_lt_of_le htn.2 (min_le_right _ _)
  let M : ℕ := ⌊C / (c * tn n)⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div ht0]; linarith)
  have hMC : (M : ℝ) ≤ C / (c * tn n) := Nat.floor_le (by positivity)
  have hCM : C - 1 ≤ (c * tn n) * (M : ℝ) := by
    have hlt : C / (c * tn n) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : C < (c * tn n) * ((M : ℝ) + 1) := by rwa [div_lt_iff₀ ht0, mul_comm] at hlt
    linarith
  have hMn : M ≤ n := by
    have h1 : ((M : ℝ) ^ 2 + (M : ℝ)) < (n : ℝ) := (div_lt_one hn0).mp hMn_bound
    have h2 : (M : ℝ) ≤ (n : ℝ) := by nlinarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
    exact_mod_cast h2
  have hS_ok : G (c * tn n) + (M : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h := mul_lt_mul_of_pos_right hS_bound hn0
    rw [add_mul, div_mul_cancel₀ _ hn0.ne', div_mul_cancel₀ _ hn0.ne', one_mul] at h
    linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hpt := log_a_lower_pointwise ht0 ht1 hC2 hM1 hMn hCM hMC hS_ok
  have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hdiv := div_le_div_of_nonneg_right hpt hdenpos.le
  have hct_den : (c * tn n) * (n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) =
      c * (Real.pi / 2) := by
    rw [mul_assoc, mul_div_assoc, tn_mul_n_div_denom hn2]
  have hfirst : c * (Real.pi / 2) *
      (G (c * tn n) / (n : ℝ) - 3 * Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
        (2 * C ^ 2 + C + 2) * ((1 / (c * tn n) ^ 2) / (n : ℝ))) =
      (c * tn n) * (G (c * tn n) - 3 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) -
        (2 * C ^ 2 + C + 2) / (c * tn n) ^ 2) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) := by
    rw [← hct_den]
    field_simp [hn0.ne', hdenpos.ne', ht0.ne']
  have hsplit : ((c * tn n) * (G (c * tn n) - 3 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) -
        (2 * C ^ 2 + C + 2) / (c * tn n) ^ 2) +
      (F (c * tn n) - 3 * Real.exp (-(C - 1) / 2) * L (c * tn n / 2)) -
      (2 * (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1) +
        (2 * C + 4 * Real.sqrt C + 2) / (c * tn n) + 1)) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) =
      (c * tn n) * (G (c * tn n) - 3 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) -
        (2 * C ^ 2 + C + 2) / (c * tn n) ^ 2) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) +
      (F (c * tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) -
        3 * Real.exp (-(C - 1) / 2) * (L (c * tn n / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2))) -
      (2 * ((M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1) /
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) +
        (2 * C + 4 * Real.sqrt C + 2) * ((1 / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) +
        1 / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) := by ring
  linarith

lemma tendsto_log_a_div_sqrt :
    Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2))
      atTop (nhds Real.pi) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_upper ε hε, eventually_lower ε hε] with n hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.S_oeis_a301554.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a301554.main := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h := OMA.S_oeis_a301554.Proof.tendsto_log_a_div_sqrt.div_const Real.pi
    rw [div_self Real.pi_pos.ne'] at h
    refine h.congr fun n => ?_
    simp only [Pi.div_apply]
    ring
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    exact (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne'
