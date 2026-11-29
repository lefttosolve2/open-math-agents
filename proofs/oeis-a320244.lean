import OMAStatements.S_oeis_a320244

/-!
# Proof of oeis-a320244

We prove that the logarithmic asymptotic of `a n`, the coefficient of `x^n` in
`Prod_{m=1}^{n} ((1 + x^m)^2 / (1 - x^m))^d(m)`, satisfies
`log (a n) ~ pi * sqrt (2 * n * log n / 3)` as `n -> infinity`.

The proof is purely real and elementary:
1. We establish explicit bounds on the divisor-weighted Lambert sums
   `L(s) = sum_{m >= 1} d(m) exp(-s m)` and
   `L1(s) = sum_{m >= 1} m d(m) exp(-s m)` for `0 < s <= 1 / 2`.
2. Using finite alternating brackets for `log (1 + u)` and `u / (1 + u)` together with
   `sum_{j >= 1} (-1)^(j - 1) / j^2 = pi^2 / 12`, we obtain the `t -> 0+` asymptotics of
   `F(t) = sum_{m >= 1} d(m) log (1 + exp(-t m))` and
   `G(t) = sum_{m >= 1} m d(m) exp(-t m) / (1 + exp(-t m))`.
3. Using the doubling identities `H(t) = F(t) + H(2 t)` and `G_neg(t) = G(t) + 2 G_neg(2 t)`
   together with uniform upper bounds from `L` and `L1`, we obtain the `t -> 0+` asymptotics of
   `H(t) = sum_{m >= 1} d(m) (-log (1 - exp(-t m)))` and
   `G_neg(t) = sum_{m >= 1} m d(m) exp(-t m) / (1 - exp(-t m))`.
4. Truncating `geom m` to a polynomial of degree at most `n` and evaluating at `x = exp(-t_n)`
   with `t_n = pi * sqrt (log n / (6 * n))` gives the Rankin upper bound.
5. For any `eta > 0` and large `C > 0`, picking the binomial mode `k_m` in `(1 + x^m)^(2 d(m))`
   and the negative-binomial mode `j_m` in `(geom m)^d(m)` for `1 <= m <= floor (C / t)` at
   `t = (1 + eta) * t_n`, and absorbing the remainder `n - S` into `geom 1`, gives a single-term
   lower bound matching the upper bound as `eta -> 0+` and `C -> infinity`.
-/

namespace OMA.S_oeis_a320244.Proof

open Filter Topology BigOperators

/-- Number of divisors of a natural number. -/
def d (m : ℕ) : ℕ := m.divisors.card

/-! ### Section 1: Elementary real analysis lemmas -/

lemma deriv_alt_log_aux (J : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt
      (fun u => Real.log (1 + u) -
        ∑ j ∈ Finset.range J, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
      ((-x) ^ J / (1 + x)) x := by
  have h1x : 0 < 1 + x := by linarith
  have hlog : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + x)) x := by
    have h := (hasDerivAt_id x).const_add (1 : ℝ)
    simpa [one_div] using h.log h1x.ne'
  have hsum : HasDerivAt
      (fun u => ∑ j ∈ Finset.range J, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
      (∑ j ∈ Finset.range J, (-x) ^ j) x := by
    have hterm : ∀ j ∈ Finset.range J,
        HasDerivAt (fun u => (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) ((-x) ^ j) x := by
      intro j _
      have hp : HasDerivAt (fun u : ℝ => u ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * x ^ j) x := by
        simpa using hasDerivAt_pow (j + 1) x
      have hm := (hp.const_mul ((-1 : ℝ) ^ j)).div_const ((j + 1 : ℕ) : ℝ)
      have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      refine hm.congr_deriv ?_
      have hneg : (-x) ^ j = (-1 : ℝ) ^ j * x ^ j := by rw [← mul_pow]; simp
      rw [hneg]
      field_simp [hne]
    simpa using HasDerivAt.fun_sum hterm
  refine (hlog.sub hsum).congr_deriv ?_
  have hgeom : (∑ j ∈ Finset.range J, (-x) ^ j) * (1 + x) = 1 - (-x) ^ J := by
    have h := geom_sum_mul (-x) J
    linarith
  rw [eq_div_iff h1x.ne', sub_mul, one_div_mul_cancel h1x.ne', hgeom]
  ring

lemma sum_alt_le_log_one_add (K : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ j ∈ Finset.range (2 * K), (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ≤
      Real.log (1 + u) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) -
    ∑ j ∈ Finset.range (2 * K), (-1 : ℝ) ^ j * x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      exact (deriv_alt_log_aux (2 * K) x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (deriv_alt_log_aux (2 * K) x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(deriv_alt_log_aux (2 * K) x hx.le).deriv]
      have h1x : 0 < 1 + x := by linarith [hx.out]
      have hpow : 0 ≤ (-x) ^ (2 * K) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg (-x)) K
      exact div_nonneg hpow h1x.le
  have hle : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  rw [hf0] at hle
  linarith [hle]

lemma log_one_add_le_sum_alt (K : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤
      ∑ j ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) -
    ∑ j ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ j * x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro x hx
      exact (deriv_alt_log_aux (2 * K + 1) x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (deriv_alt_log_aux (2 * K + 1) x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(deriv_alt_log_aux (2 * K + 1) x hx.le).deriv]
      have h1x : 0 < 1 + x := by linarith [hx.out]
      have hpow : (-x) ^ (2 * K + 1) ≤ 0 := by
        rw [pow_succ, pow_mul]
        have hsq : 0 ≤ ((-x) ^ 2) ^ K := pow_nonneg (sq_nonneg (-x)) K
        have hneg : -x ≤ 0 := by linarith [hx.out]
        exact mul_nonpos_of_nonneg_of_nonpos hsq hneg
      exact div_nonpos_of_nonpos_of_nonneg hpow h1x.le
  have hle : f u ≤ f 0 := hanti (Set.mem_Ici.mpr le_rfl) hu hu
  rw [hf0] at hle
  linarith [hle]

lemma sum_alt_le_div_one_add (K : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ j ∈ Finset.range (2 * K), (-1 : ℝ) ^ j * u ^ (j + 1) ≤ u / (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hgeom : (∑ j ∈ Finset.range (2 * K), (-u) ^ j) * (1 + u) = 1 - (-u) ^ (2 * K) := by
    have h := geom_sum_mul (-u) (2 * K)
    linarith
  have hsum : ∑ j ∈ Finset.range (2 * K), (-1 : ℝ) ^ j * u ^ (j + 1) =
      u * ∑ j ∈ Finset.range (2 * K), (-u) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hneg : (-u) ^ j = (-1 : ℝ) ^ j * u ^ j := by rw [← mul_pow]; simp
    rw [pow_succ, hneg]
    ring
  rw [hsum, le_div_iff₀ h1u, mul_assoc, hgeom]
  have hpow : 0 ≤ (-u) ^ (2 * K) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg (-u)) K
  nlinarith

lemma div_one_add_le_sum_alt (K : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ≤ ∑ j ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ j * u ^ (j + 1) := by
  have h1u : 0 < 1 + u := by linarith
  have hgeom : (∑ j ∈ Finset.range (2 * K + 1), (-u) ^ j) * (1 + u) =
      1 - (-u) ^ (2 * K + 1) := by
    have h := geom_sum_mul (-u) (2 * K + 1)
    linarith
  have hsum : ∑ j ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ j * u ^ (j + 1) =
      u * ∑ j ∈ Finset.range (2 * K + 1), (-u) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hneg : (-u) ^ j = (-1 : ℝ) ^ j * u ^ j := by rw [← mul_pow]; simp
    rw [pow_succ, hneg]
    ring
  rw [hsum, div_le_iff₀ h1u, mul_assoc, hgeom]
  have hpow : (-u) ^ (2 * K + 1) ≤ 0 := by
    rw [pow_succ, pow_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg (-u)) K) (by linarith)
  nlinarith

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

lemma tendsto_sum_inv_sq_succ :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) := by
  have h := hasSum_zeta_two.tendsto_sum_nat
  have hshift : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) := h.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun N => ?_
  rw [Finset.sum_range_succ']
  simp

lemma tendsto_alt_zeta_two_even :
    Tendsto (fun K : ℕ => ∑ j ∈ Finset.range (2 * K),
        (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 12)) := by
  have h1 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (2 * K), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) :=
    tendsto_sum_inv_sq_succ.comp (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2))
  have h2 : Tendsto (fun K : ℕ => (1 / 2 : ℝ) *
        ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)
      atTop (nhds ((1 / 2 : ℝ) * (Real.pi ^ 2 / 6))) :=
    tendsto_sum_inv_sq_succ.const_mul (1 / 2 : ℝ)
  have hsub := h1.sub h2
  have hval : Real.pi ^ 2 / 6 - 1 / 2 * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 12 := by ring
  rw [hval] at hsub
  refine hsub.congr fun K => ?_
  induction K with
  | zero => simp
  | succ K ih =>
    have h2k : 2 * (K + 1) = 2 * K + 2 := by ring
    rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * K) = 1 := by simp [pow_mul]
    have hodd : (-1 : ℝ) ^ (2 * K + 1) = -1 := by simp [pow_succ, pow_mul]
    have hcast : ((2 * K + 1 + 1 : ℕ) : ℝ) = 2 * ((K + 1 : ℕ) : ℝ) := by push_cast; ring
    have hterm : (1 : ℝ) / ((2 * K + 1 + 1 : ℕ) : ℝ) ^ 2 -
        1 / 2 * (1 / ((K + 1 : ℕ) : ℝ) ^ 2) =
        (-1 : ℝ) / ((2 * K + 1 + 1 : ℕ) : ℝ) ^ 2 := by
      rw [hcast]
      ring
    rw [heven, hodd]
    linarith [ih, hterm]

lemma tendsto_alt_zeta_two_odd :
    Tendsto (fun K : ℕ => ∑ j ∈ Finset.range (2 * K + 1),
        (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 12)) := by
  have htail : Tendsto (fun K : ℕ => (-1 : ℝ) ^ (2 * K) / ((2 * K + 1 : ℕ) : ℝ) ^ 2)
      atTop (nhds 0) := by
    have h0 : Tendsto (fun K : ℕ => (1 : ℝ) / ((2 * K + 1 : ℕ) : ℝ) ^ 2) atTop (nhds 0) := by
      apply tendsto_const_nhds.div_atTop
      have hlin : Tendsto (fun K : ℕ => ((2 * K + 1 : ℕ) : ℝ)) atTop atTop := by
        exact tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_mono (fun K => Nat.le_add_right _ 1)
            (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2)))
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    refine h0.congr fun K => ?_
    simp [pow_mul]
  have h := tendsto_alt_zeta_two_even.add htail
  rw [add_zero] at h
  refine h.congr fun K => ?_
  rw [Finset.sum_range_succ]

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

/-- Log-generating function `F(t) = sum_{m >= 1} d(m) log (1 + exp(-t m))`. -/
noncomputable def F (t : ℝ) : ℝ :=
  ∑' m : ℕ, (d (m + 1) : ℝ) * Real.log (1 + Real.exp (-t * (m + 1 : ℝ)))

/-- Mean-value sum `G(t) = sum_{m >= 1} m d(m) exp(-t m) / (1 + exp(-t m))`. -/
noncomputable def G (t : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
    (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))))

lemma summable_F {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => (d (m + 1) : ℝ) * Real.log (1 + Real.exp (-t * (m + 1 : ℝ)))) := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (summable_L ht)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [Real.exp_pos (-t * (m + 1 : ℝ))]))
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-t * (m + 1 : ℝ)) by positivity)
    linarith

lemma summable_G {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
      (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))))) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (summable_L1 ht)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-t * (m + 1 : ℝ))])

lemma F_ge_sum_alt (K : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j ∈ Finset.range (2 * K),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) ≤ F t := by
  have hts : ∀ j ∈ Finset.range (2 * K),
      Summable (fun m : ℕ => ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) *
        ((d (m + 1) : ℝ) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) := by
    intro j _
    exact (summable_L (by positivity)).mul_left _
  have hsum : ∑ j ∈ Finset.range (2 * K),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) =
      ∑' m : ℕ, ∑ j ∈ Finset.range (2 * K),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) *
          ((d (m + 1) : ℝ) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ))) := by
    rw [Summable.tsum_finsetSum hts]
    apply Finset.sum_congr rfl
    intro j _
    unfold L
    rw [tsum_mul_left]
  rw [hsum]
  unfold F
  apply Summable.tsum_le_tsum _ (summable_sum hts) (summable_F ht)
  intro m
  have h := sum_alt_le_log_one_add K (Real.exp_pos (-t * (m + 1 : ℝ))).le
  have hmul := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (d (m + 1)))
  refine le_trans (le_of_eq ?_) hmul
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)) =
      (Real.exp (-t * (m + 1 : ℝ))) ^ (j + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  ring

lemma F_le_sum_alt (K : ℕ) {t : ℝ} (ht : 0 < t) :
    F t ≤ ∑ j ∈ Finset.range (2 * K + 1),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) := by
  have hts : ∀ j ∈ Finset.range (2 * K + 1),
      Summable (fun m : ℕ => ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) *
        ((d (m + 1) : ℝ) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) := by
    intro j _
    exact (summable_L (by positivity)).mul_left _
  have hsum : ∑ j ∈ Finset.range (2 * K + 1),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) =
      ∑' m : ℕ, ∑ j ∈ Finset.range (2 * K + 1),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) *
          ((d (m + 1) : ℝ) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ))) := by
    rw [Summable.tsum_finsetSum hts]
    apply Finset.sum_congr rfl
    intro j _
    unfold L
    rw [tsum_mul_left]
  rw [hsum]
  unfold F
  apply Summable.tsum_le_tsum _ (summable_F ht) (summable_sum hts)
  intro m
  have h := log_one_add_le_sum_alt K (Real.exp_pos (-t * (m + 1 : ℝ))).le
  have hmul := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (d (m + 1)))
  refine le_trans hmul (le_of_eq ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)) =
      (Real.exp (-t * (m + 1 : ℝ))) ^ (j + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  ring

lemma G_ge_sum_alt (K : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j ∈ Finset.range (2 * K),
        (-1 : ℝ) ^ j * L1 (((j + 1 : ℕ) : ℝ) * t) ≤ G t := by
  have hts : ∀ j ∈ Finset.range (2 * K),
      Summable (fun m : ℕ => (-1 : ℝ) ^ j *
        (((m + 1 : ℝ) * (d (m + 1) : ℝ)) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) := by
    intro j _
    exact (summable_L1 (by positivity)).mul_left _
  have hsum : ∑ j ∈ Finset.range (2 * K),
        (-1 : ℝ) ^ j * L1 (((j + 1 : ℕ) : ℝ) * t) =
      ∑' m : ℕ, ∑ j ∈ Finset.range (2 * K),
        (-1 : ℝ) ^ j *
          (((m + 1 : ℝ) * (d (m + 1) : ℝ)) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ))) := by
    rw [Summable.tsum_finsetSum hts]
    apply Finset.sum_congr rfl
    intro j _
    unfold L1
    rw [tsum_mul_left]
  rw [hsum]
  unfold G
  apply Summable.tsum_le_tsum _ (summable_sum hts) (summable_G ht)
  intro m
  have h := sum_alt_le_div_one_add K (Real.exp_pos (-t * (m + 1 : ℝ))).le
  have hmul := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (m + 1 : ℝ) * (d (m + 1) : ℝ) by positivity)
  refine le_trans (le_of_eq ?_) hmul
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)) =
      (Real.exp (-t * (m + 1 : ℝ))) ^ (j + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  ring

lemma G_le_sum_alt (K : ℕ) {t : ℝ} (ht : 0 < t) :
    G t ≤ ∑ j ∈ Finset.range (2 * K + 1),
        (-1 : ℝ) ^ j * L1 (((j + 1 : ℕ) : ℝ) * t) := by
  have hts : ∀ j ∈ Finset.range (2 * K + 1),
      Summable (fun m : ℕ => (-1 : ℝ) ^ j *
        (((m + 1 : ℝ) * (d (m + 1) : ℝ)) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) := by
    intro j _
    exact (summable_L1 (by positivity)).mul_left _
  have hsum : ∑ j ∈ Finset.range (2 * K + 1),
        (-1 : ℝ) ^ j * L1 (((j + 1 : ℕ) : ℝ) * t) =
      ∑' m : ℕ, ∑ j ∈ Finset.range (2 * K + 1),
        (-1 : ℝ) ^ j *
          (((m + 1 : ℝ) * (d (m + 1) : ℝ)) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ))) := by
    rw [Summable.tsum_finsetSum hts]
    apply Finset.sum_congr rfl
    intro j _
    unfold L1
    rw [tsum_mul_left]
  rw [hsum]
  unfold G
  apply Summable.tsum_le_tsum _ (summable_G ht) (summable_sum hts)
  intro m
  have h := div_one_add_le_sum_alt K (Real.exp_pos (-t * (m + 1 : ℝ))).le
  have hmul := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (m + 1 : ℝ) * (d (m + 1) : ℝ) by positivity)
  refine le_trans hmul (le_of_eq ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)) =
      (Real.exp (-t * (m + 1 : ℝ))) ^ (j + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  ring

lemma tendsto_F :
    Tendsto (fun t : ℝ => F t / (Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 12)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp tendsto_alt_zeta_two_even (ε / 2) (by linarith)
  have h2 := Metric.tendsto_nhds.mp tendsto_alt_zeta_two_odd (ε / 2) (by linarith)
  rcases (h1.and h2).exists with ⟨K, hK1, hK2⟩
  rw [Real.dist_eq] at hK1 hK2
  have hlo : Tendsto (fun t : ℝ =>
      ∑ j ∈ Finset.range (2 * K),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * (L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j ∈ Finset.range (2 * K), (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := tendsto_finsetSum (Finset.range (2 * K)) fun j _ =>
      (tendsto_L_mul (j + 1) (Nat.succ_pos j)).const_mul ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ))
    convert h using 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hhi : Tendsto (fun t : ℝ =>
      ∑ j ∈ Finset.range (2 * K + 1),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * (L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := tendsto_finsetSum (Finset.range (2 * K + 1)) fun j _ =>
      (tendsto_L_mul (j + 1) (Nat.succ_pos j)).const_mul ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ))
    convert h using 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hev1 := hlo.eventually (Ioi_mem_nhds (show Real.pi ^ 2 / 12 - ε <
    ∑ j ∈ Finset.range (2 * K), (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2 by
      linarith [(abs_lt.mp hK1).1]))
  have hev2 := hhi.eventually (Iio_mem_nhds (show
    ∑ j ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2 < Real.pi ^ 2 / 12 + ε by
      linarith [(abs_lt.mp hK2).2]))
  filter_upwards [hev1, hev2, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht1 ht2 ht
  have ht0 : 0 < t := ht.1
  have hlogpos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith [ht.2])
  have hden : 0 < Real.log (1 / t) / t := div_pos hlogpos ht0
  have hge : (∑ j ∈ Finset.range (2 * K),
      ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * (L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t))) ≤
      F t / (Real.log (1 / t) / t) := by
    have h := div_le_div_of_nonneg_right (F_ge_sum_alt K ht0) hden.le
    rw [Finset.sum_div] at h
    simpa [mul_div_assoc] using h
  have hle : F t / (Real.log (1 / t) / t) ≤
      ∑ j ∈ Finset.range (2 * K + 1),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * (L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)) := by
    have h := div_le_div_of_nonneg_right (F_le_sum_alt K ht0) hden.le
    rw [Finset.sum_div] at h
    simpa [mul_div_assoc] using h
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma tendsto_G :
    Tendsto (fun t : ℝ => G t / (Real.log (1 / t) / t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 12)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp tendsto_alt_zeta_two_even (ε / 2) (by linarith)
  have h2 := Metric.tendsto_nhds.mp tendsto_alt_zeta_two_odd (ε / 2) (by linarith)
  rcases (h1.and h2).exists with ⟨K, hK1, hK2⟩
  rw [Real.dist_eq] at hK1 hK2
  have hlo : Tendsto (fun t : ℝ =>
      ∑ j ∈ Finset.range (2 * K),
        (-1 : ℝ) ^ j * (L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j ∈ Finset.range (2 * K), (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := tendsto_finsetSum (Finset.range (2 * K)) fun j _ =>
      (tendsto_L1_mul (j + 1) (Nat.succ_pos j)).const_mul ((-1 : ℝ) ^ j)
    convert h using 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hhi : Tendsto (fun t : ℝ =>
      ∑ j ∈ Finset.range (2 * K + 1),
        (-1 : ℝ) ^ j * (L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := tendsto_finsetSum (Finset.range (2 * K + 1)) fun j _ =>
      (tendsto_L1_mul (j + 1) (Nat.succ_pos j)).const_mul ((-1 : ℝ) ^ j)
    convert h using 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hev1 := hlo.eventually (Ioi_mem_nhds (show Real.pi ^ 2 / 12 - ε <
    ∑ j ∈ Finset.range (2 * K), (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2 by
      linarith [(abs_lt.mp hK1).1]))
  have hev2 := hhi.eventually (Iio_mem_nhds (show
    ∑ j ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2 < Real.pi ^ 2 / 12 + ε by
      linarith [(abs_lt.mp hK2).2]))
  filter_upwards [hev1, hev2, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht1 ht2 ht
  have ht0 : 0 < t := ht.1
  have hlogpos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith [ht.2])
  have hden : 0 < Real.log (1 / t) / t ^ 2 := div_pos hlogpos (sq_pos_of_pos ht0)
  have hge : (∑ j ∈ Finset.range (2 * K),
      (-1 : ℝ) ^ j * (L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2))) ≤
      G t / (Real.log (1 / t) / t ^ 2) := by
    have h := div_le_div_of_nonneg_right (G_ge_sum_alt K ht0) hden.le
    rw [Finset.sum_div] at h
    simpa [mul_div_assoc] using h
  have hle : G t / (Real.log (1 / t) / t ^ 2) ≤
      ∑ j ∈ Finset.range (2 * K + 1),
        (-1 : ℝ) ^ j * (L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)) := by
    have h := div_le_div_of_nonneg_right (G_le_sum_alt K ht0) hden.le
    rw [Finset.sum_div] at h
    simpa [mul_div_assoc] using h
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma F_tail_le {t C : ℝ} (ht : 0 < t) (M : ℕ) (hM : C - 1 ≤ t * (M : ℝ)) :
    F t - ∑ m ∈ Finset.range M, (d (m + 1) : ℝ) * Real.log (1 + Real.exp (-t * (m + 1 : ℝ))) ≤
      Real.exp (-(C - 1) / 2) * L (t / 2) := by
  have hsplit := (summable_F ht).sum_add_tsum_nat_add M
  have hdiff : F t - ∑ m ∈ Finset.range M,
      (d (m + 1) : ℝ) * Real.log (1 + Real.exp (-t * (m + 1 : ℝ))) =
      ∑' m : ℕ, (d ((m + M) + 1) : ℝ) * Real.log (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))) := by
    unfold F
    linarith [hsplit]
  rw [hdiff]
  have hsF_shift : Summable (fun m : ℕ =>
      (d ((m + M) + 1) : ℝ) * Real.log (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)))) :=
    (summable_F ht).comp_injective (add_left_injective M)
  have hdom : Summable (fun m : ℕ =>
      Real.exp (-(C - 1) / 2) *
        ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)))) :=
    ((summable_L (by linarith)).comp_injective (add_left_injective M)).mul_left _
  have h1 : (∑' m : ℕ, (d ((m + M) + 1) : ℝ) * Real.log (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)))) ≤
      ∑' m : ℕ, Real.exp (-(C - 1) / 2) *
        ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := by
    apply Summable.tsum_le_tsum _ hsF_shift hdom
    intro m
    have hlog : Real.log (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))) ≤
        Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) by positivity)]
    have hexp : Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) ≤
        Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left (hlog.trans hexp) (Nat.cast_nonneg (d ((m + M) + 1)))
    linarith
  have htail : (∑' m : ℕ, (d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) ≤
      L (t / 2) := by
    have hsp := (summable_L (show 0 < t / 2 by linarith)).sum_add_tsum_nat_add M
    have hnn : 0 ≤ ∑ m ∈ Finset.range M, (d (m + 1) : ℝ) * Real.exp (-(t / 2) * (m + 1 : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    unfold L
    linarith
  calc _ ≤ ∑' m : ℕ, Real.exp (-(C - 1) / 2) *
          ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := h1
    _ = Real.exp (-(C - 1) / 2) *
          ∑' m : ℕ, (d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) :=
        tsum_mul_left
    _ ≤ Real.exp (-(C - 1) / 2) * L (t / 2) :=
        mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le

lemma G_tail_le {t C : ℝ} (ht : 0 < t) (M : ℕ) (hM : C - 1 ≤ t * (M : ℝ)) :
    G t - ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) ≤
      Real.exp (-(C - 1) / 2) * L1 (t / 2) := by
  have hsplit := (summable_G ht).sum_add_tsum_nat_add M
  have hdiff : G t - ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) =
      ∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)))) := by
    unfold G
    linarith [hsplit]
  rw [hdiff]
  have hsG_shift : Summable (fun m : ℕ =>
      (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) :=
    (summable_G ht).comp_injective (add_left_injective M)
  have hdom : Summable (fun m : ℕ =>
      Real.exp (-(C - 1) / 2) *
        ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
          Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)))) :=
    ((summable_L1 (by linarith)).comp_injective (add_left_injective M)).mul_left _
  have h1 : (∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) ≤
      ∑' m : ℕ, Real.exp (-(C - 1) / 2) *
        ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
          Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := by
    apply Summable.tsum_le_tsum _ hsG_shift hdom
    intro m
    have hdiv : Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 + Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))) ≤
        Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) :=
      div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-t * ((m + M : ℕ) + 1 : ℝ))])
    have hexp : Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) ≤
        Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left (hdiv.trans hexp)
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
  calc _ ≤ ∑' m : ℕ, Real.exp (-(C - 1) / 2) *
          ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
            Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := h1
    _ = Real.exp (-(C - 1) / 2) *
          ∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
            Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := tsum_mul_left
    _ ≤ Real.exp (-(C - 1) / 2) * L1 (t / 2) :=
        mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le


/-! ### Section 3b: Asymptotics of `H(t)` and `G_neg(t)` -/

/-- Log-generating function for negative-binomial part `H(t) = sum_{m >= 1} d(m) (-log (1 - exp(-t m)))`. -/
noncomputable def H (t : ℝ) : ℝ :=
  ∑' m : ℕ, (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))

/-- Mean-value sum for negative-binomial part `G_neg(t) = sum_{m >= 1} m d(m) exp(-t m) / (1 - exp(-t m))`. -/
noncomputable def G_neg (t : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
    (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))

lemma neg_log_one_sub_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ -Real.log (1 - u) := by
  have h1 : 1 - u ≤ 1 := by linarith
  have hpos : 0 < 1 - u := by linarith
  linarith [Real.log_nonpos hpos.le h1]

lemma neg_log_one_sub_le_div {u : ℝ} (hu1 : u < 1) :
    -Real.log (1 - u) ≤ u / (1 - u) := by
  have hpos : 0 < 1 - u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp [hpos.ne']
    ring
  linarith

lemma exp_neg_mul_le_exp_neg {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Real.exp (-t * (m + 1 : ℝ)) ≤ Real.exp (-t) := by
  apply Real.exp_le_exp.mpr
  have hm : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith
  nlinarith

lemma summable_H {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))) := by
  have h1et : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) ((summable_L ht).div_const (1 - Real.exp (-t)))
  · have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    exact mul_nonneg (Nat.cast_nonneg _) (neg_log_one_sub_nonneg (Real.exp_pos _).le hu1)
  · have hu_le : Real.exp (-t * (m + 1 : ℝ)) ≤ Real.exp (-t) := exp_neg_mul_le_exp_neg ht m
    have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1 : -Real.log (1 - Real.exp (-t * (m + 1 : ℝ))) ≤
        Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))) :=
      neg_log_one_sub_le_div hu1
    have h2 : Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))) ≤
        Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le h1et (by linarith)
    calc (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))
        ≤ (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
      _ = (d (m + 1) : ℝ) * Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t)) := by ring

lemma summable_G_neg {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
      (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))) := by
  have h1et : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) ((summable_L1 ht).div_const (1 - Real.exp (-t)))
  · have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hpos : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
    positivity
  · have hu_le : Real.exp (-t * (m + 1 : ℝ)) ≤ Real.exp (-t) := exp_neg_mul_le_exp_neg ht m
    have h2 : Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))) ≤
        Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le h1et (by linarith)
    calc ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))
        ≤ ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t)) := by ring

lemma L_upper_all {s : ℝ} (hs : 0 < s) :
    L s ≤ (1 / s) * (max 0 (Real.log (1 / s)) + 3) := by
  by_cases hs2 : s ≤ 1 / 2
  · have h := L_upper hs hs2
    have hmax : Real.log (1 / s) ≤ max 0 (Real.log (1 / s)) := le_max_right _ _
    have hmul : (1 / s) * (Real.log (1 / s) + 3) ≤ (1 / s) * (max 0 (Real.log (1 / s)) + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact h.trans hmul
  · push Not at hs2
    rw [L_eq_tsum hs]
    have hdom : Summable (fun a : ℕ => 3 * Real.exp (-s * (a + 1 : ℝ))) := by
      have h := (summable_geometric_of_lt_one (Real.exp_pos (-s)).le
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (3 * Real.exp (-s))
      refine h.congr fun a => ?_
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hle : (∑' a : ℕ, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1)) ≤
        ∑' a : ℕ, 3 * Real.exp (-s * (a + 1 : ℝ)) := by
      apply Summable.tsum_le_tsum _ (summable_inv_exp_sub_one hs) hdom
      intro a
      set u : ℝ := s * (a + 1 : ℝ)
      have hu : 1 / 2 ≤ u := by
        simp only [u]
        have ha : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
        nlinarith
      have hexp : 3 / 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hsub : Real.exp u / 3 ≤ Real.exp u - 1 := by linarith
      have hpos : 0 < Real.exp u - 1 := by linarith
      rw [div_le_iff₀ hpos]
      have h1 : 1 = Real.exp (-u) * Real.exp u := by rw [← Real.exp_add]; simp
      have h2 : 3 * Real.exp (-u) * (Real.exp u - 1) ≥ 3 * Real.exp (-u) * (Real.exp u / 3) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
      have h3 : 3 * Real.exp (-u) * (Real.exp u / 3) = 1 := by
        calc 3 * Real.exp (-u) * (Real.exp u / 3) = Real.exp (-u) * Real.exp u := by ring
          _ = 1 := h1.symm
      have hneg : -s * (a + 1 : ℝ) = -u := by simp only [u]; ring
      rw [hneg]
      linarith
    have hsum : ∑' a : ℕ, 3 * Real.exp (-s * (a + 1 : ℝ)) = 3 / (Real.exp s - 1) := by
      rw [tsum_mul_left, tsum_exp_succ hs]
      ring
    have hexps : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    have h3s : 3 / (Real.exp s - 1) ≤ 3 / s :=
      div_le_div_of_nonneg_left (by norm_num) hs hexps
    have hmax0 : 0 ≤ max 0 (Real.log (1 / s)) := le_max_left _ _
    have hfin : 3 / s ≤ (1 / s) * (max 0 (Real.log (1 / s)) + 3) := by
      have : 3 / s = (1 / s) * 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact (hle.trans_eq hsum).trans (h3s.trans hfin)

lemma L1_upper_all {s : ℝ} (hs : 0 < s) :
    L1 s ≤ (1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 162) := by
  by_cases hs2 : s ≤ 1 / 2
  · have h := L1_upper hs hs2
    have hmax : Real.log (1 / s) ≤ max 0 (Real.log (1 / s)) := le_max_right _ _
    have hmul : (1 / s ^ 2) * (Real.log (1 / s) + 15) ≤
        (1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 162) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact h.trans hmul
  · push Not at hs2
    rw [L1_eq_tsum hs]
    have hdom_base : Summable (fun a : ℕ => ((a + 1 : ℝ) * Real.exp (-s * (a + 1 : ℝ)))) := by
      have h := summable_L1_term hs
      refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) h
      set u : ℝ := s * (a + 1 : ℝ)
      have hu : 0 < u := by positivity
      have hpos : 0 < Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
      have hle1 : Real.exp u - 1 ≤ Real.exp u := by linarith
      have hsq : (Real.exp u - 1) ^ 2 ≤ (Real.exp u) ^ 2 := by nlinarith
      have h1 : Real.exp (-u) = Real.exp u / (Real.exp u) ^ 2 := by
        rw [Real.exp_neg, sq]
        field_simp [(Real.exp_pos u).ne']
      have hneg : -s * (a + 1 : ℝ) = -u := by simp only [u]; ring
      rw [hneg, h1]
      calc (a + 1 : ℝ) * (Real.exp u / Real.exp u ^ 2)
          = (a + 1 : ℝ) * Real.exp u / Real.exp u ^ 2 := by ring
        _ ≤ (a + 1 : ℝ) * Real.exp u / (Real.exp u - 1) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos) hsq
    have hdom : Summable (fun a : ℕ => 9 * ((a + 1 : ℝ) * Real.exp (-s * (a + 1 : ℝ)))) :=
      hdom_base.mul_left 9
    have hle : (∑' a : ℕ, (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) /
          (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2) ≤
        ∑' a : ℕ, 9 * ((a + 1 : ℝ) * Real.exp (-s * (a + 1 : ℝ))) := by
      apply Summable.tsum_le_tsum _ (summable_L1_term hs) hdom
      intro a
      set u : ℝ := s * (a + 1 : ℝ)
      have hu : 1 / 2 ≤ u := by
        simp only [u]
        have ha : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
        nlinarith
      have hexp : 3 / 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hsub : Real.exp u / 3 ≤ Real.exp u - 1 := by linarith
      have hpos : 0 < Real.exp u - 1 := by linarith
      have hsq : Real.exp u ^ 2 / 9 ≤ (Real.exp u - 1) ^ 2 := by nlinarith
      have hneg : -s * (a + 1 : ℝ) = -u := by simp only [u]; ring
      rw [hneg]
      have hdiv : Real.exp u / (Real.exp u - 1) ^ 2 ≤ 9 * Real.exp (-u) := by
        rw [div_le_iff₀ (sq_pos_of_pos hpos)]
        have h1 : Real.exp (-u) * Real.exp u ^ 2 = Real.exp u := by
          rw [sq, ← mul_assoc, ← Real.exp_add]; simp
        have h2 : 9 * Real.exp (-u) * (Real.exp u ^ 2 / 9) ≤
            9 * Real.exp (-u) * (Real.exp u - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have h3 : 9 * Real.exp (-u) * (Real.exp u ^ 2 / 9) = Real.exp u := by
          calc 9 * Real.exp (-u) * (Real.exp u ^ 2 / 9) = Real.exp (-u) * Real.exp u ^ 2 := by ring
            _ = Real.exp u := h1
        linarith
      calc (a + 1 : ℝ) * Real.exp u / (Real.exp u - 1) ^ 2
          = (a + 1 : ℝ) * (Real.exp u / (Real.exp u - 1) ^ 2) := by ring
        _ ≤ (a + 1 : ℝ) * (9 * Real.exp (-u)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 9 * ((a + 1 : ℝ) * Real.exp (-u)) := by ring
    have hsum : ∑' a : ℕ, 9 * ((a + 1 : ℝ) * Real.exp (-s * (a + 1 : ℝ))) =
        9 * (Real.exp s / (Real.exp s - 1) ^ 2) := by
      rw [tsum_mul_left]
      congr 1
      simpa [Nat.cast_add, Nat.cast_one] using tsum_succ_mul_exp_succ hs
    have hexps : 3 / 2 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have hsubs : Real.exp s / 3 ≤ Real.exp s - 1 := by linarith
    have hposs : 0 < Real.exp s - 1 := by linarith
    have hsqs : Real.exp s ^ 2 / 9 ≤ (Real.exp s - 1) ^ 2 := by nlinarith
    have hbound1 : Real.exp s / (Real.exp s - 1) ^ 2 ≤ 9 * Real.exp (-s) := by
      rw [div_le_iff₀ (sq_pos_of_pos hposs)]
      have h1 : Real.exp (-s) * Real.exp s ^ 2 = Real.exp s := by
        rw [sq, ← mul_assoc, ← Real.exp_add]; simp
      have h2 : 9 * Real.exp (-s) * (Real.exp s ^ 2 / 9) ≤
          9 * Real.exp (-s) * (Real.exp s - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsqs (by positivity)
      have h3 : 9 * Real.exp (-s) * (Real.exp s ^ 2 / 9) = Real.exp s := by
        calc 9 * Real.exp (-s) * (Real.exp s ^ 2 / 9) = Real.exp (-s) * Real.exp s ^ 2 := by ring
          _ = Real.exp s := h1
      linarith
    have hquad : s ^ 2 / 2 ≤ Real.exp s := by
      have h := Real.sum_le_exp_of_nonneg hs.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hexpneg : Real.exp (-s) ≤ 2 / s ^ 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos s) (by positivity)]
      have h1 : (2 / s ^ 2)⁻¹ = s ^ 2 / 2 := by field_simp [hs.ne']
      rw [h1]
      exact hquad
    have hmax0 : 0 ≤ max 0 (Real.log (1 / s)) := le_max_left _ _
    have hfin : 9 * (Real.exp s / (Real.exp s - 1) ^ 2) ≤
        (1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 162) := by
      have h1 : 9 * (Real.exp s / (Real.exp s - 1) ^ 2) ≤ 9 * (9 * (2 / s ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbound1.trans (mul_le_mul_of_nonneg_left hexpneg (by norm_num)))
          (by norm_num)
      have h2 : 9 * (9 * (2 / s ^ 2)) = (1 / s ^ 2) * 162 := by ring
      have h3 : (1 / s ^ 2) * 162 ≤ (1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 162) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact (hle.trans_eq hsum).trans hfin

lemma hasSum_neg_log_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun r : ℕ => u ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) (-Real.log (1 - u)) := by
  have habs : |u| < 1 := by rw [abs_of_nonneg hu0]; exact hu1
  simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one habs

lemma H_upper_all {s : ℝ} (hs : 0 < s) :
    H s ≤ (Real.pi ^ 2 / 6) * ((1 / s) * (max 0 (Real.log (1 / s)) + 3)) := by
  have hbound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-s * (m + 1 : ℝ)))) ≤
        (Real.pi ^ 2 / 6) * ((1 / s) * (max 0 (Real.log (1 / s)) + 3)) := by
    intro M
    have hts : ∀ m ∈ Finset.range M,
        HasSum (fun r : ℕ => (d (m + 1) : ℝ) *
          ((Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)))
          ((d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-s * (m + 1 : ℝ))))) := by
      intro m _
      have hu1 : Real.exp (-s * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact (hasSum_neg_log_one_sub (Real.exp_pos _).le hu1).mul_left _
    have hsum_eq : ∑ m ∈ Finset.range M,
        (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-s * (m + 1 : ℝ)))) =
        ∑' r : ℕ, ∑ m ∈ Finset.range M,
          (d (m + 1) : ℝ) * ((Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) := by
      rw [Summable.tsum_finsetSum (fun m hm => (hts m hm).summable)]
      exact Finset.sum_congr rfl fun m hm => (hts m hm).tsum_eq.symm
    rw [hsum_eq]
    have hzeta : HasSum (fun r : ℕ => (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
      have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
      simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at h
      simpa [one_div, add_comm] using h
    have hdom := hzeta.mul_right ((1 / s) * (max 0 (Real.log (1 / s)) + 3))
    have hle : (∑' r : ℕ, ∑ m ∈ Finset.range M,
        (d (m + 1) : ℝ) * ((Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1) / ((r + 1 : ℕ) : ℝ))) ≤
        ∑' r : ℕ, ((1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) * ((1 / s) * (max 0 (Real.log (1 / s)) + 3)) := by
      apply Summable.tsum_le_tsum _ (summable_sum fun m hm => (hts m hm).summable) hdom.summable
      intro r
      have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hterm : ∑ m ∈ Finset.range M,
          (d (m + 1) : ℝ) * ((Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) ≤
          (1 / ((r + 1 : ℕ) : ℝ)) * L (((r + 1 : ℕ) : ℝ) * s) := by
        have hrew : ∑ m ∈ Finset.range M,
            (d (m + 1) : ℝ) * ((Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) =
            (1 / ((r + 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.range M,
              (d (m + 1) : ℝ) * Real.exp (-(((r + 1 : ℕ) : ℝ) * s) * (m + 1 : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          rw [← Real.exp_nat_mul]
          have : ((r + 1 : ℕ) : ℝ) * (-s * (m + 1 : ℝ)) = -(((r + 1 : ℕ) : ℝ) * s) * (m + 1 : ℝ) := by ring
          rw [this]
          ring
        rw [hrew]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Summable.sum_le_tsum (Finset.range M) (fun _ _ => by positivity) (summable_L (by positivity))
      have hL := L_upper_all (show 0 < ((r + 1 : ℕ) : ℝ) * s by positivity)
      have hlog_le : Real.log (1 / (((r + 1 : ℕ) : ℝ) * s)) ≤ Real.log (1 / s) := by
        apply Real.log_le_log (by positivity)
        have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        exact div_le_div_of_nonneg_left zero_le_one hs (by nlinarith)
      have hmax_le : max 0 (Real.log (1 / (((r + 1 : ℕ) : ℝ) * s))) ≤ max 0 (Real.log (1 / s)) :=
        max_le_max le_rfl hlog_le
      calc ∑ m ∈ Finset.range M,
            (d (m + 1) : ℝ) * ((Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1) / ((r + 1 : ℕ) : ℝ))
          ≤ (1 / ((r + 1 : ℕ) : ℝ)) * L (((r + 1 : ℕ) : ℝ) * s) := hterm
        _ ≤ (1 / ((r + 1 : ℕ) : ℝ)) *
            ((1 / (((r + 1 : ℕ) : ℝ) * s)) * (max 0 (Real.log (1 / (((r + 1 : ℕ) : ℝ) * s))) + 3)) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ (1 / ((r + 1 : ℕ) : ℝ)) *
            ((1 / (((r + 1 : ℕ) : ℝ) * s)) * (max 0 (Real.log (1 / s)) + 3)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ((1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) * ((1 / s) * (max 0 (Real.log (1 / s)) + 3)) := by
            field_simp [hr.ne', hs.ne']
    exact hle.trans_eq hdom.tsum_eq
  exact le_of_tendsto (summable_H hs).hasSum.tendsto_sum_nat (Eventually.of_forall hbound)

lemma G_neg_upper_all {s : ℝ} (hs : 0 < s) :
    G_neg s ≤ (Real.pi ^ 2 / 6) * ((1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 162)) := by
  have hbound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-s * (m + 1 : ℝ)) / (1 - Real.exp (-s * (m + 1 : ℝ)))) ≤
        (Real.pi ^ 2 / 6) * ((1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 162)) := by
    intro M
    have hts : ∀ m ∈ Finset.range M,
        HasSum (fun r : ℕ => ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * (Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1))
          (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
            (Real.exp (-s * (m + 1 : ℝ)) / (1 - Real.exp (-s * (m + 1 : ℝ))))) := by
      intro m _
      have hu1 : Real.exp (-s * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hu1).mul_left (Real.exp (-s * (m + 1 : ℝ)))
      have hg' : HasSum (fun r : ℕ => (Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1))
          (Real.exp (-s * (m + 1 : ℝ)) / (1 - Real.exp (-s * (m + 1 : ℝ)))) := by
        simpa [pow_succ', div_eq_mul_inv] using hg
      exact hg'.mul_left _
    have hsum_eq : ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-s * (m + 1 : ℝ)) / (1 - Real.exp (-s * (m + 1 : ℝ)))) =
        ∑' r : ℕ, ∑ m ∈ Finset.range M,
          ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * (Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1) := by
      rw [Summable.tsum_finsetSum (fun m hm => (hts m hm).summable)]
      exact Finset.sum_congr rfl fun m hm => (hts m hm).tsum_eq.symm
    rw [hsum_eq]
    have hzeta : HasSum (fun r : ℕ => (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
      have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
      simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at h
      simpa [one_div, add_comm] using h
    have hdom := hzeta.mul_right ((1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 162))
    have hle : (∑' r : ℕ, ∑ m ∈ Finset.range M,
        ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * (Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1)) ≤
        ∑' r : ℕ, ((1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) * ((1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 162)) := by
      apply Summable.tsum_le_tsum _ (summable_sum fun m hm => (hts m hm).summable) hdom.summable
      intro r
      have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hterm : ∑ m ∈ Finset.range M,
          ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * (Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1) ≤
          L1 (((r + 1 : ℕ) : ℝ) * s) := by
        have hrew : ∑ m ∈ Finset.range M,
            ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * (Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1) =
            ∑ m ∈ Finset.range M,
              ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * Real.exp (-(((r + 1 : ℕ) : ℝ) * s) * (m + 1 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro m _
          rw [← Real.exp_nat_mul]
          congr 2; ring
        rw [hrew]
        exact Summable.sum_le_tsum (Finset.range M) (fun _ _ => by positivity) (summable_L1 (by positivity))
      have hL1 := L1_upper_all (show 0 < ((r + 1 : ℕ) : ℝ) * s by positivity)
      have hlog_le : Real.log (1 / (((r + 1 : ℕ) : ℝ) * s)) ≤ Real.log (1 / s) := by
        apply Real.log_le_log (by positivity)
        have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        exact div_le_div_of_nonneg_left zero_le_one hs (by nlinarith)
      have hmax_le : max 0 (Real.log (1 / (((r + 1 : ℕ) : ℝ) * s))) ≤ max 0 (Real.log (1 / s)) :=
        max_le_max le_rfl hlog_le
      calc ∑ m ∈ Finset.range M,
            ((m + 1 : ℝ) * (d (m + 1) : ℝ)) * (Real.exp (-s * (m + 1 : ℝ))) ^ (r + 1)
          ≤ L1 (((r + 1 : ℕ) : ℝ) * s) := hterm
        _ ≤ (1 / (((r + 1 : ℕ) : ℝ) * s) ^ 2) *
            (max 0 (Real.log (1 / (((r + 1 : ℕ) : ℝ) * s))) + 162) := hL1
        _ ≤ (1 / (((r + 1 : ℕ) : ℝ) * s) ^ 2) * (max 0 (Real.log (1 / s)) + 162) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ((1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) * ((1 / s ^ 2) * (max 0 (Real.log (1 / s)) + 162)) := by
            field_simp [hr.ne', hs.ne']
    exact hle.trans_eq hdom.tsum_eq
  exact le_of_tendsto (summable_G_neg hs).hasSum.tendsto_sum_nat (Eventually.of_forall hbound)

lemma H_eq_F_add_H_two {t : ℝ} (ht : 0 < t) :
    H t = F t + H (2 * t) := by
  unfold H F
  rw [← (summable_F ht).tsum_add (summable_H (show 0 < 2 * t by linarith))]
  congr 1; ext m
  set u : ℝ := Real.exp (-t * (m + 1 : ℝ))
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hu2 : Real.exp (-(2 * t) * (m + 1 : ℝ)) = u ^ 2 := by
    simp only [u, sq, ← Real.exp_add]
    congr 1; ring
  rw [hu2]
  have h1u : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have hprod : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
  rw [hprod, Real.log_mul h1u.ne' h1pu.ne']
  ring

lemma H_eq_sum_F_add_H {t : ℝ} (ht : 0 < t) (J : ℕ) :
    H t = (∑ j ∈ Finset.range J, F ((2 : ℝ) ^ j * t)) + H ((2 : ℝ) ^ J * t) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep := H_eq_F_add_H_two (show 0 < (2 : ℝ) ^ J * t by positivity)
    have hpow : 2 * ((2 : ℝ) ^ J * t) = (2 : ℝ) ^ (J + 1) * t := by rw [pow_succ]; ring
    rw [hpow] at hstep
    linarith

lemma G_neg_eq_G_add_two_G_neg_two {t : ℝ} (ht : 0 < t) :
    G_neg t = G t + 2 * G_neg (2 * t) := by
  unfold G_neg G
  rw [← tsum_mul_left, ← (summable_G ht).tsum_add ((summable_G_neg (show 0 < 2 * t by linarith)).mul_left 2)]
  congr 1; ext m
  set u : ℝ := Real.exp (-t * (m + 1 : ℝ))
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hu2 : Real.exp (-(2 * t) * (m + 1 : ℝ)) = u ^ 2 := by
    simp only [u, sq, ← Real.exp_add]
    congr 1; ring
  rw [hu2]
  have h1u : (1 - u) ≠ 0 := by linarith
  have h1pu : (1 + u) ≠ 0 := by linarith
  have h1u2 : (1 - u ^ 2) ≠ 0 := by nlinarith
  have hid : u / (1 - u) = u / (1 + u) + 2 * (u ^ 2 / (1 - u ^ 2)) := by
    field_simp [h1u, h1pu, h1u2]
    ring
  rw [hid]
  ring

lemma G_neg_eq_sum_G_add_G_neg {t : ℝ} (ht : 0 < t) (J : ℕ) :
    G_neg t = (∑ j ∈ Finset.range J, (2 : ℝ) ^ j * G ((2 : ℝ) ^ j * t)) +
      (2 : ℝ) ^ J * G_neg ((2 : ℝ) ^ J * t) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep := G_neg_eq_G_add_two_G_neg_two (show 0 < (2 : ℝ) ^ J * t by positivity)
    have hpow : 2 * ((2 : ℝ) ^ J * t) = (2 : ℝ) ^ (J + 1) * t := by rw [pow_succ]; ring
    rw [hpow] at hstep
    have hmul : (2 : ℝ) ^ J * G_neg ((2 : ℝ) ^ J * t) =
        (2 : ℝ) ^ J * G ((2 : ℝ) ^ J * t) + (2 : ℝ) ^ (J + 1) * G_neg ((2 : ℝ) ^ (J + 1) * t) := by
      rw [hstep, pow_succ]
      ring
    linarith

lemma tendsto_F_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => F (c * t) / (Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / (12 * c))) := by
  have hct : Tendsto (fun t : ℝ => c * t) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := (continuous_const_mul c).tendsto 0
      simp only [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hc ht
  have hF := tendsto_F.comp hct
  have hlog : Tendsto (fun t : ℝ => Real.log (1 / (c * t)) / Real.log (1 / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hinv : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlog_top : Tendsto (fun t : ℝ => Real.log (1 / t)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Real.tendsto_log_atTop.comp hinv
    have h0 : Tendsto (fun t : ℝ => 1 - Real.log c / Real.log (1 / t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_top)
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have ht0 : 0 < t := ht.1
    have hlogpos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith [ht.2])
    have h1 : 1 / (c * t) = (1 / t) / c := by ring
    rw [h1, Real.log_div (by positivity) hc.ne']
    field_simp [hlogpos.ne']
  have hprod := (hF.mul hlog).div_const c
  have hval : Real.pi ^ 2 / 12 * 1 / c = Real.pi ^ 2 / (12 * c) := by ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (1 / (2 * c)) by positivity)] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht2 : t < 1 / (2 * c) := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hct_lt : c * t < 1 / 2 := by
    have := mul_lt_mul_of_pos_left ht2 hc
    have h1 : c * (1 / (2 * c)) = 1 / 2 := by field_simp [hc.ne']
    linarith
  have hlogpos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith)
  have hlogct : 0 < Real.log (1 / (c * t)) :=
    Real.log_pos (by rw [one_lt_div (mul_pos hc ht0)]; linarith)
  simp only [Function.comp_apply]
  field_simp [ht0.ne', hc.ne', hlogpos.ne', hlogct.ne']

lemma tendsto_G_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => G (c * t) / (Real.log (1 / t) / t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / (12 * c ^ 2))) := by
  have hct : Tendsto (fun t : ℝ => c * t) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := (continuous_const_mul c).tendsto 0
      simp only [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hc ht
  have hG := tendsto_G.comp hct
  have hlog : Tendsto (fun t : ℝ => Real.log (1 / (c * t)) / Real.log (1 / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hinv : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlog_top : Tendsto (fun t : ℝ => Real.log (1 / t)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Real.tendsto_log_atTop.comp hinv
    have h0 : Tendsto (fun t : ℝ => 1 - Real.log c / Real.log (1 / t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_top)
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have ht0 : 0 < t := ht.1
    have hlogpos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith [ht.2])
    have h1 : 1 / (c * t) = (1 / t) / c := by ring
    rw [h1, Real.log_div (by positivity) hc.ne']
    field_simp [hlogpos.ne']
  have hprod := (hG.mul hlog).div_const (c ^ 2)
  have hval : Real.pi ^ 2 / 12 * 1 / c ^ 2 = Real.pi ^ 2 / (12 * c ^ 2) := by ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (1 / (2 * c)) by positivity)] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht2 : t < 1 / (2 * c) := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hct_lt : c * t < 1 / 2 := by
    have := mul_lt_mul_of_pos_left ht2 hc
    have h1 : c * (1 / (2 * c)) = 1 / 2 := by field_simp [hc.ne']
    linarith
  have hlogpos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith)
  have hlogct : 0 < Real.log (1 / (c * t)) :=
    Real.log_pos (by rw [one_lt_div (mul_pos hc ht0)]; linarith)
  simp only [Function.comp_apply]
  field_simp [ht0.ne', hc.ne', hlogpos.ne', hlogct.ne']

lemma tendsto_H :
    Tendsto (fun t : ℝ => H t / (Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 6)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow : Tendsto (fun J : ℕ => (Real.pi ^ 2 / 6) * (1 / 2 : ℝ) ^ J) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
      (Real.pi ^ 2 / 6)
  rcases (hpow.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by linarith))).exists with ⟨J, hJ⟩
  have hsum_val : ∑ j ∈ Finset.range J, Real.pi ^ 2 / (12 * (2 : ℝ) ^ j) =
      (Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J) := by
    have h1 : ∑ j ∈ Finset.range J, Real.pi ^ 2 / (12 * (2 : ℝ) ^ j) =
        (Real.pi ^ 2 / 12) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [one_div, inv_pow]
      ring
    rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    ring
  have hmain : Tendsto (fun t : ℝ =>
      ∑ j ∈ Finset.range J, F ((2 : ℝ) ^ j * t) / (Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J))) := by
    rw [← hsum_val]
    exact tendsto_finsetSum (Finset.range J) fun j _ => tendsto_F_mul (by positivity)
  have hinv : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun t : ℝ => Real.log (1 / t)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hev_main := hmain.eventually (Ioo_mem_nhds
    (show (Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J) - ε / 2 <
        (Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J) by linarith)
    (show (Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J) <
        (Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J) + ε / 2 by linarith))
  have hev_log := hlog_top.eventually (eventually_gt_atTop (3 : ℝ))
  filter_upwards [hev_main, hev_log, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht_main ht_log ht
  have ht0 : 0 < t := ht.1
  have hlogpos : 0 < Real.log (1 / t) := by linarith
  have hden : 0 < Real.log (1 / t) / t := div_pos hlogpos ht0
  have hsplit : H t / (Real.log (1 / t) / t) =
      (∑ j ∈ Finset.range J, F ((2 : ℝ) ^ j * t) / (Real.log (1 / t) / t)) +
        H ((2 : ℝ) ^ J * t) / (Real.log (1 / t) / t) := by
    rw [H_eq_sum_F_add_H ht0 J, add_div, Finset.sum_div]
  have hH_nn : 0 ≤ H ((2 : ℝ) ^ J * t) := by
    unfold H
    apply tsum_nonneg
    intro m
    have hu1 : Real.exp (-((2 : ℝ) ^ J * t) * (m + 1 : ℝ)) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      have hpos : 0 < (2 : ℝ) ^ J * t := by positivity
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      nlinarith
    exact mul_nonneg (Nat.cast_nonneg _) (neg_log_one_sub_nonneg (Real.exp_pos _).le hu1)
  have hH_up : H ((2 : ℝ) ^ J * t) / (Real.log (1 / t) / t) ≤ 2 * ((Real.pi ^ 2 / 6) * (1 / 2 : ℝ) ^ J) := by
    have h1 := H_upper_all (show 0 < (2 : ℝ) ^ J * t by positivity)
    have hlog_le : Real.log (1 / ((2 : ℝ) ^ J * t)) ≤ Real.log (1 / t) := by
      apply Real.log_le_log (by positivity)
      have h2J : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
      exact div_le_div_of_nonneg_left zero_le_one ht0 (by nlinarith)
    have hmax_le : max 0 (Real.log (1 / ((2 : ℝ) ^ J * t))) ≤ Real.log (1 / t) :=
      max_le hlogpos.le hlog_le
    have h2 : H ((2 : ℝ) ^ J * t) ≤
        (Real.pi ^ 2 / 6) * ((1 / ((2 : ℝ) ^ J * t)) * (2 * Real.log (1 / t))) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 := div_le_div_of_nonneg_right h2 hden.le
    refine h3.trans_eq ?_
    rw [div_pow, one_pow]
    have h2Jne : (2 : ℝ) ^ J ≠ 0 := by positivity
    field_simp [ht0.ne', hlogpos.ne', h2Jne]
  rw [Real.dist_eq, abs_lt, hsplit]
  have hrem_nn : 0 ≤ H ((2 : ℝ) ^ J * t) / (Real.log (1 / t) / t) := div_nonneg hH_nn hden.le
  constructor <;> linarith [ht_main.1, ht_main.2]

lemma tendsto_G_neg :
    Tendsto (fun t : ℝ => G_neg t / (Real.log (1 / t) / t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 6)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow : Tendsto (fun J : ℕ => (Real.pi ^ 2 / 6) * (1 / 2 : ℝ) ^ J) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
      (Real.pi ^ 2 / 6)
  rcases (hpow.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by linarith))).exists with ⟨J, hJ⟩
  have hsum_val : ∑ j ∈ Finset.range J, (2 : ℝ) ^ j * (Real.pi ^ 2 / (12 * ((2 : ℝ) ^ j) ^ 2)) =
      (Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J) := by
    have h1 : ∑ j ∈ Finset.range J, (2 : ℝ) ^ j * (Real.pi ^ 2 / (12 * ((2 : ℝ) ^ j) ^ 2)) =
        (Real.pi ^ 2 / 12) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      rw [one_div, inv_pow]
      field_simp [h2j]
    rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    ring
  have hmain : Tendsto (fun t : ℝ =>
      ∑ j ∈ Finset.range J, (2 : ℝ) ^ j * (G ((2 : ℝ) ^ j * t) / (Real.log (1 / t) / t ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J))) := by
    rw [← hsum_val]
    exact tendsto_finsetSum (Finset.range J) fun j _ =>
      (tendsto_G_mul (show 0 < (2 : ℝ) ^ j by positivity)).const_mul ((2 : ℝ) ^ j)
  have hinv : Tendsto (fun t : ℝ => 1 / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun t : ℝ => Real.log (1 / t)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hev_main := hmain.eventually (Ioo_mem_nhds
    (show (Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J) - ε / 2 <
        (Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J) by linarith)
    (show (Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J) <
        (Real.pi ^ 2 / 6) * (1 - (1 / 2 : ℝ) ^ J) + ε / 2 by linarith))
  have hev_log := hlog_top.eventually (eventually_gt_atTop (162 : ℝ))
  filter_upwards [hev_main, hev_log, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht_main ht_log ht
  have ht0 : 0 < t := ht.1
  have hlogpos : 0 < Real.log (1 / t) := by linarith
  have hden : 0 < Real.log (1 / t) / t ^ 2 := div_pos hlogpos (sq_pos_of_pos ht0)
  have hsplit : G_neg t / (Real.log (1 / t) / t ^ 2) =
      (∑ j ∈ Finset.range J, (2 : ℝ) ^ j * (G ((2 : ℝ) ^ j * t) / (Real.log (1 / t) / t ^ 2))) +
        (2 : ℝ) ^ J * G_neg ((2 : ℝ) ^ J * t) / (Real.log (1 / t) / t ^ 2) := by
    rw [G_neg_eq_sum_G_add_G_neg ht0 J, add_div, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro j _; ring
  have hG_nn : 0 ≤ (2 : ℝ) ^ J * G_neg ((2 : ℝ) ^ J * t) := by
    apply mul_nonneg (by positivity)
    unfold G_neg
    apply tsum_nonneg
    intro m
    have hu1 : Real.exp (-((2 : ℝ) ^ J * t) * (m + 1 : ℝ)) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      have hpos : 0 < (2 : ℝ) ^ J * t := by positivity
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      nlinarith
    have hpos : 0 < 1 - Real.exp (-((2 : ℝ) ^ J * t) * (m + 1 : ℝ)) := by linarith
    positivity
  have hG_up : (2 : ℝ) ^ J * G_neg ((2 : ℝ) ^ J * t) / (Real.log (1 / t) / t ^ 2) ≤
      2 * ((Real.pi ^ 2 / 6) * (1 / 2 : ℝ) ^ J) := by
    have h1 := G_neg_upper_all (show 0 < (2 : ℝ) ^ J * t by positivity)
    have hlog_le : Real.log (1 / ((2 : ℝ) ^ J * t)) ≤ Real.log (1 / t) := by
      apply Real.log_le_log (by positivity)
      have h2J : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
      exact div_le_div_of_nonneg_left zero_le_one ht0 (by nlinarith)
    have hmax_le : max 0 (Real.log (1 / ((2 : ℝ) ^ J * t))) ≤ Real.log (1 / t) :=
      max_le hlogpos.le hlog_le
    have h2 : (2 : ℝ) ^ J * G_neg ((2 : ℝ) ^ J * t) ≤
        (2 : ℝ) ^ J * ((Real.pi ^ 2 / 6) * ((1 / ((2 : ℝ) ^ J * t) ^ 2) * (2 * Real.log (1 / t)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 := div_le_div_of_nonneg_right h2 hden.le
    refine h3.trans_eq ?_
    rw [div_pow, one_pow]
    have h2Jne : (2 : ℝ) ^ J ≠ 0 := by positivity
    field_simp [ht0.ne', hlogpos.ne', h2Jne]
  rw [Real.dist_eq, abs_lt, hsplit]
  have hrem_nn : 0 ≤ (2 : ℝ) ^ J * G_neg ((2 : ℝ) ^ J * t) / (Real.log (1 / t) / t ^ 2) :=
    div_nonneg hG_nn hden.le
  constructor <;> linarith [ht_main.1, ht_main.2]

lemma H_tail_le {t C : ℝ} (ht : 0 < t) (hC : 2 ≤ C) (M : ℕ) (hM : C - 1 ≤ t * (M : ℝ)) :
    H t - ∑ m ∈ Finset.range M, (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤
      2 * Real.exp (-(C - 1) / 2) * L (t / 2) := by
  have hsplit := (summable_H ht).sum_add_tsum_nat_add M
  have hdiff : H t - ∑ m ∈ Finset.range M,
      (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) =
      ∑' m : ℕ, (d ((m + M) + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)))) := by
    unfold H
    linarith [hsplit]
  rw [hdiff]
  have hsH_shift : Summable (fun m : ℕ =>
      (d ((m + M) + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) :=
    (summable_H ht).comp_injective (add_left_injective M)
  have hdom : Summable (fun m : ℕ =>
      2 * Real.exp (-(C - 1) / 2) *
        ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)))) :=
    ((summable_L (by linarith)).comp_injective (add_left_injective M)).mul_left _
  have h1 : (∑' m : ℕ, (d ((m + M) + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) ≤
      ∑' m : ℕ, 2 * Real.exp (-(C - 1) / 2) *
        ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := by
    apply Summable.tsum_le_tsum _ hsH_shift hdom
    intro m
    set u : ℝ := Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))
    have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
    have htm1 : 1 ≤ t * ((m + M : ℕ) + 1 : ℝ) := by nlinarith
    have hu_half : u ≤ 1 / 2 := by
      have hexp1 : 2 ≤ Real.exp (t * ((m + M : ℕ) + 1 : ℝ)) := by
        linarith [Real.add_one_le_exp (t * ((m + M : ℕ) + 1 : ℝ))]
      have hneg : -t * ((m + M : ℕ) + 1 : ℝ) = -(t * ((m + M : ℕ) + 1 : ℝ)) := by ring
      simp only [u, hneg, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      push_cast at hexp1
      exact hexp1
    have hlog : -Real.log (1 - u) ≤ 2 * u := by
      have h := neg_log_one_sub_le_div (by linarith : u < 1)
      have hdiv : u / (1 - u) ≤ 2 * u := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - u)]
        have hu0 : 0 ≤ u := Real.exp_pos _ |>.le
        nlinarith
      exact h.trans hdiv
    have hexp : u ≤ Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := by
      simp only [u]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
      (Nat.cast_nonneg (d ((m + M) + 1)))
    linarith
  have htail : (∑' m : ℕ, (d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) ≤
      L (t / 2) := by
    have hsp := (summable_L (show 0 < t / 2 by linarith)).sum_add_tsum_nat_add M
    have hnn : 0 ≤ ∑ m ∈ Finset.range M, (d (m + 1) : ℝ) * Real.exp (-(t / 2) * (m + 1 : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    unfold L
    linarith
  calc _ ≤ ∑' m : ℕ, 2 * Real.exp (-(C - 1) / 2) *
          ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := h1
    _ = 2 * Real.exp (-(C - 1) / 2) *
          ∑' m : ℕ, (d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) :=
        tsum_mul_left
    _ ≤ 2 * Real.exp (-(C - 1) / 2) * L (t / 2) :=
        mul_le_mul_of_nonneg_left htail (by positivity)

lemma G_neg_tail_le {t C : ℝ} (ht : 0 < t) (hC : 2 ≤ C) (M : ℕ) (hM : C - 1 ≤ t * (M : ℝ)) :
    G_neg t - ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤
      2 * Real.exp (-(C - 1) / 2) * L1 (t / 2) := by
  have hsplit := (summable_G_neg ht).sum_add_tsum_nat_add M
  have hdiff : G_neg t - ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) =
      ∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)))) := by
    unfold G_neg
    linarith [hsplit]
  rw [hdiff]
  have hsG_shift : Summable (fun m : ℕ =>
      (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) :=
    (summable_G_neg ht).comp_injective (add_left_injective M)
  have hdom : Summable (fun m : ℕ =>
      2 * Real.exp (-(C - 1) / 2) *
        ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
          Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)))) :=
    ((summable_L1 (by linarith)).comp_injective (add_left_injective M)).mul_left _
  have h1 : (∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) ≤
      ∑' m : ℕ, 2 * Real.exp (-(C - 1) / 2) *
        ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
          Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := by
    apply Summable.tsum_le_tsum _ hsG_shift hdom
    intro m
    set u : ℝ := Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))
    have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
    have htm1 : 1 ≤ t * ((m + M : ℕ) + 1 : ℝ) := by nlinarith
    have hu_half : u ≤ 1 / 2 := by
      have hexp1 : 2 ≤ Real.exp (t * ((m + M : ℕ) + 1 : ℝ)) := by
        linarith [Real.add_one_le_exp (t * ((m + M : ℕ) + 1 : ℝ))]
      have hneg : -t * ((m + M : ℕ) + 1 : ℝ) = -(t * ((m + M : ℕ) + 1 : ℝ)) := by ring
      simp only [u, hneg, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      push_cast at hexp1
      exact hexp1
    have hdiv : u / (1 - u) ≤ 2 * u := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - u)]
      have hu0 : 0 ≤ u := Real.exp_pos _ |>.le
      nlinarith
    have hexp : u ≤ Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := by
      simp only [u]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left (hdiv.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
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
  calc _ ≤ ∑' m : ℕ, 2 * Real.exp (-(C - 1) / 2) *
          ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
            Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := h1
    _ = 2 * Real.exp (-(C - 1) / 2) *
          ∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
            Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := tsum_mul_left
    _ ≤ 2 * Real.exp (-(C - 1) / 2) * L1 (t / 2) :=
        mul_le_mul_of_nonneg_left htail (by positivity)

lemma sum_neg_log_one_sub_le (M : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ m ∈ Finset.range M, (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤ (Real.pi ^ 2 / 6) / t := by
  have hts : ∀ m ∈ Finset.range M,
      HasSum (fun r : ℕ => (Real.exp (-t * (m + 1 : ℝ))) ^ (r + 1) / ((r + 1 : ℕ) : ℝ))
        (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) := by
    intro m _
    have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact hasSum_neg_log_one_sub (Real.exp_pos _).le hu1
  have hsum_eq : ∑ m ∈ Finset.range M, (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) =
      ∑' r : ℕ, ∑ m ∈ Finset.range M,
        (Real.exp (-t * (m + 1 : ℝ))) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) := by
    rw [Summable.tsum_finsetSum (fun m hm => (hts m hm).summable)]
    exact Finset.sum_congr rfl fun m hm => (hts m hm).tsum_eq.symm
  rw [hsum_eq]
  have hzeta : HasSum (fun r : ℕ => (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h
    simpa [one_div, add_comm] using h
  have hdom := hzeta.div_const t
  refine (Summable.tsum_le_tsum (fun r => ?_) (summable_sum fun m hm => (hts m hm).summable) hdom.summable).trans_eq hdom.tsum_eq
  have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  set s : ℝ := ((r + 1 : ℕ) : ℝ) * t
  have hs : 0 < s := by positivity
  have hrew : ∑ m ∈ Finset.range M,
      (Real.exp (-t * (m + 1 : ℝ))) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) =
      (1 / ((r + 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.range M, Real.exp (-s * (m + 1 : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Real.exp_nat_mul]
    have : ((r + 1 : ℕ) : ℝ) * (-t * (m + 1 : ℝ)) = -s * (m + 1 : ℝ) := by simp only [s]; ring
    rw [this]; ring
  rw [hrew]
  have hsum_exp : Summable (fun m : ℕ => Real.exp (-s * (m + 1 : ℝ))) := by
    have h := (summable_geometric_of_lt_one (Real.exp_pos (-s)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (Real.exp (-s))
    refine h.congr fun m => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have h1 : ∑ m ∈ Finset.range M, Real.exp (-s * (m + 1 : ℝ)) ≤ 1 / (Real.exp s - 1) := by
    rw [← tsum_exp_succ hs]
    exact Summable.sum_le_tsum (Finset.range M) (fun _ _ => (Real.exp_pos _).le) hsum_exp
  have h2 : 1 / (Real.exp s - 1) ≤ 1 / s :=
    div_le_div_of_nonneg_left zero_le_one hs (by linarith [Real.add_one_le_exp s])
  calc (1 / ((r + 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.range M, Real.exp (-s * (m + 1 : ℝ))
      ≤ (1 / ((r + 1 : ℕ) : ℝ)) * (1 / s) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = ((1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) / t := by
        simp only [s]
        field_simp [hr.ne', ht.ne']

/-! ### Section 4: Power series and mode bounds -/

lemma coeff_mul_x_pow_le_eval₂ (P : Polynomial ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (P.coeff n : ℝ) * x ^ n ≤ Polynomial.eval₂ (Nat.castRingHom ℝ) x P := by
  by_cases hn : n ∈ P.support
  · rw [Polynomial.eval₂_eq_sum]
    have h := Finset.single_le_sum (f := fun i => (P.coeff i : ℝ) * x ^ i)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx i)) hn
    simpa [Polynomial.sum_def] using h
  · rw [Polynomial.notMem_support_iff.mp hn]
    simp only [Nat.cast_zero, zero_mul]
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx i))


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
          by_contra h
          simp only [not_lt, Nat.le_zero] at h
          rw [h, mul_zero] at hq1
          omega
        have hq20 : 0 < q2 := by
          by_contra h
          simp only [not_lt, Nat.le_zero] at h
          rw [h, mul_zero] at hq2
          omega
        have h1 : (m1 + 1) / (a + 1) = q1 := by
          rw [hq1, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
        have h2 : (m2 + 1) / (a + 1) = q2 := by
          rw [hq2, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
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


/-- Truncated geometric polynomial `sum_{i=0}^{n} X^(m * i)`. -/
noncomputable def geomPoly (m n : ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℕ) ^ (m * i)

lemma coeff_geomPoly {m n k : ℕ} (hm : 1 ≤ m) (hk : k ≤ n) :
    (geomPoly m n).coeff k = if m ∣ k then 1 else 0 := by
  unfold geomPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  by_cases hdiv : m ∣ k
  · rw [if_pos hdiv]
    rcases hdiv with ⟨q, rfl⟩
    have hqn : q ≤ n := le_trans (Nat.le_mul_of_pos_left q hm) hk
    have hmem : q ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hqn)
    rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hi
      have hne : m * q ≠ m * i := fun h => hi (Nat.eq_of_mul_eq_mul_left hm h).symm
      rw [if_neg hne]
    · intro h; exact (h hmem).elim
  · rw [if_neg hdiv]
    apply Finset.sum_eq_zero
    intro i _
    have hne : k ≠ m * i := fun h => hdiv ⟨i, h⟩
    rw [if_neg hne]

/-- Two power series agree on all coefficients up to degree `n`. -/
def EqUpTo (n : ℕ) (f g : PowerSeries ℕ) : Prop :=
  ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g

lemma eqUpTo_refl (n : ℕ) (f : PowerSeries ℕ) : EqUpTo n f f :=
  fun _ _ => rfl

lemma eqUpTo_mul {n : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℕ}
    (h1 : EqUpTo n f₁ g₁) (h2 : EqUpTo n f₂ g₂) :
    EqUpTo n (f₁ * f₂) (g₁ * g₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

lemma eqUpTo_pow {n : ℕ} {f g : PowerSeries ℕ} (h : EqUpTo n f g) (e : ℕ) :
    EqUpTo n (f ^ e) (g ^ e) := by
  induction e with
  | zero => simp [eqUpTo_refl]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact eqUpTo_mul ih h

lemma eqUpTo_finsetProd {ι : Type*} [DecidableEq ι] {n : ℕ} (s : Finset ι)
    (f g : ι → PowerSeries ℕ) (h : ∀ i ∈ s, EqUpTo n (f i) (g i)) :
    EqUpTo n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => simp [eqUpTo_refl]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqUpTo_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma a_eq_poly_coeff (n : ℕ) :
    a n = (∏ m ∈ Finset.Icc 1 n,
      (((1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ 2 * geomPoly m n) ^ d m)).coeff n := by
  let P : Polynomial ℕ := ∏ m ∈ Finset.Icc 1 n,
    (((1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ 2 * geomPoly m n) ^ d m)
  have heq : EqUpTo n
      (∏ m ∈ Finset.Icc 1 n,
        (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ 2 * geom m) ^ d m))
      (P : PowerSeries ℕ) := by
    have hcoe : (P : PowerSeries ℕ) = ∏ m ∈ Finset.Icc 1 n,
        (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ 2 * (geomPoly m n : PowerSeries ℕ)) ^ d m) := by
      have hprod_coe : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℕ),
          ((∏ m ∈ s, g m : Polynomial ℕ) : PowerSeries ℕ) = ∏ m ∈ s, (g m : PowerSeries ℕ) := by
        intro s g
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]
      simp only [P, hprod_coe, Polynomial.coe_pow, Polynomial.coe_mul, Polynomial.coe_add,
        Polynomial.coe_one, Polynomial.coe_X]
    rw [hcoe]
    apply eqUpTo_finsetProd
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    apply eqUpTo_pow
    apply eqUpTo_mul (eqUpTo_refl n _)
    intro k hk
    rw [Polynomial.coeff_coe, coeff_geomPoly hm1 hk]
    simp [geom]
  have h := heq n le_rfl
  rw [Polynomial.coeff_coe] at h
  exact h

lemma eval₂_geomPoly_le (m n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ^ m < 1) :
    Polynomial.eval₂ (Nat.castRingHom ℝ) x (geomPoly m n) ≤ 1 / (1 - x ^ m) := by
  unfold geomPoly
  rw [Polynomial.eval₂_finsetSum]
  have heval : ∑ i ∈ Finset.range (n + 1),
      Polynomial.eval₂ (Nat.castRingHom ℝ) x ((Polynomial.X : Polynomial ℕ) ^ (m * i)) =
      ∑ i ∈ Finset.range (n + 1), (x ^ m) ^ i := by
    apply Finset.sum_congr rfl
    intro i _
    simp [Polynomial.eval₂_pow, Polynomial.eval₂_X, pow_mul]
  rw [heval, geom_sum_eq (ne_of_lt hx1)]
  have h1 : 0 < 1 - x ^ m := by linarith
  have h2 : 0 ≤ (x ^ m) ^ (n + 1) := pow_nonneg (pow_nonneg hx0 m) (n + 1)
  have hrew : ((x ^ m) ^ (n + 1) - 1) / (x ^ m - 1) = (1 - (x ^ m) ^ (n + 1)) / (1 - x ^ m) := by
    field_simp [h1.ne', (show x ^ m - 1 ≠ 0 by linarith)]
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

lemma log_a_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (a n : ℝ) ≤ t * (n : ℝ) + (2 * F t + H t) := by
  by_cases ha : a n = 0
  · rw [ha, Nat.cast_zero, Real.log_zero]
    have hF : 0 ≤ F t := tsum_nonneg fun m =>
      mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by linarith [Real.exp_pos (-t * (m + 1 : ℝ))]))
    have hH : 0 ≤ H t := tsum_nonneg fun m => by
      have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact mul_nonneg (Nat.cast_nonneg _) (neg_log_one_sub_nonneg (Real.exp_pos _).le hu1)
    positivity
  · have hapos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    let P : Polynomial ℕ := ∏ m ∈ Finset.Icc 1 n,
      (((1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ 2 * geomPoly m n) ^ d m)
    have hP : (a n : ℝ) * (Real.exp (-t)) ^ n ≤
        Polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-t)) P := by
      rw [a_eq_poly_coeff n]
      exact coeff_mul_x_pow_le_eval₂ P n (Real.exp_pos _).le
    have heval : Polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-t)) P ≤
        ∏ m ∈ Finset.Icc 1 n,
          ((1 + Real.exp (-t * (m : ℝ))) ^ 2 / (1 - Real.exp (-t * (m : ℝ)))) ^ d m := by
      simp only [P, Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
      apply Finset.prod_le_prod
      · intro m _
        have hgp : 0 ≤ Polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-t)) (geomPoly m n) := by
          unfold geomPoly
          rw [Polynomial.eval₂_finsetSum]
          exact Finset.sum_nonneg fun i _ => by simp; positivity
        positivity
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hxm : (Real.exp (-t)) ^ m = Real.exp (-t * (m : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hxm1 : (Real.exp (-t)) ^ m < 1 := by
          rw [hxm]
          have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
          exact Real.exp_lt_one_iff.mpr (by nlinarith)
        have hgp := eval₂_geomPoly_le m n (Real.exp_pos _).le hxm1
        rw [hxm] at hgp ⊢
        apply pow_le_pow_left₀
        · have hgp0 : 0 ≤ Polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-t)) (geomPoly m n) := by
            unfold geomPoly
            rw [Polynomial.eval₂_finsetSum]
            exact Finset.sum_nonneg fun i _ => by simp; positivity
          positivity
        · have hmul := mul_le_mul_of_nonneg_left hgp (by positivity : (0 : ℝ) ≤ (1 + Real.exp (-t * (m : ℝ))) ^ 2)
          simpa [div_eq_mul_inv] using hmul
    have hP2 := hP.trans heval
    have hlog := Real.log_le_log (mul_pos hapos (pow_pos (Real.exp_pos _) _)) hP2
    rw [Real.log_mul hapos.ne' (pow_pos (Real.exp_pos _) _).ne', Real.log_pow, Real.log_exp] at hlog
    have hprod_ne : ∀ m ∈ Finset.Icc 1 n,
        (((1 + Real.exp (-t * (m : ℝ))) ^ 2 / (1 - Real.exp (-t * (m : ℝ)))) ^ d m) ≠ 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hu1 : Real.exp (-t * (m : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have h1u : 0 < 1 - Real.exp (-t * (m : ℝ)) := by linarith
      positivity
    rw [Real.log_prod hprod_ne] at hlog
    have hsum_eq : ∑ m ∈ Finset.Icc 1 n,
        Real.log (((1 + Real.exp (-t * (m : ℝ))) ^ 2 / (1 - Real.exp (-t * (m : ℝ)))) ^ d m) =
        2 * (∑ m ∈ Finset.range n, (d (m + 1) : ℝ) * Real.log (1 + Real.exp (-t * (m + 1 : ℝ)))) +
        (∑ m ∈ Finset.range n, (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))) := by
      have hbij : ∑ m ∈ Finset.Icc 1 n,
          Real.log (((1 + Real.exp (-t * (m : ℝ))) ^ 2 / (1 - Real.exp (-t * (m : ℝ)))) ^ d m) =
          ∑ m ∈ Finset.range n,
            Real.log (((1 + Real.exp (-t * (m + 1 : ℝ))) ^ 2 / (1 - Real.exp (-t * (m + 1 : ℝ)))) ^ d (m + 1)) := by
        symm
        apply Finset.sum_bij (fun m _ => m + 1)
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · intro m₁ _ m₂ _ h; omega
        · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _; push_cast; rfl
      rw [hbij, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have h1u : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
      rw [Real.log_pow, Real.log_div (by positivity) h1u.ne', Real.log_pow]
      push_cast
      ring
    rw [hsum_eq] at hlog
    have hF_le : (∑ m ∈ Finset.range n, (d (m + 1) : ℝ) * Real.log (1 + Real.exp (-t * (m + 1 : ℝ)))) ≤ F t :=
      Summable.sum_le_tsum (Finset.range n)
        (fun m _ => mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by linarith [Real.exp_pos (-t * (m + 1 : ℝ))])))
        (summable_F ht)
    have hH_le : (∑ m ∈ Finset.range n, (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))) ≤ H t :=
      Summable.sum_le_tsum (Finset.range n)
        (fun m _ => by
          have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
          exact mul_nonneg (Nat.cast_nonneg _) (neg_log_one_sub_nonneg (Real.exp_pos _).le hu1))
        (summable_H ht)
    linarith

lemma sum_range_choose_add (D j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), Nat.choose (i + D) i = Nat.choose (j + D + 1) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : j + 1 + D = j + D + 1 := by omega
    rw [h1]
    exact (Nat.choose_succ_succ (j + D + 1) j).symm

lemma coeff_geomPoly_one_pow_le (N D : ℕ) (hD : 1 ≤ D) (j : ℕ) :
    ((geomPoly 1 N) ^ D).coeff j ≤ Nat.choose (j + D - 1) j := by
  induction D, hD using Nat.le_induction generalizing j with
  | base =>
    simp only [pow_one, Nat.add_sub_cancel, Nat.choose_self]
    unfold geomPoly
    rw [Polynomial.finsetSum_coeff]
    simp_rw [one_mul, Polynomial.coeff_X_pow]
    by_cases hj : j < N + 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; rw [if_neg (Ne.symm hi)]
      · intro h; exact (h (Finset.mem_range.mpr hj)).elim
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le 1
      · intro i hi
        have hin : i < N + 1 := Finset.mem_range.mp hi
        rw [if_neg (by omega)]
  | succ D hD ih =>
    rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((geomPoly 1 N) ^ D).coeff a * (geomPoly 1 N).coeff b) j]
    have hterm : ∀ i ∈ Finset.range (j + 1),
        ((geomPoly 1 N) ^ D).coeff i * (geomPoly 1 N).coeff (j - i) ≤ Nat.choose (i + (D - 1)) i := by
      intro i _
      have h1 : ((geomPoly 1 N) ^ D).coeff i ≤ Nat.choose (i + (D - 1)) i := by
        simpa [Nat.add_sub_assoc hD] using ih i
      have h2 : (geomPoly 1 N).coeff (j - i) ≤ 1 := by
        unfold geomPoly
        rw [Polynomial.finsetSum_coeff]
        simp_rw [one_mul, Polynomial.coeff_X_pow]
        by_cases hji : j - i < N + 1
        · rw [Finset.sum_eq_single (j - i)]
          · simp
          · intro r _ hr; rw [if_neg (Ne.symm hr)]
          · intro h; exact (h (Finset.mem_range.mpr hji)).elim
        · rw [Finset.sum_eq_zero]
          · exact Nat.zero_le 1
          · intro r hr
            have hrn : r < N + 1 := Finset.mem_range.mp hr
            rw [if_neg (by omega)]
      calc ((geomPoly 1 N) ^ D).coeff i * (geomPoly 1 N).coeff (j - i)
          ≤ Nat.choose (i + (D - 1)) i * 1 := Nat.mul_le_mul h1 h2
        _ = Nat.choose (i + (D - 1)) i := mul_one _
    calc ∑ i ∈ Finset.range (j + 1), ((geomPoly 1 N) ^ D).coeff i * (geomPoly 1 N).coeff (j - i)
        ≤ ∑ i ∈ Finset.range (j + 1), Nat.choose (i + (D - 1)) i := Finset.sum_le_sum hterm
      _ = Nat.choose (j + (D - 1) + 1) j := sum_range_choose_add (D - 1) j
      _ = Nat.choose (j + (D + 1) - 1) j := by congr 1; omega

lemma neg_binomial_mode_ineq (D : ℕ) (hD : 1 ≤ D) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let j₀ : ℕ := ⌊((D : ℝ) - 1) * (x / (1 - x))⌋₊
    (1 - x)⁻¹ ^ D / ((2 * (D : ℝ) + 3) / (1 - x)) ≤
      (Nat.choose (j₀ + D - 1) j₀ : ℝ) * x ^ j₀ := by
  intro j₀
  let w : ℕ → ℝ := fun j => (Nat.choose (j + D - 1) j : ℝ) * x ^ j
  have h1x : 0 < 1 - x := by linarith
  have hD1 : (0 : ℝ) ≤ (D : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hch_rel : ∀ j : ℕ,
      ((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + D - 1) (j + 1) : ℝ) =
      ((j + D : ℕ) : ℝ) * (Nat.choose (j + D - 1) j : ℝ) := by
    intro j
    have h := Nat.add_one_mul_choose_eq (j + D - 1) j
    have heq1 : j + D - 1 + 1 = j + D := by omega
    have heq2 : j + 1 + D - 1 = j + D := by omega
    rw [heq1] at h
    rw [heq2]
    have hnat : (j + 1) * Nat.choose (j + D) (j + 1) = (j + D) * Nat.choose (j + D - 1) j := by
      linarith
    exact_mod_cast hnat
  have hinc : ∀ j < j₀, w j ≤ w (j + 1) := by
    intro j hj
    have hjfl : j + 1 ≤ j₀ := Nat.succ_le_of_lt hj
    have hjp : ((j + 1 : ℕ) : ℝ) ≤ ((D : ℝ) - 1) * (x / (1 - x)) :=
      (Nat.le_floor_iff (by positivity)).mp hjfl
    have hmul : ((j + 1 : ℕ) : ℝ) * (1 - x) ≤ ((D : ℝ) - 1) * x := by
      have h := mul_le_mul_of_nonneg_right hjp h1x.le
      rwa [mul_assoc, div_mul_cancel₀ _ h1x.ne'] at h
    have hratio : ((j + 1 : ℕ) : ℝ) ≤ ((j + D : ℕ) : ℝ) * x := by
      push_cast at hmul ⊢
      linarith
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((j + 1 : ℕ) : ℝ) * w j ≤ ((j + 1 : ℕ) : ℝ) * w (j + 1) := by
      simp only [w, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose (j + D - 1) j : ℝ) * x ^ j)
          ≤ (((j + D : ℕ) : ℝ) * x) * ((Nat.choose (j + D - 1) j : ℝ) * x ^ j) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (((j + D : ℕ) : ℝ) * (Nat.choose (j + D - 1) j : ℝ)) * (x ^ j * x) := by ring
        _ = (((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + D - 1) (j + 1) : ℝ)) * (x ^ j * x) := by rw [hch_rel j]
        _ = ((j + 1 : ℕ) : ℝ) * ((Nat.choose (j + 1 + D - 1) (j + 1) : ℝ) * (x ^ j * x)) := by ring
    exact le_of_mul_le_mul_left hstep hpos
  have hdec : ∀ j, j₀ ≤ j → w (j + 1) ≤ w j := by
    intro j hj
    have hjp : ((D : ℝ) - 1) * (x / (1 - x)) < ((j + 1 : ℕ) : ℝ) := by
      have h1 : ((D : ℝ) - 1) * (x / (1 - x)) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (j₀ : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hj
      linarith
    have hmul : ((D : ℝ) - 1) * x < ((j + 1 : ℕ) : ℝ) * (1 - x) := by
      have h := mul_lt_mul_of_pos_right hjp h1x
      rwa [mul_assoc, div_mul_cancel₀ _ h1x.ne'] at h
    have hratio : ((j + D : ℕ) : ℝ) * x ≤ ((j + 1 : ℕ) : ℝ) := by
      push_cast at hmul ⊢
      linarith
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((j + 1 : ℕ) : ℝ) * w (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * w j := by
      simp only [w, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose (j + 1 + D - 1) (j + 1) : ℝ) * (x ^ j * x))
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + D - 1) (j + 1) : ℝ)) * (x ^ j * x) := by ring
        _ = (((j + D : ℕ) : ℝ) * (Nat.choose (j + D - 1) j : ℝ)) * (x ^ j * x) := by rw [hch_rel j]
        _ = (((j + D : ℕ) : ℝ) * x) * ((Nat.choose (j + D - 1) j : ℝ) * x ^ j) := by ring
        _ ≤ ((j + 1 : ℕ) : ℝ) * ((Nat.choose (j + D - 1) j : ℝ) * x ^ j) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
    exact le_of_mul_le_mul_left hstep hpos
  have hmax : ∀ j : ℕ, w j ≤ w j₀ := by
    intro j
    rcases le_total j j₀ with hj | hj
    · have haux : ∀ m, j ≤ m → m ≤ j₀ → w j ≤ w m := by
        intro m hjm hmj
        induction m, hjm using Nat.le_induction with
        | base => exact le_rfl
        | succ m _ ih => exact (ih (Nat.le_of_succ_le hmj)).trans (hinc m hmj)
      exact haux j₀ hj le_rfl
    · induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact (hdec m hm).trans ih
  let J : ℕ := ⌈2 * (D : ℝ) / (1 - x)⌉₊
  let q : ℝ := (1 + x) / 2
  have hq0 : 0 ≤ q := by simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  have htail_step : ∀ j, J ≤ j → w (j + 1) ≤ q * w j := by
    intro j hj
    have hjJ : 2 * (D : ℝ) / (1 - x) ≤ ((j + 1 : ℕ) : ℝ) := by
      have h1 : 2 * (D : ℝ) / (1 - x) ≤ (J : ℝ) := Nat.le_ceil _
      have h2 : (J : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hj
      linarith
    have hmul : 2 * (D : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (1 - x) := by
      have h := mul_le_mul_of_nonneg_right hjJ h1x.le
      rwa [div_mul_cancel₀ _ h1x.ne'] at h
    have hratio : ((j + D : ℕ) : ℝ) * x ≤ q * ((j + 1 : ℕ) : ℝ) := by
      simp only [q]
      push_cast at hmul ⊢
      nlinarith
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((j + 1 : ℕ) : ℝ) * w (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * (q * w j) := by
      simp only [w, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose (j + 1 + D - 1) (j + 1) : ℝ) * (x ^ j * x))
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + D - 1) (j + 1) : ℝ)) * (x ^ j * x) := by ring
        _ = (((j + D : ℕ) : ℝ) * (Nat.choose (j + D - 1) j : ℝ)) * (x ^ j * x) := by rw [hch_rel j]
        _ = (((j + D : ℕ) : ℝ) * x) * ((Nat.choose (j + D - 1) j : ℝ) * x ^ j) := by ring
        _ ≤ (q * ((j + 1 : ℕ) : ℝ)) * ((Nat.choose (j + D - 1) j : ℝ) * x ^ j) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = ((j + 1 : ℕ) : ℝ) * (q * ((Nat.choose (j + D - 1) j : ℝ) * x ^ j)) := by ring
    exact le_of_mul_le_mul_left hstep hpos
  have htail_pow : ∀ r : ℕ, w (J + r) ≤ w j₀ * q ^ r := by
    intro r
    induction r with
    | zero => simpa using hmax J
    | succ r ih =>
      have hstep := htail_step (J + r) (Nat.le_add_right J r)
      have h1 : J + (r + 1) = (J + r) + 1 := by omega
      rw [h1, pow_succ]
      calc w (J + r + 1) ≤ q * w (J + r) := hstep
        _ ≤ q * (w j₀ * q ^ r) := mul_le_mul_of_nonneg_left ih hq0
        _ = w j₀ * (q ^ r * q) := by ring
  have hdom : Summable (fun r : ℕ => w j₀ * q ^ r) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (w j₀)
  have hw_shift_sum : Summable (fun r : ℕ => w (J + r)) :=
    Summable.of_nonneg_of_le (fun r => by simp only [w]; positivity) htail_pow hdom
  have hw_sum : Summable w := (summable_nat_add_iff J).mp (by simpa [add_comm] using hw_shift_sum)
  have htsum_le : ∑' j : ℕ, w j ≤ ((2 * (D : ℝ) + 3) / (1 - x)) * w j₀ := by
    rw [← hw_sum.sum_add_tsum_nat_add J]
    have hpart1 : ∑ j ∈ Finset.range J, w j ≤ (J : ℝ) * w j₀ := by
      calc ∑ j ∈ Finset.range J, w j
          ≤ ∑ _j ∈ Finset.range J, w j₀ := Finset.sum_le_sum fun j _ => hmax j
        _ = (J : ℝ) * w j₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpart2 : ∑' r : ℕ, w (r + J) ≤ (2 / (1 - x)) * w j₀ := by
      have h1 : (∑' r : ℕ, w (r + J)) ≤ ∑' r : ℕ, w j₀ * q ^ r := by
        apply Summable.tsum_le_tsum (fun r => by simpa [add_comm] using htail_pow r)
          (by simpa [add_comm] using hw_shift_sum) hdom
      have h2 : ∑' r : ℕ, w j₀ * q ^ r = w j₀ * (1 - q)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
      have hqinv : (1 - q)⁻¹ = 2 / (1 - x) := by
        have h1q : 1 - q = (1 - x) / 2 := by simp only [q]; ring
        rw [h1q, inv_div]
      rw [h2, hqinv] at h1
      linarith
    have hJ_le : (J : ℝ) ≤ 2 * (D : ℝ) / (1 - x) + 1 := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * (D : ℝ) / (1 - x) by positivity)
      linarith
    have hcoef : (J : ℝ) + 2 / (1 - x) ≤ (2 * (D : ℝ) + 3) / (1 - x) := by
      have h1le : (1 : ℝ) ≤ 1 / (1 - x) := by rw [one_le_div h1x]; linarith
      have hrew : (2 * (D : ℝ) + 3) / (1 - x) = 2 * (D : ℝ) / (1 - x) + 1 / (1 - x) + 2 / (1 - x) := by ring
      linarith
    have hw0 : 0 ≤ w j₀ := by simp only [w]; positivity
    calc ∑ j ∈ Finset.range J, w j + ∑' r : ℕ, w (r + J)
        ≤ (J : ℝ) * w j₀ + (2 / (1 - x)) * w j₀ := add_le_add hpart1 hpart2
      _ = ((J : ℝ) + 2 / (1 - x)) * w j₀ := by ring
      _ ≤ ((2 * (D : ℝ) + 3) / (1 - x)) * w j₀ := mul_le_mul_of_nonneg_right hcoef hw0
  have hinv_le : (1 - x)⁻¹ ^ D ≤ ∑' j : ℕ, w j := by
    have hgeom : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range (N + 1), x ^ i) ^ D)
        atTop (nhds ((1 - x)⁻¹ ^ D)) := by
      have h1 := (hasSum_geometric_of_lt_one hx0.le hx1).tendsto_sum_nat
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      exact h2.pow D
    apply le_of_tendsto hgeom
    filter_upwards with N
    have heval : (∑ i ∈ Finset.range (N + 1), x ^ i) ^ D =
        Polynomial.eval₂ (Nat.castRingHom ℝ) x ((geomPoly 1 N) ^ D) := by
      rw [Polynomial.eval₂_pow]
      congr 1
      unfold geomPoly
      rw [Polynomial.eval₂_finsetSum]
      apply Finset.sum_congr rfl
      intro i _
      simp
    rw [heval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    calc ∑ j ∈ ((geomPoly 1 N) ^ D).support, ((((geomPoly 1 N) ^ D).coeff j : ℕ) : ℝ) * x ^ j
        ≤ ∑ j ∈ ((geomPoly 1 N) ^ D).support, w j := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast coeff_geomPoly_one_pow_le N D hD j) (pow_nonneg hx0.le j)
      _ ≤ ∑' j : ℕ, w j :=
          Summable.sum_le_tsum _ (fun j _ => by simp only [w]; positivity) hw_sum
  rw [div_le_iff₀ (by positivity)]
  have h1 := hinv_le.trans htsum_le
  linarith

lemma coeff_mul_ge_ps (f g : PowerSeries ℕ) (i j : ℕ) :
    PowerSeries.coeff i f * PowerSeries.coeff j g ≤ PowerSeries.coeff (i + j) (f * g) := by
  rw [PowerSeries.coeff_mul]
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by simp
  exact Finset.single_le_sum (f := fun p => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)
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

lemma coeff_one_add_X_pow_ge_ps (m D j : ℕ) (hj : j ≤ D) :
    Nat.choose D j ≤ PowerSeries.coeff (m * j) ((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ D) := by
  have hcoe : ((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ D) =
      (((1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ D : Polynomial ℕ) : PowerSeries ℕ) := by
    simp
  rw [hcoe, Polynomial.coeff_coe, add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hmem : j ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have h := Finset.single_le_sum
    (f := fun i => ((Polynomial.X ^ m) ^ i * (1 : Polynomial ℕ) ^ (D - i) *
      (Nat.choose D i : Polynomial ℕ)).coeff (m * j))
    (fun _ _ => Nat.zero_le _) hmem
  refine le_trans (le_of_eq ?_) h
  simp [← pow_mul]

lemma coeff_geom_pow_ge (m D : ℕ) (hm : 1 ≤ m) (hD : 1 ≤ D) (j : ℕ) :
    Nat.choose (j + D - 1) j ≤ PowerSeries.coeff (m * j) ((geom m) ^ D) := by
  induction D, hD using Nat.le_induction generalizing j with
  | base =>
    simp [geom]
  | succ D hD ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hinj : Set.InjOn (fun i : ℕ => (m * i, m * (j - i))) (Finset.range (j + 1) : Set ℕ) := by
      intro i₁ _ i₂ _ h
      have h1 : m * i₁ = m * i₂ := congr_arg Prod.fst h
      exact Nat.eq_of_mul_eq_mul_left hm h1
    have hsub : (Finset.range (j + 1)).image (fun i : ℕ => (m * i, m * (j - i))) ⊆
        Finset.HasAntidiagonal.antidiagonal (m * j) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      simp only [Finset.HasAntidiagonal.mem_antidiagonal]
      have : i + (j - i) = j := by omega
      calc m * i + m * (j - i) = m * (i + (j - i)) := (Nat.mul_add m i (j - i)).symm
        _ = m * j := by rw [this]
    have hsum_le : ∑ p ∈ (Finset.range (j + 1)).image (fun i : ℕ => (m * i, m * (j - i))),
        PowerSeries.coeff p.1 ((geom m) ^ D) * PowerSeries.coeff p.2 (geom m) ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m * j),
          PowerSeries.coeff p.1 ((geom m) ^ D) * PowerSeries.coeff p.2 (geom m) :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)] at hsum_le
    have hterm : ∀ i ∈ Finset.range (j + 1),
        Nat.choose (i + (D - 1)) i ≤
          PowerSeries.coeff (m * i) ((geom m) ^ D) * PowerSeries.coeff (m * (j - i)) (geom m) := by
      intro i _
      have hg : PowerSeries.coeff (m * (j - i)) (geom m) = 1 := by simp [geom]
      rw [hg, mul_one]
      simpa [Nat.add_sub_assoc hD] using ih i
    calc Nat.choose (j + (D + 1) - 1) j
        = Nat.choose (j + (D - 1) + 1) j := by congr 1; omega
      _ = ∑ i ∈ Finset.range (j + 1), Nat.choose (i + (D - 1)) i := (sum_range_choose_add (D - 1) j).symm
      _ ≤ ∑ i ∈ Finset.range (j + 1),
            PowerSeries.coeff (m * i) ((geom m) ^ D) * PowerSeries.coeff (m * (j - i)) (geom m) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m * j),
            PowerSeries.coeff p.1 ((geom m) ^ D) * PowerSeries.coeff p.2 (geom m) := hsum_le

lemma prod_choose_le_a (n M : ℕ) (hM1 : 1 ≤ M) (hMn : M ≤ n) (k j : ℕ → ℕ)
    (hk : ∀ m < M, k m ≤ 2 * d (m + 1))
    (hS : ∑ m ∈ Finset.range M, (m + 1) * (k m + j m) ≤ n) :
    (∏ m ∈ Finset.range M,
      Nat.choose (2 * d (m + 1)) (k m) * Nat.choose (j m + d (m + 1) - 1) (j m)) ≤ a n := by
  set S : ℕ := ∑ m ∈ Finset.range M, (m + 1) * (k m + j m)
  set r : ℕ := n - S
  let f : ℕ → PowerSeries ℕ := fun m =>
    (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ 2 * geom m) ^ d m)
  let c : ℕ → ℕ := fun m =>
    if m = 1 then k 0 + j 0 + r
    else if m ≤ M then m * (k (m - 1) + j (m - 1))
    else 0
  have hsum : ∑ m ∈ Finset.Icc 1 n, c m = n := by
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 M ∪ (Finset.Icc 1 n \ Finset.Icc 1 M) :=
      (Finset.union_sdiff_of_subset (Finset.Icc_subset_Icc_right hMn)).symm
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have hrest : ∑ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, c m = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      simp only [Finset.mem_sdiff, Finset.mem_Icc] at hm
      simp only [c, if_neg (by omega : m ≠ 1), if_neg (by omega : ¬(m ≤ M))]
    rw [hrest, add_zero]
    have h1mem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩
    have hbij : ∑ m ∈ Finset.Icc 1 M, c m = S + r := by
      have hS_eq : S = ∑ m ∈ Finset.Icc 1 M, m * (k (m - 1) + j (m - 1)) := by
        unfold S
        apply Finset.sum_bij (fun m _ => m + 1)
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · intro m₁ _ m₂ _ h; omega
        · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _; simp
      rw [hS_eq, ← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h1mem]
      have hc1 : c 1 = k 0 + j 0 + r := by simp [c]
      have herase : ∑ m ∈ (Finset.Icc 1 M).erase 1, c m =
          ∑ m ∈ (Finset.Icc 1 M).erase 1, m * (k (m - 1) + j (m - 1)) := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.mem_erase, Finset.mem_Icc] at hm
        simp only [c, if_neg hm.1, if_pos hm.2.2]
      rw [hc1, herase]
      simp only [Nat.sub_self, one_mul]
      omega
    rw [hbij]
    omega
  have hge := coeff_finset_prod_ge_ps (Finset.Icc 1 n) f c
  rw [hsum] at hge
  have ha_eq : PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 n, f m) = a n := rfl
  rw [ha_eq] at hge
  refine le_trans ?_ hge
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 M ∪ (Finset.Icc 1 n \ Finset.Icc 1 M) :=
    (Finset.union_sdiff_of_subset (Finset.Icc_subset_Icc_right hMn)).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  have hprod2 : 1 ≤ ∏ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, PowerSeries.coeff (c m) (f m) := by
    apply Finset.one_le_prod'
    intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_Icc] at hm
    have hc0 : c m = 0 := by simp only [c, if_neg (by omega : m ≠ 1), if_neg (by omega : ¬(m ≤ M))]
    rw [hc0]
    have hfm : f m = (1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ (2 * d m) * (geom m) ^ d m := by
      simp only [f, mul_pow, ← pow_mul]
    rw [hfm]
    have hd1 : 1 ≤ d m := by
      unfold d
      exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
    have h1 := coeff_one_add_X_pow_ge_ps m (2 * d m) 0 (Nat.zero_le _)
    have h2 := coeff_geom_pow_ge m (d m) hm.1.1 hd1 0
    have h3 := coeff_mul_ge_ps ((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ (2 * d m)) ((geom m) ^ d m) 0 0
    simp only [mul_zero, Nat.choose_zero_right, add_zero] at h1 h2 h3
    calc 1 = 1 * 1 := by ring
      _ ≤ PowerSeries.coeff 0 ((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ (2 * d m)) *
            PowerSeries.coeff 0 ((geom m) ^ d m) := Nat.mul_le_mul h1 h2
      _ ≤ PowerSeries.coeff 0 ((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ (2 * d m) * (geom m) ^ d m) := h3
  have hprod1 : (∏ m ∈ Finset.range M,
        Nat.choose (2 * d (m + 1)) (k m) * Nat.choose (j m + d (m + 1) - 1) (j m)) ≤
      ∏ m ∈ Finset.Icc 1 M, PowerSeries.coeff (c m) (f m) := by
    have hbij : (∏ m ∈ Finset.range M,
          Nat.choose (2 * d (m + 1)) (k m) * Nat.choose (j m + d (m + 1) - 1) (j m)) =
        ∏ m ∈ Finset.Icc 1 M,
          Nat.choose (2 * d m) (k (m - 1)) * Nat.choose (j (m - 1) + d m - 1) (j (m - 1)) := by
      apply Finset.prod_bij (fun m _ => m + 1)
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro m₁ _ m₂ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; simp
    rw [hbij]
    apply Finset.prod_le_prod'
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hfm : f m = (1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ (2 * d m) * (geom m) ^ d m := by
      simp only [f, mul_pow, ← pow_mul]
    rw [hfm]
    have hd1 : 1 ≤ d m := by
      unfold d
      exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
    have hkm : k (m - 1) ≤ 2 * d m := by
      have h := hk (m - 1) (by omega)
      simpa [show m - 1 + 1 = m by omega] using h
    by_cases hm1 : m = 1
    · subst hm1
      have hc1 : c 1 = k 0 + (j 0 + r) := by simp [c]; omega
      rw [hc1]
      have hd_one : d 1 = 1 := by decide
      have h1 : Nat.choose (2 * d 1) (k 0) ≤
          PowerSeries.coeff (k 0) ((1 + (PowerSeries.X : PowerSeries ℕ) ^ 1) ^ (2 * d 1)) := by
        simpa [one_mul] using coeff_one_add_X_pow_ge_ps 1 (2 * d 1) (k 0) hkm
      have h2 : Nat.choose (j 0 + d 1 - 1) (j 0) ≤
          PowerSeries.coeff (j 0 + r) ((geom 1) ^ d 1) := by
        rw [hd_one, Nat.add_sub_cancel, Nat.choose_self, pow_one]
        simp [geom]
      exact (Nat.mul_le_mul h1 h2).trans (coeff_mul_ge_ps _ _ (k 0) (j 0 + r))
    · have hcm : c m = m * k (m - 1) + m * j (m - 1) := by
        simp only [c, if_neg hm1, if_pos hm.2, Nat.mul_add]
      rw [hcm]
      have h1 := coeff_one_add_X_pow_ge_ps m (2 * d m) (k (m - 1)) hkm
      have h2 := coeff_geom_pow_ge m (d m) hm.1 hd1 (j (m - 1))
      exact (Nat.mul_le_mul h1 h2).trans (coeff_mul_ge_ps _ _ (m * k (m - 1)) (m * j (m - 1)))
  calc (∏ m ∈ Finset.range M,
          Nat.choose (2 * d (m + 1)) (k m) * Nat.choose (j m + d (m + 1) - 1) (j m))
      = (∏ m ∈ Finset.range M,
          Nat.choose (2 * d (m + 1)) (k m) * Nat.choose (j m + d (m + 1) - 1) (j m)) * 1 := (mul_one _).symm
    _ ≤ (∏ m ∈ Finset.Icc 1 M, PowerSeries.coeff (c m) (f m)) *
          (∏ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, PowerSeries.coeff (c m) (f m)) :=
        Nat.mul_le_mul hprod1 hprod2

/-! ### Section 5: Asymptotic limits and main theorem -/

/-- Optimal Rankin saddle parameter `t_n = pi * sqrt (log n / (6 * n))`. -/
noncomputable def tn (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (Real.log (n : ℝ) / (6 * (n : ℝ)))

lemma tendsto_log_div_nat :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  simp only [one_mul, add_zero, pow_one] at h
  exact h.comp tendsto_natCast_atTop_atTop

lemma tendsto_tn_nhdsGT :
    Tendsto tn atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (6 * (n : ℝ))) atTop (nhds 0) := by
      have h := tendsto_log_div_nat.const_mul (1 / 6 : ℝ)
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
      (Real.log (Real.sqrt 6 / (c * Real.pi))) / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogn
  have hlim : Tendsto (fun n : ℕ =>
      Real.log (Real.sqrt 6 / (c * Real.pi)) / Real.log (n : ℝ) +
        (1 / 2 : ℝ) * (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (nhds (1 / 2 : ℝ)) := by
    have h := hconst.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hloglog).const_mul (1 / 2 : ℝ))
    simpa using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have htn : 1 / (c * tn n) =
      (Real.sqrt 6 / (c * Real.pi)) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    unfold tn
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
      Real.sqrt_div hn0.le]
    field_simp [hc.ne', hpi, (Real.sqrt_pos.mpr hlogpos).ne', (Real.sqrt_pos.mpr hn0).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
  rw [htn, Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_div hn0.ne' hlogpos.ne']
  field_simp [hlogpos.ne']

lemma tn_mul_n_div_denom {n : ℕ} (hn2 : 2 ≤ n) :
    tn n * (n : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) = Real.pi / 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  unfold tn
  have hrew : 2 * (n : ℝ) * Real.log (n : ℝ) / 3 = 4 * ((n : ℝ) * Real.log (n : ℝ) / 6) := by ring
  rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num,
    Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
    Real.sqrt_div (by positivity), Real.sqrt_mul hn0.le]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogpos).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
  field_simp [hsn, hsl, hs6]
  nlinarith [hsqn]

lemma log_div_tn_div_denom {n : ℕ} (hn2 : 2 ≤ n) :
    (Real.log (n : ℝ) / tn n) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) = 3 / Real.pi := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  unfold tn
  have hrew : 2 * (n : ℝ) * Real.log (n : ℝ) / 3 = 4 * ((n : ℝ) * Real.log (n : ℝ) / 6) := by ring
  rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num,
    Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
    Real.sqrt_div (by positivity), Real.sqrt_mul hn0.le]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogpos).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsql : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlogpos.le
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hsn, hsl, hs6, hpi]
  rw [hsq6, hsql]
  ring

lemma tendsto_Phi :
    Tendsto (fun t : ℝ => (2 * F t + H t) / (Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 3)) := by
  have h := (tendsto_F.const_mul 2).add tendsto_H
  have hval : 2 * (Real.pi ^ 2 / 12) + Real.pi ^ 2 / 6 = Real.pi ^ 2 / 3 := by ring
  rw [hval] at h
  refine h.congr fun t => ?_
  ring

lemma tendsto_Psi :
    Tendsto (fun t : ℝ => (2 * G t + G_neg t) / (Real.log (1 / t) / t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 3)) := by
  have h := (tendsto_G.const_mul 2).add tendsto_G_neg
  have hval : 2 * (Real.pi ^ 2 / 12) + Real.pi ^ 2 / 6 = Real.pi ^ 2 / 3 := by ring
  rw [hval] at h
  refine h.congr fun t => ?_
  ring

lemma eventually_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (a n : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) < Real.pi + ε := by
  have hPhi : Tendsto (fun n : ℕ => (2 * F (tn n) + H (tn n)) / (Real.log (1 / tn n) / tn n))
      atTop (nhds (Real.pi ^ 2 / 3)) :=
    tendsto_Phi.comp tendsto_tn_nhdsGT
  have hlog := tendsto_log_inv_tn_div_log (c := 1) one_pos
  simp only [one_mul] at hlog
  have hprod : Tendsto (fun n : ℕ =>
      (Real.pi / 2) + ((2 * F (tn n) + H (tn n)) / (Real.log (1 / tn n) / tn n)) *
        (Real.log (1 / tn n) / Real.log (n : ℝ)) * (3 / Real.pi))
      atTop (nhds Real.pi) := by
    have h := (tendsto_const_nhds (x := Real.pi / 2)).add ((hPhi.mul hlog).mul_const (3 / Real.pi))
    have hval : Real.pi / 2 + Real.pi ^ 2 / 3 * (1 / 2) * (3 / Real.pi) = Real.pi := by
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
  have hdenpos : 0 < Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) :=
    Real.sqrt_pos.mpr (by positivity)
  have hle := div_le_div_of_nonneg_right (log_a_le n htnpos) hdenpos.le
  have hterm1 := tn_mul_n_div_denom hn2
  have hterm2 : (2 * F (tn n) + H (tn n)) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) =
      ((2 * F (tn n) + H (tn n)) / (Real.log (1 / tn n) / tn n)) *
        (Real.log (1 / tn n) / Real.log (n : ℝ)) * (3 / Real.pi) := by
    have hratio := log_div_tn_div_denom hn2
    have hlog1 : 0 < Real.log (1 / tn n) := Real.log_pos (by rw [one_lt_div htnpos]; linarith [htn.2])
    rw [← hratio]
    field_simp [hlog1.ne', htnpos.ne', hlogpos.ne', hdenpos.ne']
  rw [add_div, hterm1, hterm2] at hle
  linarith

lemma tendsto_Psi_div_n {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (2 * G (c * tn n) + G_neg (c * tn n)) / (n : ℝ)) atTop (nhds (1 / c ^ 2)) := by
  have h1 := tendsto_Psi.comp (tendsto_c_tn_nhdsGT hc)
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc)).mul_const (6 / (Real.pi ^ 2 * c ^ 2))
  have hval : Real.pi ^ 2 / 3 * (1 / 2) * (6 / (Real.pi ^ 2 * c ^ 2)) = 1 / c ^ 2 := by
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
  have htn_sq : tn n ^ 2 = Real.pi ^ 2 * (Real.log (n : ℝ) / (6 * (n : ℝ))) := by
    unfold tn
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  simp only [Function.comp_apply]
  field_simp [ht0.ne', hlogt0.ne', hlogpos.ne', hn0.ne', hpi, hc.ne']
  rw [htn_sq]
  field_simp [hn0.ne']

lemma tendsto_L1_half_div_n {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => L1 (c * tn n / 2) / (n : ℝ))
      atTop (nhds (12 / (Real.pi ^ 2 * c ^ 2))) := by
  have hc2 : 0 < c / 2 := by linarith
  have h1 := (tendsto_L1_mul 1 le_rfl).comp (tendsto_c_tn_nhdsGT hc2)
  simp only [Nat.cast_one, one_mul, one_pow, div_one] at h1
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc2)).mul_const (24 / (Real.pi ^ 2 * c ^ 2))
  have hval : 1 * (1 / 2 : ℝ) * (24 / (Real.pi ^ 2 * c ^ 2)) = 12 / (Real.pi ^ 2 * c ^ 2) := by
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
  have htn_sq : tn n ^ 2 = Real.pi ^ 2 * (Real.log (n : ℝ) / (6 * (n : ℝ))) := by
    unfold tn
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [ht0.ne', hlogt0.ne', hlogt0', hlogpos.ne', hn0.ne', hpi, hc.ne']
  rw [htn_sq]
  field_simp [hn0.ne']
  ring

lemma tendsto_Phi_c_div_denom {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (2 * F (c * tn n) + H (c * tn n)) /
        Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3))
      atTop (nhds (Real.pi / (2 * c))) := by
  have h1 := tendsto_Phi.comp (tendsto_c_tn_nhdsGT hc)
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc)).mul_const (3 / (Real.pi * c))
  have hval : Real.pi ^ 2 / 3 * (1 / 2) * (3 / (Real.pi * c)) = Real.pi / (2 * c) := by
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
  have hdenpos : 0 < Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) :=
    Real.sqrt_pos.mpr (by positivity)
  have hratio : 3 / (Real.pi * c) =
      (Real.log (n : ℝ) / (c * tn n)) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) := by
    have h := log_div_tn_div_denom hn2
    rw [show 3 / (Real.pi * c) = (3 / Real.pi) / c by ring, ← h]
    field_simp [hc.ne', hdenpos.ne']
  simp only [Function.comp_apply]
  rw [hratio]
  field_simp [hlogt0.ne', ht0.ne', htn_ne, hlogpos.ne', hdenpos.ne']

lemma tendsto_L_half_div_denom {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => L (c * tn n / 2) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3))
      atTop (nhds (3 / (Real.pi * c))) := by
  have hc2 : 0 < c / 2 := by linarith
  have h1 := (tendsto_L_mul 1 le_rfl).comp (tendsto_c_tn_nhdsGT hc2)
  simp only [Nat.cast_one, one_mul, div_one] at h1
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc2)).mul_const (6 / (Real.pi * c))
  have hval : 1 * (1 / 2 : ℝ) * (6 / (Real.pi * c)) = 3 / (Real.pi * c) := by ring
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
  have hdenpos : 0 < Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) :=
    Real.sqrt_pos.mpr (by positivity)
  have hceq : c * tn n / 2 = c / 2 * tn n := by ring
  simp only [Function.comp_apply]
  rw [hceq]
  have hratio : 6 / (Real.pi * c) =
      (Real.log (n : ℝ) / (c / 2 * tn n)) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) := by
    have h := log_div_tn_div_denom hn2
    rw [show 6 / (Real.pi * c) = (3 / Real.pi) / (c / 2) by ring, ← h]
    field_simp [hc.ne', hdenpos.ne']
  rw [hratio]
  field_simp [hlogt0.ne', hlogt0', ht0.ne', htn_ne, hlogpos.ne', hdenpos.ne']

lemma tendsto_M2_div_n {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    Tendsto (fun n : ℕ => ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ))
      atTop (nhds 0) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun n : ℕ => (2 * C ^ 2 * 6 / (Real.pi ^ 2 * c ^ 2)) / Real.log (n : ℝ))
      atTop (nhds 0) := tendsto_const_nhds.div_atTop hlogn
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
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have ht_sq : (c * tn n) ^ 2 = c ^ 2 * Real.pi ^ 2 * (Real.log (n : ℝ) / (6 * (n : ℝ))) := by
      unfold tn
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    calc ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ)
        ≤ (2 * (C / (c * tn n)) ^ 2) / (n : ℝ) := div_le_div_of_nonneg_right hM2 hn0.le
      _ = (2 * C ^ 2 * 6 / (Real.pi ^ 2 * c ^ 2)) / Real.log (n : ℝ) := by
          rw [div_pow, ht_sq]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hn0.ne', hlogpos.ne', hpi, hc.ne']

lemma tendsto_err_div_denom {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    Tendsto (fun n : ℕ =>
      (2 * (⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 3) +
        (⌊C / (c * tn n)⌋₊ : ℝ) + (Real.pi ^ 2 / 6) / (c * tn n)) /
        Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3)) atTop (nhds 0) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun n : ℕ =>
      (2 * C * (Real.log (Real.log (n : ℝ) + 2) + 1 + Real.log 3) + C + Real.pi ^ 2 / 6) / Real.log (n : ℝ))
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
    have h2 := ((h1.comp hlogn).const_mul (2 * C)).add
      ((tendsto_const_nhds (x := 2 * C * (1 + Real.log 3) + C + Real.pi ^ 2 / 6)).div_atTop hlogn)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    ring
  have hdom := hlog_div.const_mul (3 / (Real.pi * c))
  simp only [mul_zero] at hdom
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [(tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < C / 2 by linarith))] with n htn
    have hMge : 1 ≤ ⌊C / (c * tn n)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div htn.1]; linarith [htn.2])
    have hM1 : (1 : ℝ) ≤ (⌊C / (c * tn n)⌋₊ : ℝ) := by exact_mod_cast hMge
    have hlogM : 0 ≤ Real.log (⌊C / (c * tn n)⌋₊ : ℝ) := Real.log_nonneg hM1
    have hlog2 : 0 ≤ Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have ht0 : 0 < c * tn n := htn.1
    positivity
  · filter_upwards [eventually_ge_atTop 2,
      (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < C / 2 by linarith)),
      (tendsto_M2_div_n hc hC).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn2 htn hMn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have ht0 : 0 < c * tn n := htn.1
    have hMge : 1 ≤ ⌊C / (c * tn n)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div ht0]; linarith [htn.2])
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
      Nat.floor_le (div_nonneg (by linarith) ht0.le)
    have hdenpos : 0 < Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) :=
      Real.sqrt_pos.mpr (by positivity)
    have hratio : (1 / (c * tn n)) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) =
        (3 / (Real.pi * c)) / Real.log (n : ℝ) := by
      have h := log_div_tn_div_denom hn2
      have h1 : (1 / (c * tn n)) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) =
          (1 / (c * Real.log (n : ℝ))) *
            ((Real.log (n : ℝ) / tn n) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3)) := by
        field_simp [hc.ne', hlogpos.ne', hdenpos.ne']
      rw [h1, h]
      ring
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlog2nn : 0 ≤ Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 3 := by
      have := Real.log_nonneg (show 1 ≤ Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2 by
        linarith [Real.log_nonneg hM1])
      linarith
    have hnum_le :
        2 * (⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 3) +
          (⌊C / (c * tn n)⌋₊ : ℝ) + (Real.pi ^ 2 / 6) / (c * tn n) ≤
        (1 / (c * tn n)) * (2 * C * (Real.log (Real.log (n : ℝ) + 2) + 1 + Real.log 3) + C + Real.pi ^ 2 / 6) := by
      have h1 : (⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 3) ≤
          (C / (c * tn n)) * (Real.log (Real.log (n : ℝ) + 2) + 1 + Real.log 3) :=
        mul_le_mul hMle (by linarith) hlog2nn (div_nonneg (by linarith) ht0.le)
      have h2 : (1 / (c * tn n)) * (2 * C * (Real.log (Real.log (n : ℝ) + 2) + 1 + Real.log 3) + C + Real.pi ^ 2 / 6) =
          2 * ((C / (c * tn n)) * (Real.log (Real.log (n : ℝ) + 2) + 1 + Real.log 3)) +
            C / (c * tn n) + (Real.pi ^ 2 / 6) / (c * tn n) := by ring
      linarith
    calc _ ≤ ((1 / (c * tn n)) * (2 * C * (Real.log (Real.log (n : ℝ) + 2) + 1 + Real.log 3) + C + Real.pi ^ 2 / 6)) /
            Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) :=
          div_le_div_of_nonneg_right hnum_le hdenpos.le
      _ = ((1 / (c * tn n)) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3)) *
            (2 * C * (Real.log (Real.log (n : ℝ) + 2) + 1 + Real.log 3) + C + Real.pi ^ 2 / 6) := by ring
      _ = (3 / (Real.pi * c)) *
            ((2 * C * (Real.log (Real.log (n : ℝ) + 2) + 1 + Real.log 3) + C + Real.pi ^ 2 / 6) / Real.log (n : ℝ)) := by
          rw [hratio]; ring

lemma log_a_lower_pointwise {n M : ℕ} {t C : ℝ}
    (ht0 : 0 < t) (hC2 : 2 ≤ C) (hM1 : 1 ≤ M) (hMn : M ≤ n) (hCM : C - 1 ≤ t * (M : ℝ))
    (hS_ok : (2 * G t + G_neg t) + (M : ℝ) ^ 2 ≤ (n : ℝ)) :
    t * ((2 * G t + G_neg t) - 4 * Real.exp (-(C - 1) / 2) * L1 (t / 2) - 2 * (M : ℝ) ^ 2) +
      ((2 * F t + H t) - 4 * Real.exp (-(C - 1) / 2) * L (t / 2)) -
      (2 * (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1 + Real.log 3) +
        (M : ℝ) + (Real.pi ^ 2 / 6) / t) ≤ Real.log (a n : ℝ) := by
  let k : ℕ → ℕ := fun m =>
    min (2 * d (m + 1)) ⌊(((2 * d (m + 1) : ℕ) : ℝ) + 1) *
      (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))))⌋₊
  let j : ℕ → ℕ := fun m =>
    ⌊((d (m + 1) : ℝ) - 1) *
      (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))⌋₊
  let S : ℕ := ∑ m ∈ Finset.range M, (m + 1) * (k m + j m)
  have hk_bounds : ∀ m : ℕ,
      2 * (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) - 1 ≤
        (k m : ℝ) ∧
      (k m : ℝ) ≤
        2 * (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) + 1 := by
    intro m
    set p : ℝ := Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := div_le_one_of_le₀ (by linarith [Real.exp_pos (-t * (m + 1 : ℝ))]) (by positivity)
    constructor
    · by_cases hmin : 2 * d (m + 1) ≤ ⌊(((2 * d (m + 1) : ℕ) : ℝ) + 1) * p⌋₊
      · have hkeq : k m = 2 * d (m + 1) := min_eq_left hmin
        rw [hkeq]
        push_cast
        have : 2 * (d (m + 1) : ℝ) * p ≤ 2 * (d (m + 1) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hp1 (by positivity)
        linarith
      · have hkeq : k m = ⌊(((2 * d (m + 1) : ℕ) : ℝ) + 1) * p⌋₊ := min_eq_right (le_of_not_ge hmin)
        rw [hkeq]
        have hlt : (((2 * d (m + 1) : ℕ) : ℝ) + 1) * p < (⌊(((2 * d (m + 1) : ℕ) : ℝ) + 1) * p⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hcast : ((2 * d (m + 1) : ℕ) : ℝ) = 2 * (d (m + 1) : ℝ) := by push_cast; rfl
        nlinarith
    · have hle1 : (k m : ℝ) ≤ (⌊(((2 * d (m + 1) : ℕ) : ℝ) + 1) * p⌋₊ : ℝ) :=
        Nat.cast_le.mpr (min_le_right _ _)
      have hle2 : (⌊(((2 * d (m + 1) : ℕ) : ℝ) + 1) * p⌋₊ : ℝ) ≤ (((2 * d (m + 1) : ℕ) : ℝ) + 1) * p :=
        Nat.floor_le (by positivity)
      have hcast : ((2 * d (m + 1) : ℕ) : ℝ) = 2 * (d (m + 1) : ℝ) := by push_cast; rfl
      nlinarith
  have hj_bounds : ∀ m : ℕ,
      ((d (m + 1) : ℝ) - 1) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) - 1 ≤
        (j m : ℝ) ∧
      (j m : ℝ) ≤
        (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) := by
    intro m
    set q : ℝ := Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))
    have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hq0 : 0 ≤ q := div_nonneg (Real.exp_pos _).le (by linarith)
    have hd1 : 1 ≤ d (m + 1) := by
      unfold d
      exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.succ_ne_zero m⟩⟩
    have hd1r : (1 : ℝ) ≤ (d (m + 1) : ℝ) := by exact_mod_cast hd1
    constructor
    · have hlt : ((d (m + 1) : ℝ) - 1) * q < (j m : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    · have hle : (j m : ℝ) ≤ ((d (m + 1) : ℝ) - 1) * q := Nat.floor_le (mul_nonneg (by linarith) hq0)
      linarith
  have hsum_lin : ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
    calc ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ)
        ≤ ∑ _m ∈ Finset.range M, (M : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          exact_mod_cast Finset.mem_range.mp hm
      _ = (M : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  have hS_upper : (S : ℝ) ≤ (2 * G t + G_neg t) + (M : ℝ) ^ 2 := by
    have h1 : (S : ℝ) ≤ ∑ m ∈ Finset.range M,
        (2 * (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
            (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))))) +
          (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
            (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))) +
          ((m + 1 : ℕ) : ℝ)) := by
      simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply Finset.sum_le_sum
      intro m _
      have hk2 := (hk_bounds m).2
      have hj2 := (hj_bounds m).2
      have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hk2 hj2) hm
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hG_ge : ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) ≤ G t :=
      Summable.sum_le_tsum (Finset.range M) (fun _ _ => by positivity) (summable_G ht0)
    have hGneg_ge : ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤ G_neg t :=
      Summable.sum_le_tsum (Finset.range M) (fun m _ => by
        have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        have hpos : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
        positivity) (summable_G_neg ht0)
    linarith
  have hS_le_n : S ≤ n := by
    have hreal : (S : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hreal
  have hS_lower : t * ((2 * G t + G_neg t) - 4 * Real.exp (-(C - 1) / 2) * L1 (t / 2) - 2 * (M : ℝ) ^ 2) -
      (M : ℝ) ≤ t * (S : ℝ) := by
    have h1 : ∑ m ∈ Finset.range M,
        (2 * (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
            (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ))))) +
          (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
            (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))) -
          ((m + 1 : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))) -
          2 * ((m + 1 : ℕ) : ℝ)) ≤ (S : ℝ) := by
      simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply Finset.sum_le_sum
      intro m _
      have hk1 := (hk_bounds m).1
      have hj1 := (hj_bounds m).1
      have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hk1 hj1) hm
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hG_tail := G_tail_le ht0 M hCM
    have hGneg_tail := G_neg_tail_le ht0 hC2 M hCM
    have hq_sum : t * ∑ m ∈ Finset.range M,
        ((m + 1 : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))) ≤ (M : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.range M,
            t * ((m + 1 : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))))
          ≤ ∑ _m ∈ Finset.range M, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro m _
            set y : ℝ := t * (m + 1 : ℝ)
            have hy : 0 < y := by positivity
            have hneg : -t * (m + 1 : ℝ) = -y := by simp only [y]; ring
            rw [hneg]
            have h1ey : 0 < 1 - Real.exp (-y) := by
              have : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
              linarith
            have hrew : t * ((m + 1 : ℝ) * (Real.exp (-y) / (1 - Real.exp (-y)))) =
                y / (Real.exp y - 1) := by
              have hexp1 : 0 < Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
              rw [Real.exp_neg]
              field_simp [(Real.exp_pos y).ne', h1ey.ne', hexp1.ne']
              rfl
            rw [hrew, div_le_one (by linarith [Real.add_one_le_exp y])]
            linarith [Real.add_one_le_exp y]
        _ = (M : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hmul_t := mul_le_mul_of_nonneg_left h1 ht0.le
    have hL1_nn : 0 ≤ Real.exp (-(C - 1) / 2) * L1 (t / 2) :=
      mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => by positivity)
    nlinarith
  have ha_ge : (∏ m ∈ Finset.range M,
      Nat.choose (2 * d (m + 1)) (k m) * Nat.choose (j m + d (m + 1) - 1) (j m)) ≤ a n :=
    prod_choose_le_a n M hM1 hMn k j (fun m _ => min_le_left _ _) hS_le_n
  have hterm_ge : ∀ m ∈ Finset.range M,
      ((1 + Real.exp (-t * (m + 1 : ℝ))) ^ (2 * d (m + 1)) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        (2 * (d (m + 1) : ℝ) + 1)) *
      ((1 - Real.exp (-t * (m + 1 : ℝ)))⁻¹ ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (j m : ℝ)) /
        ((2 * (d (m + 1) : ℝ) + 3) / (1 - Real.exp (-t * (m + 1 : ℝ))))) ≤
      (Nat.choose (2 * d (m + 1)) (k m) : ℝ) * (Nat.choose (j m + d (m + 1) - 1) (j m) : ℝ) := by
    intro m _
    set u : ℝ := Real.exp (-t * (m + 1 : ℝ))
    have hu0 : 0 < u := Real.exp_pos _
    have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1u : 0 < 1 - u := by linarith
    have hd1 : 1 ≤ d (m + 1) := by
      unfold d
      exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.succ_ne_zero m⟩⟩
    have hbm1 : (1 + u) ^ (2 * d (m + 1)) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        (2 * (d (m + 1) : ℝ) + 1) ≤ (Nat.choose (2 * d (m + 1)) (k m) : ℝ) := by
      have h := binomial_mode_ineq (2 * d (m + 1)) hu0
      have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (t * (m + 1 : ℝ) * (k m : ℝ))).le
      have hcancel : u ^ k m * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) = 1 := by
        simp only [u]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        have h0 : (k m : ℝ) * (-t * (m + 1 : ℝ)) + t * (m + 1 : ℝ) * (k m : ℝ) = 0 := by ring
        rw [h0, Real.exp_zero]
      have hne : (Nat.choose (2 * d (m + 1)) (k m) : ℝ) * u ^ k m *
          Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) = (Nat.choose (2 * d (m + 1)) (k m) : ℝ) := by
        rw [mul_assoc, hcancel, mul_one]
      have hcast : ((2 * d (m + 1) : ℕ) : ℝ) + 1 = 2 * (d (m + 1) : ℝ) + 1 := by push_cast; ring
      have hdiv : (1 + u) ^ (2 * d (m + 1)) / (((2 * d (m + 1) : ℕ) : ℝ) + 1) *
          Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) =
          (1 + u) ^ (2 * d (m + 1)) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
            (2 * (d (m + 1) : ℝ) + 1) := by rw [hcast]; ring
      linarith
    have hbm2 : (1 - u)⁻¹ ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (j m : ℝ)) /
        ((2 * (d (m + 1) : ℝ) + 3) / (1 - u)) ≤ (Nat.choose (j m + d (m + 1) - 1) (j m) : ℝ) := by
      have h := neg_binomial_mode_ineq (d (m + 1)) hd1 hu0 hu1
      have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (t * (m + 1 : ℝ) * (j m : ℝ))).le
      have hcancel : u ^ j m * Real.exp (t * (m + 1 : ℝ) * (j m : ℝ)) = 1 := by
        simp only [u]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        have h0 : (j m : ℝ) * (-t * (m + 1 : ℝ)) + t * (m + 1 : ℝ) * (j m : ℝ) = 0 := by ring
        rw [h0, Real.exp_zero]
      have hne : (Nat.choose (j m + d (m + 1) - 1) (j m) : ℝ) * u ^ j m *
          Real.exp (t * (m + 1 : ℝ) * (j m : ℝ)) = (Nat.choose (j m + d (m + 1) - 1) (j m) : ℝ) := by
        rw [mul_assoc, hcancel, mul_one]
      have hdiv : (1 - u)⁻¹ ^ d (m + 1) / ((2 * (d (m + 1) : ℝ) + 3) / (1 - u)) *
          Real.exp (t * (m + 1 : ℝ) * (j m : ℝ)) =
          (1 - u)⁻¹ ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (j m : ℝ)) /
            ((2 * (d (m + 1) : ℝ) + 3) / (1 - u)) := by ring
      linarith
    exact mul_le_mul hbm1 hbm2 (by positivity) (by positivity)
  have hprod_ge : (∏ m ∈ Finset.range M,
      (((1 + Real.exp (-t * (m + 1 : ℝ))) ^ (2 * d (m + 1)) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        (2 * (d (m + 1) : ℝ) + 1)) *
      ((1 - Real.exp (-t * (m + 1 : ℝ)))⁻¹ ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (j m : ℝ)) /
        ((2 * (d (m + 1) : ℝ) + 3) / (1 - Real.exp (-t * (m + 1 : ℝ))))))) ≤ (a n : ℝ) := by
    have h1 : _ ≤ ∏ m ∈ Finset.range M,
        ((Nat.choose (2 * d (m + 1)) (k m) : ℝ) * (Nat.choose (j m + d (m + 1) - 1) (j m) : ℝ)) :=
      Finset.prod_le_prod (fun m _ => by
        have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        have h1u : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
        positivity) hterm_ge
    have h2 : (∏ m ∈ Finset.range M,
        ((Nat.choose (2 * d (m + 1)) (k m) : ℝ) * (Nat.choose (j m + d (m + 1) - 1) (j m) : ℝ))) ≤
        (a n : ℝ) := by
      exact_mod_cast ha_ge
    exact h1.trans h2
  have hprod_pos : 0 < ∏ m ∈ Finset.range M,
      (((1 + Real.exp (-t * (m + 1 : ℝ))) ^ (2 * d (m + 1)) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        (2 * (d (m + 1) : ℝ) + 1)) *
      ((1 - Real.exp (-t * (m + 1 : ℝ)))⁻¹ ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (j m : ℝ)) /
        ((2 * (d (m + 1) : ℝ) + 3) / (1 - Real.exp (-t * (m + 1 : ℝ)))))) :=
    Finset.prod_pos fun m _ => by
      have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have h1u : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
      positivity
  have hlog_ge := Real.log_le_log hprod_pos hprod_ge
  rw [Real.log_prod (fun m _ => by
    have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1u : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
    positivity)] at hlog_ge
  have hlog_expand : (∑ m ∈ Finset.range M,
      Real.log (((1 + Real.exp (-t * (m + 1 : ℝ))) ^ (2 * d (m + 1)) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        (2 * (d (m + 1) : ℝ) + 1)) *
      ((1 - Real.exp (-t * (m + 1 : ℝ)))⁻¹ ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (j m : ℝ)) /
        ((2 * (d (m + 1) : ℝ) + 3) / (1 - Real.exp (-t * (m + 1 : ℝ))))))) =
      t * (S : ℝ) +
      2 * (∑ m ∈ Finset.range M, (d (m + 1) : ℝ) * Real.log (1 + Real.exp (-t * (m + 1 : ℝ)))) +
      (∑ m ∈ Finset.range M, (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))) -
      (∑ m ∈ Finset.range M, (Real.log (2 * (d (m + 1) : ℝ) + 1) + Real.log (2 * (d (m + 1) : ℝ) + 3))) -
      (∑ m ∈ Finset.range M, (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))) := by
    have hterm : ∀ m ∈ Finset.range M,
        Real.log (((1 + Real.exp (-t * (m + 1 : ℝ))) ^ (2 * d (m + 1)) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
          (2 * (d (m + 1) : ℝ) + 1)) *
        ((1 - Real.exp (-t * (m + 1 : ℝ)))⁻¹ ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (j m : ℝ)) /
          ((2 * (d (m + 1) : ℝ) + 3) / (1 - Real.exp (-t * (m + 1 : ℝ)))))) =
        t * (((m + 1 : ℕ) : ℝ) * ((k m : ℝ) + (j m : ℝ))) +
          2 * ((d (m + 1) : ℝ) * Real.log (1 + Real.exp (-t * (m + 1 : ℝ)))) +
          (d (m + 1) : ℝ) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) -
          (Real.log (2 * (d (m + 1) : ℝ) + 1) + Real.log (2 * (d (m + 1) : ℝ) + 3)) -
          (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) := by
      intro m _
      have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have h1u : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) h1u.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_inv, Real.log_exp, Real.log_exp]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 4
    simp [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_add]
  rw [hlog_expand] at hlog_ge
  have hF_tail := F_tail_le ht0 M hCM
  have hH_tail := H_tail_le ht0 hC2 M hCM
  have hneg_log_sum := sum_neg_log_one_sub_le M ht0
  have hdiv_log : ∑ m ∈ Finset.range M,
      (Real.log (2 * (d (m + 1) : ℝ) + 1) + Real.log (2 * (d (m + 1) : ℝ) + 3)) ≤
      2 * (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1 + Real.log 3) := by
    have hterm : ∀ m ∈ Finset.range M,
        Real.log (2 * (d (m + 1) : ℝ) + 1) + Real.log (2 * (d (m + 1) : ℝ) + 3) ≤
        2 * Real.log ((d (m + 1) : ℝ) + 1) + 2 * Real.log 3 := by
      intro m _
      have h1 : Real.log (2 * (d (m + 1) : ℝ) + 1) ≤ Real.log (3 * ((d (m + 1) : ℝ) + 1)) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log (2 * (d (m + 1) : ℝ) + 3) ≤ Real.log (3 * ((d (m + 1) : ℝ) + 1)) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity)] at h1 h2
      linarith
    calc ∑ m ∈ Finset.range M, (Real.log (2 * (d (m + 1) : ℝ) + 1) + Real.log (2 * (d (m + 1) : ℝ) + 3))
        ≤ ∑ m ∈ Finset.range M, (2 * Real.log ((d (m + 1) : ℝ) + 1) + 2 * Real.log 3) :=
          Finset.sum_le_sum hterm
      _ = 2 * (∑ m ∈ Finset.range M, Real.log ((d (m + 1) : ℝ) + 1)) + (M : ℝ) * (2 * Real.log 3) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2 * ((M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1)) + (M : ℝ) * (2 * Real.log 3) := by
          linarith [sum_log_divisors_le M hM1]
      _ = 2 * (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1 + Real.log 3) := by ring
  linarith

lemma eventually_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.pi - ε < Real.log (a n : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) := by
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
    4 * Real.exp (-(C - 1) / 2) * (c * (Real.pi / 2) * (12 / (Real.pi ^ 2 * c ^ 2)) +
      3 / (Real.pi * c))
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
    have hcoef : 4 * (c * (Real.pi / 2) * (12 / (Real.pi ^ 2 * c ^ 2)) + 3 / (Real.pi * c)) =
        36 / (Real.pi * c) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hc0.ne']
      ring
    have hcoef_le : 36 / (Real.pi * c) ≤ 12 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hexp_le : Real.exp (-(C - 1) / 2) * (36 / (Real.pi * c)) ≤ 12 * (ε / 100) := by
      have h2 : Real.exp (-(C - 1) / 2) ≤ ε / 100 :=
        hC_exp.trans (div_le_div_of_nonneg_right (min_le_left ε 1) (by norm_num))
      calc Real.exp (-(C - 1) / 2) * (36 / (Real.pi * c))
          ≤ (ε / 100) * 12 := mul_le_mul h2 hcoef_le (by positivity) (by positivity)
        _ = 12 * (ε / 100) := by ring
    simp only [L_main]
    have hrew : 4 * Real.exp (-(C - 1) / 2) * (c * (Real.pi / 2) * (12 / (Real.pi ^ 2 * c ^ 2)) + 3 / (Real.pi * c)) =
        Real.exp (-(C - 1) / 2) * (4 * (c * (Real.pi / 2) * (12 / (Real.pi ^ 2 * c ^ 2)) + 3 / (Real.pi * c))) := by
      ring
    rw [hrew, hcoef]
    linarith
  have hS_upper_lim : Tendsto (fun n : ℕ =>
      (2 * G (c * tn n) + G_neg (c * tn n)) / (n : ℝ) +
        ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ))
      atTop (nhds (1 / c ^ 2)) := by
    simpa using (tendsto_Psi_div_n hc0).add (tendsto_M2_div_n hc0 hC1)
  have hS_lt1 : 1 / c ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hmain_lim : Tendsto (fun n : ℕ =>
      c * (Real.pi / 2) *
        ((2 * G (c * tn n) + G_neg (c * tn n)) / (n : ℝ) -
          4 * Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
          2 * (((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ))) +
      ((2 * F (c * tn n) + H (c * tn n)) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) -
        4 * Real.exp (-(C - 1) / 2) * (L (c * tn n / 2) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3))) -
      (2 * (⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 3) +
        (⌊C / (c * tn n)⌋₊ : ℝ) + (Real.pi ^ 2 / 6) / (c * tn n)) /
        Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3))
      atTop (nhds L_main) := by
    have h1 := (((tendsto_Psi_div_n hc0).sub ((tendsto_L1_half_div_n hc0).const_mul (4 * Real.exp (-(C - 1) / 2)))).sub
      ((tendsto_M2_div_n hc0 hC1).const_mul 2)).const_mul (c * (Real.pi / 2))
    have h2 := (tendsto_Phi_c_div_denom hc0).sub ((tendsto_L_half_div_denom hc0).const_mul (4 * Real.exp (-(C - 1) / 2)))
    have h3 := (h1.add h2).sub (tendsto_err_div_denom hc0 hC1)
    have hval : c * (Real.pi / 2) *
        (1 / c ^ 2 - 4 * Real.exp (-(C - 1) / 2) * (12 / (Real.pi ^ 2 * c ^ 2)) - 2 * 0) +
        (Real.pi / (2 * c) - 4 * Real.exp (-(C - 1) / 2) * (3 / (Real.pi * c))) - 0 = L_main := by
      simp only [L_main]
      field_simp [hc0.ne']
      ring
    rwa [hval] at h3
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc0).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (C / 2) by positivity)),
    hS_upper_lim.eventually (Iio_mem_nhds hS_lt1),
    (tendsto_M2_div_n hc0 hC1).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hmain_lim.eventually (Ioi_mem_nhds hL_main_gt)] with n hn2 htn hS_bound hM_bound hmain_gt
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < c * tn n := htn.1
  have ht1 : c * tn n < 1 := lt_of_lt_of_le htn.2 (min_le_left _ _)
  have htC : c * tn n < C / 2 := lt_of_lt_of_le htn.2 (min_le_right _ _)
  let M : ℕ := ⌊C / (c * tn n)⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div ht0]; linarith)
  have hMn : M ≤ n := by
    have h1 : ((M : ℝ) ^ 2 + (M : ℝ)) < (n : ℝ) := (div_lt_one hn0).mp hM_bound
    have h2 : (M : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h2
  have hCM : C - 1 ≤ (c * tn n) * (M : ℝ) := by
    have hlt : C / (c * tn n) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : C < (c * tn n) * ((M : ℝ) + 1) := by rwa [div_lt_iff₀ ht0, mul_comm] at hlt
    linarith
  have hS_ok : (2 * G (c * tn n) + G_neg (c * tn n)) + (M : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h := mul_lt_mul_of_pos_right hS_bound hn0
    rw [add_mul, div_mul_cancel₀ _ hn0.ne', div_mul_cancel₀ _ hn0.ne', one_mul] at h
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  have hpt := log_a_lower_pointwise ht0 hC2 hM1 hMn hCM hS_ok
  have hdenpos : 0 < Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) :=
    Real.sqrt_pos.mpr (by positivity)
  have hdiv := div_le_div_of_nonneg_right hpt hdenpos.le
  have hct_den : (c * tn n) * (n : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) =
      c * (Real.pi / 2) := by
    rw [mul_assoc, mul_div_assoc, tn_mul_n_div_denom hn2]
  have hfirst : c * (Real.pi / 2) *
      ((2 * G (c * tn n) + G_neg (c * tn n)) / (n : ℝ) -
        4 * Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
        2 * (((M : ℝ) ^ 2 + (M : ℝ)) / (n : ℝ))) ≤
      (c * tn n) * ((2 * G (c * tn n) + G_neg (c * tn n)) -
        4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - 2 * (M : ℝ) ^ 2) /
        Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) := by
    have h1 : (2 * G (c * tn n) + G_neg (c * tn n)) / (n : ℝ) -
        4 * Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
        2 * (((M : ℝ) ^ 2 + (M : ℝ)) / (n : ℝ)) ≤
        ((2 * G (c * tn n) + G_neg (c * tn n)) -
          4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - 2 * (M : ℝ) ^ 2) / (n : ℝ) := by
      have hMnn : 0 ≤ (M : ℝ) / (n : ℝ) := by positivity
      have hsub : ((2 * G (c * tn n) + G_neg (c * tn n)) -
          4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - 2 * (M : ℝ) ^ 2) / (n : ℝ) =
          (2 * G (c * tn n) + G_neg (c * tn n)) / (n : ℝ) -
            4 * Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
            2 * ((M : ℝ) ^ 2 / (n : ℝ)) := by ring
      have hadd : 2 * (((M : ℝ) ^ 2 + (M : ℝ)) / (n : ℝ)) =
          2 * ((M : ℝ) ^ 2 / (n : ℝ)) + 2 * ((M : ℝ) / (n : ℝ)) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c * (Real.pi / 2) by positivity)
    have h3 : c * (Real.pi / 2) *
        (((2 * G (c * tn n) + G_neg (c * tn n)) -
          4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - 2 * (M : ℝ) ^ 2) / (n : ℝ)) =
        (c * tn n) * ((2 * G (c * tn n) + G_neg (c * tn n)) -
          4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - 2 * (M : ℝ) ^ 2) /
          Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) := by
      rw [← hct_den]
      field_simp [hn0.ne', hdenpos.ne']
    linarith
  have hsplit : ((c * tn n) * ((2 * G (c * tn n) + G_neg (c * tn n)) -
        4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - 2 * (M : ℝ) ^ 2) +
      ((2 * F (c * tn n) + H (c * tn n)) - 4 * Real.exp (-(C - 1) / 2) * L (c * tn n / 2)) -
      (2 * (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1 + Real.log 3) +
        (M : ℝ) + (Real.pi ^ 2 / 6) / (c * tn n))) /
        Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) =
      (c * tn n) * ((2 * G (c * tn n) + G_neg (c * tn n)) -
        4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - 2 * (M : ℝ) ^ 2) /
        Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) +
      ((2 * F (c * tn n) + H (c * tn n)) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) -
        4 * Real.exp (-(C - 1) / 2) * (L (c * tn n / 2) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3))) -
      (2 * (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1 + Real.log 3) +
        (M : ℝ) + (Real.pi ^ 2 / 6) / (c * tn n)) /
        Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) := by ring
  linarith

lemma tendsto_log_a_div_sqrt :
    Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3))
      atTop (nhds Real.pi) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_upper ε hε, eventually_lower ε hε] with n hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.S_oeis_a320244.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a320244.main := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h := OMA.S_oeis_a320244.Proof.tendsto_log_a_div_sqrt.div_const Real.pi
    rw [div_self Real.pi_pos.ne'] at h
    refine h.congr fun n => ?_
    simp only [Pi.div_apply]
    ring
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    exact (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne'
