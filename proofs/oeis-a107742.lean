import OMAStatements.S_oeis_a107742

/-!
# Proof of oeis-a107742

We prove that the logarithmic asymptotic of `a n`, the coefficient of `x^n` in
`Prod_{k >= 1} (1 + x^k)^d(k)`, satisfies
`log (a n) / sqrt (n * log n / 6) -> pi` as `n -> infinity`.

The proof is purely real and elementary:
1. We establish explicit bounds on the divisor-weighted Lambert sums
   `L(s) = sum_{m >= 1} d(m) exp(-s m)` and
   `L1(s) = sum_{m >= 1} m d(m) exp(-s m)` for `0 < s <= 1 / 2`.
2. Using finite alternating brackets for `log (1 + u)` and `u / (1 + u)` together with
   `sum_{j >= 1} (-1)^(j - 1) / j^2 = pi^2 / 12`, we obtain the `t -> 0+` asymptotics of
   `F(t) = sum_{m >= 1} d(m) log (1 + exp(-t m))` and
   `G(t) = sum_{m >= 1} m d(m) / (1 + exp(t m))`.
3. Evaluating the generating polynomial at `x = exp(-t_n)` with
   `t_n = pi * sqrt (log n / (24 * n))` gives the Rankin upper bound.
4. For any `eta > 0` and large `C > 0`, picking the binomial mode `k_m` in each factor
   `1 <= m <= floor (C / t)` at `t = (1 + eta) * t_n` and `1` from the remaining factor
   `r = n - sum m * k_m` gives a single-term lower bound matching the upper bound as
   `eta -> 0+` and `C -> infinity`.
-/

namespace OMA.S_oeis_a107742.Proof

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

/-! ### Section 4: Polynomial upper and lower bounds -/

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

lemma log_a_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (a n : ℝ) ≤ t * (n : ℝ) + F t := by
  by_cases ha : a n = 0
  · rw [ha, Nat.cast_zero, Real.log_zero]
    have hF : 0 ≤ F t := tsum_nonneg fun m =>
      mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by linarith [Real.exp_pos (-t * (m + 1 : ℝ))]))
    positivity
  · have hapos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    let P : Polynomial ℕ := (Finset.range (n + 1)).prod fun k =>
      ((1 : Polynomial ℕ) + Polynomial.X ^ (k + 1)) ^ (Nat.divisors (k + 1)).card
    have hP : (a n : ℝ) * (Real.exp (-t)) ^ n ≤
        Polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-t)) P :=
      coeff_mul_x_pow_le_eval₂ P n (Real.exp_pos _).le
    have heval : Polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-t)) P =
        ∏ k ∈ Finset.range (n + 1),
          (1 + Real.exp (-t * (k + 1 : ℝ))) ^ d (k + 1) := by
      simp only [P, d, Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, Polynomial.eval₂_add,
        Polynomial.eval₂_one, Polynomial.eval₂_X]
      apply Finset.prod_congr rfl
      intro k _
      rw [← Real.exp_nat_mul]
      congr 3
      push_cast
      ring
    rw [heval] at hP
    have hlog := Real.log_le_log (mul_pos hapos (pow_pos (Real.exp_pos _) _)) hP
    rw [Real.log_mul hapos.ne' (pow_pos (Real.exp_pos _) _).ne', Real.log_pow, Real.log_exp] at hlog
    rw [Real.log_prod (fun k _ => by positivity)] at hlog
    simp_rw [Real.log_pow] at hlog
    have hsum_le : (∑ k ∈ Finset.range (n + 1),
        (d (k + 1) : ℝ) * Real.log (1 + Real.exp (-t * (k + 1 : ℝ)))) ≤ F t := by
      unfold F
      apply Summable.sum_le_tsum (Finset.range (n + 1)) _ (summable_F ht)
      intro k _
      exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by linarith [Real.exp_pos (-t * (k + 1 : ℝ))]))
    linarith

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

lemma coeff_mul_ge (P Q : Polynomial ℕ) (i j : ℕ) :
    P.coeff i * Q.coeff j ≤ (P * Q).coeff (i + j) := by
  rw [Polynomial.coeff_mul]
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by
    simp
  exact Finset.single_le_sum (f := fun x => P.coeff x.1 * Q.coeff x.2)
    (fun _ _ => Nat.zero_le _) hmem

lemma coeff_finset_prod_ge {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℕ) (c : ι → ℕ) :
    (∏ i ∈ s, (f i).coeff (c i)) ≤ (∏ i ∈ s, f i).coeff (∑ i ∈ s, c i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans (coeff_mul_ge (f a) (∏ i ∈ s, f i) (c a) (∑ i ∈ s, c i))

lemma coeff_one_add_X_pow_ge (m D j : ℕ) (hj : j ≤ D) :
    Nat.choose D j ≤ (((1 : Polynomial ℕ) + Polynomial.X ^ m) ^ D).coeff (m * j) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hmem : j ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have h := Finset.single_le_sum
    (f := fun i => ((Polynomial.X ^ m) ^ i * (1 : Polynomial ℕ) ^ (D - i) *
      (Nat.choose D i : Polynomial ℕ)).coeff (m * j))
    (fun _ _ => Nat.zero_le _) hmem
  refine le_trans (le_of_eq ?_) h
  simp [← pow_mul]

lemma prod_choose_le_a (n M : ℕ) (k : ℕ → ℕ)
    (hk : ∀ m < M, k m ≤ d (m + 1))
    (hS : ∑ m ∈ Finset.range M, (m + 1) * k m + M < n) :
    (∏ m ∈ Finset.range M, Nat.choose (d (m + 1)) (k m)) ≤ a n := by
  set S : ℕ := ∑ m ∈ Finset.range M, (m + 1) * k m
  set r : ℕ := n - S
  have hrM : M < r := by omega
  have hrn : r ≤ n := Nat.sub_le n S
  let c : ℕ → ℕ := fun m =>
    if m < M then (m + 1) * k m
    else if m = r - 1 then r
    else 0
  let f : ℕ → Polynomial ℕ := fun m =>
    ((1 : Polynomial ℕ) + Polynomial.X ^ (m + 1)) ^ d (m + 1)
  have hsum : ∑ m ∈ Finset.range (n + 1), c m = n := by
    have hsplit : Finset.range (n + 1) =
        Finset.range M ∪ (Finset.range (n + 1) \ Finset.range M) :=
      (Finset.union_sdiff_of_subset (Finset.range_mono (by omega))).symm
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have h1 : ∑ m ∈ Finset.range M, c m = S := by
      apply Finset.sum_congr rfl
      intro m hm
      simp [c, Finset.mem_range.mp hm]
    have hr_mem : r - 1 ∈ Finset.range (n + 1) \ Finset.range M := by
      simp only [Finset.mem_sdiff, Finset.mem_range]
      omega
    have h2 : ∑ m ∈ Finset.range (n + 1) \ Finset.range M, c m = r := by
      rw [← Finset.add_sum_erase _ _ hr_mem]
      have hcr : c (r - 1) = r := by
        simp [c, show ¬(r - 1 < M) by omega]
      have hrest : ∑ m ∈ (Finset.range (n + 1) \ Finset.range M).erase (r - 1), c m = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_range] at hm
        simp [c, hm.2.2, hm.1]
      rw [hcr, hrest, add_zero]
    rw [h1, h2]
    omega
  have hge := coeff_finset_prod_ge (Finset.range (n + 1)) f c
  rw [hsum] at hge
  have ha_eq : (∏ m ∈ Finset.range (n + 1), f m).coeff n = a n := rfl
  rw [ha_eq] at hge
  refine le_trans ?_ hge
  have hsplit : Finset.range (n + 1) =
      Finset.range M ∪ (Finset.range (n + 1) \ Finset.range M) :=
    (Finset.union_sdiff_of_subset (Finset.range_mono (by omega))).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  have hprod1 : (∏ m ∈ Finset.range M, Nat.choose (d (m + 1)) (k m)) ≤
      ∏ m ∈ Finset.range M, (f m).coeff (c m) := by
    apply Finset.prod_le_prod'
    intro m hm
    have hmM : m < M := Finset.mem_range.mp hm
    simp only [c, if_pos hmM, f]
    exact coeff_one_add_X_pow_ge (m + 1) (d (m + 1)) (k m) (hk m hmM)
  have hprod2 : 1 ≤ ∏ m ∈ Finset.range (n + 1) \ Finset.range M, (f m).coeff (c m) := by
    apply Finset.one_le_prod'
    intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_range] at hm
    by_cases hmr : m = r - 1
    · simp only [c, if_neg hm.2, if_pos hmr, f]
      have hr1 : r - 1 + 1 = r := by omega
      rw [hmr, hr1]
      have hd1 : 1 ≤ d r := by
        unfold d
        exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd r, by omega⟩⟩
      have hch := coeff_one_add_X_pow_ge r (d r) 1 hd1
      rw [mul_one, Nat.choose_one_right] at hch
      exact hd1.trans hch
    · simp only [c, if_neg hm.2, if_neg hmr, f]
      have hch := coeff_one_add_X_pow_ge (m + 1) (d (m + 1)) 0 (Nat.zero_le _)
      simpa using hch
  calc (∏ m ∈ Finset.range M, Nat.choose (d (m + 1)) (k m))
      = (∏ m ∈ Finset.range M, Nat.choose (d (m + 1)) (k m)) * 1 := (mul_one _).symm
    _ ≤ (∏ m ∈ Finset.range M, (f m).coeff (c m)) *
          (∏ m ∈ Finset.range (n + 1) \ Finset.range M, (f m).coeff (c m)) :=
        Nat.mul_le_mul hprod1 hprod2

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

/-! ### Section 5: Asymptotic limits and main theorem -/

/-- Optimal Rankin saddle parameter `t_n = pi * sqrt (log n / (24 * n))`. -/
noncomputable def tn (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (Real.log (n : ℝ) / (24 * (n : ℝ)))

lemma tendsto_log_div_nat :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  simp only [one_mul, add_zero, pow_one] at h
  exact h.comp tendsto_natCast_atTop_atTop

lemma tendsto_tn_nhdsGT :
    Tendsto tn atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (24 * (n : ℝ))) atTop (nhds 0) := by
      have h := tendsto_log_div_nat.const_mul (1 / 24 : ℝ)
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
      (Real.log (Real.sqrt 24 / (c * Real.pi))) / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogn
  have hlim : Tendsto (fun n : ℕ =>
      Real.log (Real.sqrt 24 / (c * Real.pi)) / Real.log (n : ℝ) +
        (1 / 2 : ℝ) * (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (nhds (1 / 2 : ℝ)) := by
    have h := hconst.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hloglog).const_mul (1 / 2 : ℝ))
    simpa using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have htn : 1 / (c * tn n) =
      (Real.sqrt 24 / (c * Real.pi)) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    unfold tn
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24),
      Real.sqrt_div hn0.le]
    field_simp [hc.ne', hpi, (Real.sqrt_pos.mpr hlogpos).ne', (Real.sqrt_pos.mpr hn0).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 24)).ne']
  rw [htn, Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_div hn0.ne' hlogpos.ne']
  field_simp [hlogpos.ne']

lemma tn_mul_n_div_denom {n : ℕ} (hn2 : 2 ≤ n) :
    tn n * (n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) = Real.pi / 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  unfold tn
  rw [Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24),
    Real.sqrt_div (by positivity), Real.sqrt_mul hn0.le]
  have h24 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 4 * 6 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h24]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogpos).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
  field_simp [hsn, hsl, hs6]
  nlinarith [hsqn]

lemma log_div_tn_div_denom {n : ℕ} (hn2 : 2 ≤ n) :
    (Real.log (n : ℝ) / tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) = 12 / Real.pi := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  unfold tn
  rw [Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24),
    Real.sqrt_div (by positivity), Real.sqrt_mul hn0.le]
  have h24 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 4 * 6 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h24]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogpos).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsql : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlogpos.le
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hsn, hsl, hs6, hpi]
  rw [hsq6, hsql]
  ring

lemma eventually_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (a n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) < Real.pi + ε := by
  have hF : Tendsto (fun n : ℕ => F (tn n) / (Real.log (1 / tn n) / tn n))
      atTop (nhds (Real.pi ^ 2 / 12)) :=
    tendsto_F.comp tendsto_tn_nhdsGT
  have hlog := tendsto_log_inv_tn_div_log (c := 1) one_pos
  simp only [one_mul] at hlog
  have hprod : Tendsto (fun n : ℕ =>
      (Real.pi / 2) + (F (tn n) / (Real.log (1 / tn n) / tn n)) *
        (Real.log (1 / tn n) / Real.log (n : ℝ)) * (12 / Real.pi))
      atTop (nhds Real.pi) := by
    have h := (tendsto_const_nhds (x := Real.pi / 2)).add ((hF.mul hlog).mul_const (12 / Real.pi))
    have hval : Real.pi / 2 + Real.pi ^ 2 / 12 * (1 / 2) * (12 / Real.pi) = Real.pi := by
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
  have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) :=
    Real.sqrt_pos.mpr (by positivity)
  have hle := div_le_div_of_nonneg_right (log_a_le n htnpos) hdenpos.le
  have hterm1 := tn_mul_n_div_denom hn2
  have hterm2 : F (tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) =
      (F (tn n) / (Real.log (1 / tn n) / tn n)) *
        (Real.log (1 / tn n) / Real.log (n : ℝ)) * (12 / Real.pi) := by
    have hratio := log_div_tn_div_denom hn2
    have hlog1 : 0 < Real.log (1 / tn n) := Real.log_pos (by rw [one_lt_div htnpos]; linarith [htn.2])
    rw [← hratio]
    field_simp [hlog1.ne', htnpos.ne', hlogpos.ne', hdenpos.ne']
  rw [add_div, hterm1, hterm2] at hle
  linarith

lemma tendsto_G_div_n {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => G (c * tn n) / (n : ℝ)) atTop (nhds (1 / c ^ 2)) := by
  have h1 := tendsto_G.comp (tendsto_c_tn_nhdsGT hc)
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc)).mul_const (24 / (Real.pi ^ 2 * c ^ 2))
  have hval : Real.pi ^ 2 / 12 * (1 / 2) * (24 / (Real.pi ^ 2 * c ^ 2)) = 1 / c ^ 2 := by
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
  have htn_sq : tn n ^ 2 = Real.pi ^ 2 * (Real.log (n : ℝ) / (24 * (n : ℝ))) := by
    unfold tn
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  simp only [Function.comp_apply]
  field_simp [ht0.ne', hlogt0.ne', hlogpos.ne', hn0.ne', hpi, hc.ne']
  rw [htn_sq]
  field_simp [hn0.ne']

lemma tendsto_L1_half_div_n {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => L1 (c * tn n / 2) / (n : ℝ))
      atTop (nhds (48 / (Real.pi ^ 2 * c ^ 2))) := by
  have hc2 : 0 < c / 2 := by linarith
  have h1 := (tendsto_L1_mul 1 le_rfl).comp (tendsto_c_tn_nhdsGT hc2)
  simp only [Nat.cast_one, one_mul, one_pow, div_one] at h1
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc2)).mul_const (96 / (Real.pi ^ 2 * c ^ 2))
  have hval : 1 * (1 / 2 : ℝ) * (96 / (Real.pi ^ 2 * c ^ 2)) = 48 / (Real.pi ^ 2 * c ^ 2) := by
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
  have htn_sq : tn n ^ 2 = Real.pi ^ 2 * (Real.log (n : ℝ) / (24 * (n : ℝ))) := by
    unfold tn
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [ht0.ne', hlogt0.ne', hlogt0', hlogpos.ne', hn0.ne', hpi, hc.ne']
  rw [htn_sq]
  field_simp [hn0.ne']
  ring

lemma tendsto_F_c_div_denom {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => F (c * tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6))
      atTop (nhds (Real.pi / (2 * c))) := by
  have h1 := tendsto_F.comp (tendsto_c_tn_nhdsGT hc)
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc)).mul_const (12 / (Real.pi * c))
  have hval : Real.pi ^ 2 / 12 * (1 / 2) * (12 / (Real.pi * c)) = Real.pi / (2 * c) := by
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
  have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) :=
    Real.sqrt_pos.mpr (by positivity)
  have hratio : 12 / (Real.pi * c) =
      (Real.log (n : ℝ) / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
    have h := log_div_tn_div_denom hn2
    rw [show 12 / (Real.pi * c) = (12 / Real.pi) / c by ring, ← h]
    field_simp [hc.ne', hdenpos.ne']
  simp only [Function.comp_apply]
  rw [hratio]
  field_simp [hlogt0.ne', ht0.ne', htn_ne, hlogpos.ne', hdenpos.ne']

lemma tendsto_L_half_div_denom {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => L (c * tn n / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6))
      atTop (nhds (12 / (Real.pi * c))) := by
  have hc2 : 0 < c / 2 := by linarith
  have h1 := (tendsto_L_mul 1 le_rfl).comp (tendsto_c_tn_nhdsGT hc2)
  simp only [Nat.cast_one, one_mul, div_one] at h1
  have h2 := (h1.mul (tendsto_log_inv_tn_div_log hc2)).mul_const (24 / (Real.pi * c))
  have hval : 1 * (1 / 2 : ℝ) * (24 / (Real.pi * c)) = 12 / (Real.pi * c) := by ring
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
  have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) :=
    Real.sqrt_pos.mpr (by positivity)
  have hceq : c * tn n / 2 = c / 2 * tn n := by ring
  simp only [Function.comp_apply]
  rw [hceq]
  have hratio : 24 / (Real.pi * c) =
      (Real.log (n : ℝ) / (c / 2 * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
    have h := log_div_tn_div_denom hn2
    rw [show 24 / (Real.pi * c) = (12 / Real.pi) / (c / 2) by ring, ← h]
    field_simp [hc.ne', hdenpos.ne']
  rw [hratio]
  field_simp [hlogt0.ne', hlogt0', ht0.ne', htn_ne, hlogpos.ne', hdenpos.ne']

lemma tendsto_M2_div_n {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    Tendsto (fun n : ℕ => ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ))
      atTop (nhds 0) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun n : ℕ => (2 * C ^ 2 * 24 / (Real.pi ^ 2 * c ^ 2)) / Real.log (n : ℝ))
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
    have ht_sq : (c * tn n) ^ 2 = c ^ 2 * Real.pi ^ 2 * (Real.log (n : ℝ) / (24 * (n : ℝ))) := by
      unfold tn
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    calc ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ)
        ≤ (2 * (C / (c * tn n)) ^ 2) / (n : ℝ) := div_le_div_of_nonneg_right hM2 hn0.le
      _ = (2 * C ^ 2 * 24 / (Real.pi ^ 2 * c ^ 2)) / Real.log (n : ℝ) := by
          rw [div_pow, ht_sq]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hn0.ne', hlogpos.ne', hpi, hc.ne']

lemma tendsto_err_div_denom {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    Tendsto (fun n : ℕ =>
      (⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6)) atTop (nhds 0) := by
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
  have hdom := hlog_div.const_mul (12 * C / (Real.pi * c))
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
    have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) :=
      Real.sqrt_pos.mpr (by positivity)
    have hratio : (C / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) =
        (12 * C / (Real.pi * c)) / Real.log (n : ℝ) := by
      have h := log_div_tn_div_denom hn2
      have h1 : (C / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) =
          (C / (c * Real.log (n : ℝ))) *
            ((Real.log (n : ℝ) / tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6)) := by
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
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6)
        ≤ (C / (c * tn n)) * (Real.log (Real.log (n : ℝ) + 2) + 1) /
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) :=
          div_le_div_of_nonneg_right hnum_le hdenpos.le
      _ = ((C / (c * tn n)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6)) *
            (Real.log (Real.log (n : ℝ) + 2) + 1) := by ring
      _ = (12 * C / (Real.pi * c)) *
            ((Real.log (Real.log (n : ℝ) + 2) + 1) / Real.log (n : ℝ)) := by
          rw [hratio]; ring

lemma log_a_lower_pointwise {n M : ℕ} {t C : ℝ}
    (ht0 : 0 < t) (hM1 : 1 ≤ M) (hCM : C - 1 ≤ t * (M : ℝ))
    (hS_ok : G t + ((M : ℝ) ^ 2 + (M : ℝ)) < (n : ℝ)) :
    t * (G t - Real.exp (-(C - 1) / 2) * L1 (t / 2) - (M : ℝ) ^ 2) +
      (F t - Real.exp (-(C - 1) / 2) * L (t / 2)) -
      (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1) ≤ Real.log (a n : ℝ) := by
  let k : ℕ → ℕ := fun m =>
    min (d (m + 1)) ⌊(((d (m + 1) : ℝ) + 1) *
      (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))))⌋₊
  let S : ℕ := ∑ m ∈ Finset.range M, (m + 1) * k m
  have hk_bounds : ∀ m : ℕ,
      (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) - 1 ≤
        (k m : ℝ) ∧
      (k m : ℝ) ≤
        (d (m + 1) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) + 1 := by
    intro m
    set p : ℝ := Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := div_le_one_of_le₀ (by linarith [Real.exp_pos (-t * (m + 1 : ℝ))]) (by positivity)
    constructor
    · by_cases hmin : d (m + 1) ≤ ⌊((d (m + 1) : ℝ) + 1) * p⌋₊
      · have hkeq : k m = d (m + 1) := min_eq_left hmin
        rw [hkeq]
        have : (d (m + 1) : ℝ) * p ≤ (d (m + 1) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg _)
        linarith
      · have hkeq : k m = ⌊((d (m + 1) : ℝ) + 1) * p⌋₊ := min_eq_right (le_of_not_ge hmin)
        rw [hkeq]
        have hlt : ((d (m + 1) : ℝ) + 1) * p < (⌊((d (m + 1) : ℝ) + 1) * p⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        linarith
    · have hle1 : (k m : ℝ) ≤ (⌊((d (m + 1) : ℝ) + 1) * p⌋₊ : ℝ) :=
        Nat.cast_le.mpr (min_le_right _ _)
      have hle2 : (⌊((d (m + 1) : ℝ) + 1) * p⌋₊ : ℝ) ≤ ((d (m + 1) : ℝ) + 1) * p :=
        Nat.floor_le (by positivity)
      linarith
  have hsum_lin : ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
    calc ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ)
        ≤ ∑ _m ∈ Finset.range M, (M : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          exact_mod_cast Finset.mem_range.mp hm
      _ = (M : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  have hS_upper : (S : ℝ) ≤ G t + (M : ℝ) ^ 2 := by
    have h1 : (S : ℝ) ≤ ∑ m ∈ Finset.range M,
        (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) + ((m + 1 : ℕ) : ℝ)) := by
      simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply Finset.sum_le_sum
      intro m _
      have h := (hk_bounds m).2
      have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left h hm
      linarith
    rw [Finset.sum_add_distrib] at h1
    have hG_ge : ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) ≤ G t :=
      Summable.sum_le_tsum (Finset.range M) (fun _ _ => by positivity) (summable_G ht0)
    linarith
  have hS_lt_n : S + M < n := by
    have hreal : (S : ℝ) + (M : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hreal
  have hS_lower : G t - Real.exp (-(C - 1) / 2) * L1 (t / 2) - (M : ℝ) ^ 2 ≤ (S : ℝ) := by
    have h1 : ∑ m ∈ Finset.range M,
        (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 + Real.exp (-t * (m + 1 : ℝ)))) - ((m + 1 : ℕ) : ℝ)) ≤
        (S : ℝ) := by
      simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply Finset.sum_le_sum
      intro m _
      have h := (hk_bounds m).1
      have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left h hm
      linarith
    rw [Finset.sum_sub_distrib] at h1
    have htail := G_tail_le ht0 M hCM
    linarith
  have ha_ge : (∏ m ∈ Finset.range M, Nat.choose (d (m + 1)) (k m)) ≤ a n :=
    prod_choose_le_a n M k (fun m _ => min_le_left _ _) hS_lt_n
  have hterm_ge : ∀ m ∈ Finset.range M,
      (1 + Real.exp (-t * (m + 1 : ℝ))) ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        ((d (m + 1) : ℝ) + 1) ≤ (Nat.choose (d (m + 1)) (k m) : ℝ) := by
    intro m _
    have hx : 0 < Real.exp (-t * (m + 1 : ℝ)) := Real.exp_pos _
    have hbm := binomial_mode_ineq (d (m + 1)) hx
    have hmul := mul_le_mul_of_nonneg_right hbm (Real.exp_pos (t * (m + 1 : ℝ) * (k m : ℝ))).le
    have hcancel : (Real.exp (-t * (m + 1 : ℝ))) ^ k m *
        Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have h0 : (k m : ℝ) * (-t * (m + 1 : ℝ)) + t * (m + 1 : ℝ) * (k m : ℝ) = 0 := by ring
      rw [h0, Real.exp_zero]
    have hne : (Nat.choose (d (m + 1)) (k m) : ℝ) * (Real.exp (-t * (m + 1 : ℝ))) ^ k m *
        Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) = (Nat.choose (d (m + 1)) (k m) : ℝ) := by
      rw [mul_assoc, hcancel, mul_one]
    have hdiv : (1 + Real.exp (-t * (m + 1 : ℝ))) ^ d (m + 1) / ((d (m + 1) : ℝ) + 1) *
        Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) =
        (1 + Real.exp (-t * (m + 1 : ℝ))) ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
          ((d (m + 1) : ℝ) + 1) := by ring
    linarith
  have hprod_ge : (∏ m ∈ Finset.range M,
      ((1 + Real.exp (-t * (m + 1 : ℝ))) ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        ((d (m + 1) : ℝ) + 1))) ≤ (a n : ℝ) := by
    have h1 : (∏ m ∈ Finset.range M,
        ((1 + Real.exp (-t * (m + 1 : ℝ))) ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
          ((d (m + 1) : ℝ) + 1))) ≤
        ∏ m ∈ Finset.range M, (Nat.choose (d (m + 1)) (k m) : ℝ) :=
      Finset.prod_le_prod (fun _ _ => by positivity) hterm_ge
    have h2 : (∏ m ∈ Finset.range M, (Nat.choose (d (m + 1)) (k m) : ℝ)) ≤ (a n : ℝ) := by
      exact_mod_cast ha_ge
    exact h1.trans h2
  have hprod_pos : 0 < ∏ m ∈ Finset.range M,
      ((1 + Real.exp (-t * (m + 1 : ℝ))) ^ d (m + 1) * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        ((d (m + 1) : ℝ) + 1)) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have hlog_ge := Real.log_le_log hprod_pos hprod_ge
  rw [Real.log_prod (fun _ _ => by positivity)] at hlog_ge
  have hlog_expand : (∑ m ∈ Finset.range M,
      Real.log ((1 + Real.exp (-t * (m + 1 : ℝ))) ^ d (m + 1) *
        Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) / ((d (m + 1) : ℝ) + 1))) =
      t * (S : ℝ) +
      (∑ m ∈ Finset.range M, (d (m + 1) : ℝ) * Real.log (1 + Real.exp (-t * (m + 1 : ℝ)))) -
      (∑ m ∈ Finset.range M, Real.log ((d (m + 1) : ℝ) + 1)) := by
    have hterm : ∀ m ∈ Finset.range M,
        Real.log ((1 + Real.exp (-t * (m + 1 : ℝ))) ^ d (m + 1) *
          Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) / ((d (m + 1) : ℝ) + 1)) =
        t * (((m + 1 : ℕ) : ℝ) * (k m : ℝ)) +
          (d (m + 1) : ℝ) * Real.log (1 + Real.exp (-t * (m + 1 : ℝ))) -
          Real.log ((d (m + 1) : ℝ) + 1) := by
      intro m _
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    simp [S, Nat.cast_sum, Nat.cast_mul]
  rw [hlog_expand] at hlog_ge
  have hF_tail := F_tail_le ht0 M hCM
  have hdiv_log := sum_log_divisors_le M hM1
  have htS : t * (G t - Real.exp (-(C - 1) / 2) * L1 (t / 2) - (M : ℝ) ^ 2) ≤ t * (S : ℝ) :=
    mul_le_mul_of_nonneg_left hS_lower ht0.le
  linarith

lemma eventually_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.pi - ε < Real.log (a n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
  let η : ℝ := min (1 / 4) (ε / (4 * Real.pi))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hηε : η ≤ ε / (4 * Real.pi) := min_le_right _ _
  let c : ℝ := 1 + η
  have hc0 : 0 < c := by simp only [c]; linarith
  have hc1 : 1 < c := by simp only [c]; linarith
  let C : ℝ := 1 + 2 * Real.log (100 / min ε 1) + 4
  have hC1 : 1 ≤ C := by
    have hmin : 0 < min ε 1 := lt_min hε one_pos
    have h1 : 1 ≤ 100 / min ε 1 := by rw [one_le_div hmin]; linarith [min_le_right ε 1]
    have h2 : 0 ≤ Real.log (100 / min ε 1) := Real.log_nonneg h1
    simp only [C]; linarith
  have hC_exp : Real.exp (-(C - 1) / 2) ≤ min ε 1 / 100 := by
    have hmin : 0 < min ε 1 := lt_min hε one_pos
    have harg : -(C - 1) / 2 = -Real.log (100 / min ε 1) - 2 := by simp only [C]; ring
    rw [harg, Real.exp_sub, Real.exp_neg, Real.exp_log (by positivity)]
    have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have h1 : (100 / min ε 1)⁻¹ = min ε 1 / 100 := by field_simp
    rw [h1]
    exact div_le_self (by positivity) he2
  let L_main : ℝ := Real.pi / c -
    Real.exp (-(C - 1) / 2) * (c * (Real.pi / 2) * (48 / (Real.pi ^ 2 * c ^ 2)) +
      12 / (Real.pi * c))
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
    have hcoef : c * (Real.pi / 2) * (48 / (Real.pi ^ 2 * c ^ 2)) + 12 / (Real.pi * c) =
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
    rw [hcoef]
    linarith
  have hS_upper_lim : Tendsto (fun n : ℕ =>
      G (c * tn n) / (n : ℝ) + ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ))
      atTop (nhds (1 / c ^ 2)) := by
    simpa using (tendsto_G_div_n hc0).add (tendsto_M2_div_n hc0 hC1)
  have hS_lt1 : 1 / c ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hmain_lim : Tendsto (fun n : ℕ =>
      c * (Real.pi / 2) *
        (G (c * tn n) / (n : ℝ) - Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
          ((⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 + (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ)) +
      (F (c * tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) -
        Real.exp (-(C - 1) / 2) * (L (c * tn n / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6))) -
      (⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6))
      atTop (nhds L_main) := by
    have h1 := (((tendsto_G_div_n hc0).sub ((tendsto_L1_half_div_n hc0).const_mul (Real.exp (-(C - 1) / 2)))).sub
      (tendsto_M2_div_n hc0 hC1)).const_mul (c * (Real.pi / 2))
    have h2 := (tendsto_F_c_div_denom hc0).sub ((tendsto_L_half_div_denom hc0).const_mul (Real.exp (-(C - 1) / 2)))
    have h3 := (h1.add h2).sub (tendsto_err_div_denom hc0 hC1)
    have hval : c * (Real.pi / 2) *
        (1 / c ^ 2 - Real.exp (-(C - 1) / 2) * (48 / (Real.pi ^ 2 * c ^ 2)) - 0) +
        (Real.pi / (2 * c) - Real.exp (-(C - 1) / 2) * (12 / (Real.pi * c))) - 0 = L_main := by
      simp only [L_main]
      field_simp [hc0.ne']
      ring
    rwa [hval] at h3
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc0).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (C / 2) by positivity)),
    hS_upper_lim.eventually (Iio_mem_nhds hS_lt1),
    hmain_lim.eventually (Ioi_mem_nhds hL_main_gt)] with n hn2 htn hS_bound hmain_gt
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < c * tn n := htn.1
  have ht1 : c * tn n < 1 := lt_of_lt_of_le htn.2 (min_le_left _ _)
  have htC : c * tn n < C / 2 := lt_of_lt_of_le htn.2 (min_le_right _ _)
  let M : ℕ := ⌊C / (c * tn n)⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div ht0]; linarith)
  have hCM : C - 1 ≤ (c * tn n) * (M : ℝ) := by
    have hlt : C / (c * tn n) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : C < (c * tn n) * ((M : ℝ) + 1) := by rwa [div_lt_iff₀ ht0, mul_comm] at hlt
    linarith
  have hS_ok : G (c * tn n) + ((M : ℝ) ^ 2 + (M : ℝ)) < (n : ℝ) := by
    have h := mul_lt_mul_of_pos_right hS_bound hn0
    rw [add_mul, div_mul_cancel₀ _ hn0.ne', div_mul_cancel₀ _ hn0.ne', one_mul] at h
    exact h
  have hpt := log_a_lower_pointwise ht0 hM1 hCM hS_ok
  have hdenpos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) :=
    Real.sqrt_pos.mpr (by positivity)
  have hdiv := div_le_div_of_nonneg_right hpt hdenpos.le
  have hct_den : (c * tn n) * (n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) =
      c * (Real.pi / 2) := by
    rw [mul_assoc, mul_div_assoc, tn_mul_n_div_denom hn2]
  have hfirst : c * (Real.pi / 2) *
      (G (c * tn n) / (n : ℝ) - Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
        ((M : ℝ) ^ 2 + (M : ℝ)) / (n : ℝ)) ≤
      (c * tn n) * (G (c * tn n) - Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - (M : ℝ) ^ 2) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
    have h1 : G (c * tn n) / (n : ℝ) - Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
        ((M : ℝ) ^ 2 + (M : ℝ)) / (n : ℝ) ≤
        (G (c * tn n) - Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - (M : ℝ) ^ 2) / (n : ℝ) := by
      have hMnn : 0 ≤ (M : ℝ) / (n : ℝ) := by positivity
      have hsub : (G (c * tn n) - Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - (M : ℝ) ^ 2) / (n : ℝ) =
          G (c * tn n) / (n : ℝ) - Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
            (M : ℝ) ^ 2 / (n : ℝ) := by ring
      have hadd : ((M : ℝ) ^ 2 + (M : ℝ)) / (n : ℝ) = (M : ℝ) ^ 2 / (n : ℝ) + (M : ℝ) / (n : ℝ) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c * (Real.pi / 2) by positivity)
    have h3 : c * (Real.pi / 2) *
        ((G (c * tn n) - Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - (M : ℝ) ^ 2) / (n : ℝ)) =
        (c * tn n) * (G (c * tn n) - Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - (M : ℝ) ^ 2) /
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
      rw [← hct_den]
      field_simp [hn0.ne', hdenpos.ne']
    linarith
  have hsplit : ((c * tn n) * (G (c * tn n) - Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - (M : ℝ) ^ 2) +
      (F (c * tn n) - Real.exp (-(C - 1) / 2) * L (c * tn n / 2)) -
      (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1)) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) =
      (c * tn n) * (G (c * tn n) - Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) - (M : ℝ) ^ 2) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) +
      (F (c * tn n) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) -
        Real.exp (-(C - 1) / 2) * (L (c * tn n / 2) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6))) -
      (M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1) /
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by ring
  linarith

end OMA.S_oeis_a107742.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a107742.main := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [OMA.S_oeis_a107742.Proof.eventually_upper ε hε,
    OMA.S_oeis_a107742.Proof.eventually_lower ε hε] with n hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
