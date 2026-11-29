import OMAStatements.S_oeis_a320236

/-!
# Proof of oeis-a320236

We prove that the logarithmic asymptotic of `a n`, the coefficient of `x^n` in
`Prod_{m >= 1} (1 - x^m)^(-2 * d(m))`, satisfies
`log (a n) ~ pi * sqrt (2 * n * log n / 3)` as `n -> infinity`.

The proof is purely real and elementary:
1. We establish explicit bounds on the divisor-weighted Lambert sums
   `L(s) = sum_{m >= 1} d(m) exp(-s m)` and
   `L1(s) = sum_{m >= 1} m d(m) exp(-s m)` for `s > 0`.
2. Using the non-negative series expansions of `-log(1 - u)` and `u / (1 - u)` together with
   `sum_{j >= 1} 1 / j^2 = pi^2 / 6`, we obtain the `t -> 0+` asymptotics of
   `F(t) = sum_{m >= 1} 2 * d(m) * (-log (1 - exp(-t m)))` and
   `G(t) = sum_{m >= 1} 2 * m * d(m) * exp(-t m) / (1 - exp(-t m))`.
3. Truncating each geometric power series to a polynomial of degree `<= n` and evaluating at
   `x = exp(-t_n)` with `t_n = pi * sqrt (log n / (6 * n))` gives the Rankin upper bound.
4. For any `eta > 0` and large `C > 0`, picking the negative-binomial mode `k_m` in each factor
   `1 <= m <= floor (C / t)` at `t = (1 + eta) * t_n` and `1` from the remaining factor
   `r = n - sum m * k_m` gives a single-term lower bound matching the upper bound as
   `eta -> 0+` and `C -> infinity`.
-/

namespace OMA.S_oeis_a320236.Proof

open Filter Topology BigOperators

/-- Number of divisors of a natural number. -/
def d (m : ℕ) : ℕ := m.divisors.card

/-! ### Section 1: Elementary real analysis lemmas -/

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


/-! ### Section 3: Asymptotics of `F(t)` and `G(t)` -/

lemma hasSum_inv_sq_succ :
    HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa [one_div, Finset.sum_range_one] using h

lemma deriv_neg_log_one_sub_aux (N : ℕ) (x : ℝ) (hx1 : x < 1) :
    HasDerivAt
      (fun u => -Real.log (1 - u) -
        ∑ j ∈ Finset.range N, u ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
      (x ^ N / (1 - x)) x := by
  have h1x : 0 < 1 - x := by linarith
  have hlog : HasDerivAt (fun u => -Real.log (1 - u)) (1 / (1 - x)) x := by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 := (h1.log h1x.ne').neg
    refine h2.congr_deriv ?_
    ring
  have hsum : HasDerivAt
      (fun u => ∑ j ∈ Finset.range N, u ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
      (∑ j ∈ Finset.range N, x ^ j) x := by
    have hterm : ∀ j ∈ Finset.range N,
        HasDerivAt (fun u => u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) (x ^ j) x := by
      intro j _
      have hp : HasDerivAt (fun u : ℝ => u ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * x ^ j) x := by
        simpa using hasDerivAt_pow (j + 1) x
      have hm := hp.div_const ((j + 1 : ℕ) : ℝ)
      have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      refine hm.congr_deriv ?_
      field_simp [hne]
    simpa using HasDerivAt.fun_sum hterm
  refine (hlog.sub hsum).congr_deriv ?_
  have hgeom : (∑ j ∈ Finset.range N, x ^ j) * (1 - x) = 1 - x ^ N := by
    have h := geom_sum_mul x N
    linarith
  rw [eq_div_iff h1x.ne', sub_mul, one_div_mul_cancel h1x.ne', hgeom]
  ring

lemma hasSum_neg_log_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun j : ℕ => u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) (-Real.log (1 - u)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  have h1u : 0 < 1 - u := by linarith
  have hbounds : ∀ N : ℕ,
      0 ≤ -Real.log (1 - u) - ∑ j ∈ Finset.range N, u ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ∧
      -Real.log (1 - u) - ∑ j ∈ Finset.range N, u ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ≤
        u ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - u)) := by
    intro N
    let f : ℝ → ℝ := fun x => -Real.log (1 - x) -
      ∑ j ∈ Finset.range N, x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
    have hf0 : f 0 = 0 := by simp [f]
    constructor
    · have hmono : MonotoneOn f (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · intro x hx
          exact (deriv_neg_log_one_sub_aux N x (lt_of_le_of_lt hx.2 hu1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (deriv_neg_log_one_sub_aux N x (lt_trans hx.2 hu1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(deriv_neg_log_one_sub_aux N x (lt_trans hx.2 hu1)).deriv]
          have h1x : 0 < 1 - x := by linarith [hx.2]
          exact div_nonneg (pow_nonneg hx.1.le N) h1x.le
      have hle := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
      rw [hf0] at hle
      exact hle
    · let g : ℝ → ℝ := fun x => f x - x ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - u))
      have hg0 : g 0 = 0 := by simp [g, hf0]
      have hderiv_g : ∀ x ∈ Set.Icc 0 u,
          HasDerivAt g (x ^ N / (1 - x) - x ^ N / (1 - u)) x := by
        intro x hx
        have h1 := deriv_neg_log_one_sub_aux N x (lt_of_le_of_lt hx.2 hu1)
        have h2 : HasDerivAt (fun y : ℝ => y ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - u)))
            (x ^ N / (1 - u)) x := by
          have hp : HasDerivAt (fun y : ℝ => y ^ (N + 1)) (((N + 1 : ℕ) : ℝ) * x ^ N) x := by
            simpa using hasDerivAt_pow (N + 1) x
          have hm := hp.div_const (((N + 1 : ℕ) : ℝ) * (1 - u))
          have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          refine hm.congr_deriv ?_
          field_simp [hne, h1u.ne']
        exact h1.sub h2
      have hanti : AntitoneOn g (Set.Icc 0 u) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
        · intro x hx
          exact (hderiv_g x hx).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv_g x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv_g x (Set.Ioo_subset_Icc_self hx)).deriv]
          have h1x : 1 - u ≤ 1 - x := by linarith [hx.2]
          have hdiv : x ^ N / (1 - x) ≤ x ^ N / (1 - u) :=
            div_le_div_of_nonneg_left (pow_nonneg hx.1.le N) h1u h1x
          linarith
      have hle := hanti (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
      rw [hg0] at hle
      linarith [hle]
  have hzero : Tendsto (fun N : ℕ => u ^ (N + 1) / (1 - u)) atTop (nhds 0) := by
    have hpow : Tendsto (fun N : ℕ => u ^ (N + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1).comp (tendsto_add_atTop_nat 1)
    simpa using hpow.div_const (1 - u)
  have hlo : Tendsto (fun N : ℕ => -Real.log (1 - u) - u ^ (N + 1) / (1 - u))
      atTop (nhds (-Real.log (1 - u))) := by
    simpa using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
  · intro N
    have h1 := (hbounds N).2
    have h2 : u ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - u)) ≤ u ^ (N + 1) / (1 - u) := by
      apply div_le_div_of_nonneg_left (pow_nonneg hu0 _) h1u
      have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      nlinarith
    linarith
  · intro N
    linarith [(hbounds N).1]

lemma hasSum_div_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun j : ℕ => u ^ (j + 1)) (u / (1 - u)) := by
  have h := (hasSum_geometric_of_lt_one hu0 hu1).mul_left u
  have heq : (fun j : ℕ => u * u ^ j) = (fun j : ℕ => u ^ (j + 1)) := by
    ext j; rw [pow_succ']
  rw [heq, ← div_eq_mul_inv] at h
  exact h

lemma L_le_pi_sq_div {s : ℝ} (hs : 0 < s) :
    L s ≤ Real.pi ^ 2 / (3 * s ^ 2) := by
  rw [L_eq_tsum hs]
  have hdom : Summable (fun a : ℕ => (2 / s ^ 2) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ 2)) :=
    hasSum_inv_sq_succ.summable.mul_left _
  have hle : (∑' a : ℕ, 1 / (Real.exp (s * (a + 1 : ℝ)) - 1)) ≤
      ∑' a : ℕ, (2 / s ^ 2) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ 2) := by
    apply Summable.tsum_le_tsum _ (summable_inv_exp_sub_one hs) hdom
    intro a
    set x : ℝ := s * (a + 1 : ℝ)
    have hx : 0 < x := by positivity
    have hexp : x ^ 2 / 2 ≤ Real.exp x - 1 := by
      have h := Real.sum_le_exp_of_nonneg hx.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      linarith
    calc 1 / (Real.exp x - 1)
        ≤ 1 / (x ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) hexp
      _ = (2 / s ^ 2) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ 2) := by
          simp only [x]
          have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hs.ne', ha]
  rw [tsum_mul_left, hasSum_inv_sq_succ.tsum_eq] at hle
  linarith [hle, show (2 / s ^ 2) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / (3 * s ^ 2) by ring]

lemma L_upper_mul {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (j : ℕ) :
    L (((j + 1 : ℕ) : ℝ) * t) ≤ (Real.log (1 / t) + 7) / (((j + 1 : ℕ) : ℝ) * t) := by
  set s : ℝ := ((j + 1 : ℕ) : ℝ) * t
  have hs : 0 < s := by positivity
  have hlogt : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht]; linarith)
  by_cases hs2 : s ≤ 1 / 2
  · have h1 := L_upper hs hs2
    have hts : t ≤ s := by
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith
    have hlog : Real.log (1 / s) ≤ Real.log (1 / t) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le ht hts)
    have h2 : (1 / s) * (Real.log (1 / s) + 3) ≤ (Real.log (1 / t) + 7) / s := by
      calc (1 / s) * (Real.log (1 / s) + 3)
          ≤ (1 / s) * (Real.log (1 / t) + 7) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (Real.log (1 / t) + 7) / s := by ring
    exact h1.trans h2
  · push Not at hs2
    have h1 := L_le_pi_sq_div hs
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 / 3 < 3.5 := by nlinarith [Real.pi_pos]
    have h2 : Real.pi ^ 2 / (3 * s ^ 2) ≤ 7 / s := by
      have hinv : 1 / s < 2 := by rw [div_lt_iff₀ hs]; linarith
      calc Real.pi ^ 2 / (3 * s ^ 2)
          = (Real.pi ^ 2 / 3) * (1 / s) * (1 / s) := by ring
        _ ≤ 3.5 * 2 * (1 / s) := by
            have h12 : (Real.pi ^ 2 / 3) * (1 / s) ≤ 3.5 * 2 :=
              mul_le_mul hpi2.le hinv.le (by positivity) (by norm_num)
            exact mul_le_mul_of_nonneg_right h12 (by positivity)
        _ = 7 / s := by ring
    have h3 : 7 / s ≤ (Real.log (1 / t) + 7) / s :=
      div_le_div_of_nonneg_right (by linarith) hs.le
    exact h1.trans (h2.trans h3)

lemma L1_le_of_pos {s : ℝ} (hs : 0 < s) :
    L1 s ≤ (Real.exp s / (Real.exp s - 1)) * Real.pi ^ 2 / s ^ 3 := by
  rw [L1_eq_tsum hs]
  have hsub_s : 0 < Real.exp s - 1 := by linarith [Real.one_lt_exp_iff.mpr hs]
  have hdom : Summable (fun a : ℕ =>
      (6 * (Real.exp s / (Real.exp s - 1)) / s ^ 3) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ 2)) :=
    hasSum_inv_sq_succ.summable.mul_left _
  have hle : (∑' a : ℕ, (a + 1 : ℝ) * Real.exp (s * (a + 1 : ℝ)) /
        (Real.exp (s * (a + 1 : ℝ)) - 1) ^ 2) ≤
      ∑' a : ℕ, (6 * (Real.exp s / (Real.exp s - 1)) / s ^ 3) *
        ((1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ 2) := by
    apply Summable.tsum_le_tsum _ (summable_L1_term hs) hdom
    intro a
    set x : ℝ := s * (a + 1 : ℝ)
    have hx : 0 < x := by positivity
    have hsx : s ≤ x := by
      have ha1 : (1 : ℝ) ≤ (a + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) a]
      nlinarith
    have hsub_x : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.mpr hx]
    have hratio : Real.exp x / (Real.exp x - 1) ≤ Real.exp s / (Real.exp s - 1) := by
      have h1 : Real.exp x / (Real.exp x - 1) = 1 + 1 / (Real.exp x - 1) := by
        field_simp [hsub_x.ne']; ring
      have h2 : Real.exp s / (Real.exp s - 1) = 1 + 1 / (Real.exp s - 1) := by
        field_simp [hsub_s.ne']; ring
      rw [h1, h2]
      have hexp_le : Real.exp s - 1 ≤ Real.exp x - 1 := by linarith [Real.exp_le_exp.mpr hsx]
      linarith [one_div_le_one_div_of_le hsub_s hexp_le]
    have hexp3 : x ^ 3 / 6 ≤ Real.exp x - 1 := by
      have h := Real.sum_le_exp_of_nonneg hx.le 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac3] at h
      have hx2 : 0 ≤ x ^ 2 / 2 := by positivity
      linarith
    have hinv : 1 / (Real.exp x - 1) ≤ 6 / x ^ 3 := by
      calc 1 / (Real.exp x - 1)
          ≤ 1 / (x ^ 3 / 6) := one_div_le_one_div_of_le (by positivity) hexp3
        _ = 6 / x ^ 3 := by ring
    have hprod : Real.exp x / (Real.exp x - 1) ^ 2 ≤
        (Real.exp s / (Real.exp s - 1)) * (6 / x ^ 3) := by
      rw [show Real.exp x / (Real.exp x - 1) ^ 2 =
        (Real.exp x / (Real.exp x - 1)) * (1 / (Real.exp x - 1)) by
          rw [div_mul_div_comm, mul_one, sq]]
      exact mul_le_mul hratio hinv (by positivity) (by positivity)
    calc (a + 1 : ℝ) * Real.exp x / (Real.exp x - 1) ^ 2
        = (a + 1 : ℝ) * (Real.exp x / (Real.exp x - 1) ^ 2) := by ring
      _ ≤ (a + 1 : ℝ) * ((Real.exp s / (Real.exp s - 1)) * (6 / x ^ 3)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (6 * (Real.exp s / (Real.exp s - 1)) / s ^ 3) *
            ((1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ 2) := by
          simp only [x]
          have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hs.ne', ha]
  rw [tsum_mul_left, hasSum_inv_sq_succ.tsum_eq] at hle
  have heq : (6 * (Real.exp s / (Real.exp s - 1)) / s ^ 3) * (Real.pi ^ 2 / 6) =
      (Real.exp s / (Real.exp s - 1)) * Real.pi ^ 2 / s ^ 3 := by ring
  linarith

lemma L1_upper_mul {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (j : ℕ) :
    L1 (((j + 1 : ℕ) : ℝ) * t) ≤ (Real.log (1 / t) + 60) / (((j + 1 : ℕ) : ℝ) * t) ^ 2 := by
  set s : ℝ := ((j + 1 : ℕ) : ℝ) * t
  have hs : 0 < s := by positivity
  have hlogt : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht]; linarith)
  by_cases hs2 : s ≤ 1 / 2
  · have h1 := L1_upper hs hs2
    have hts : t ≤ s := by
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith
    have hlog : Real.log (1 / s) ≤ Real.log (1 / t) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le ht hts)
    have h2 : (1 / s ^ 2) * (Real.log (1 / s) + 15) ≤ (Real.log (1 / t) + 60) / s ^ 2 := by
      calc (1 / s ^ 2) * (Real.log (1 / s) + 15)
          ≤ (1 / s ^ 2) * (Real.log (1 / t) + 60) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (Real.log (1 / t) + 60) / s ^ 2 := by ring
    exact h1.trans h2
  · push Not at hs2
    have h1 := L1_le_of_pos hs
    have hsub_s : 1 / 2 < Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    have hratio : Real.exp s / (Real.exp s - 1) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    have hinv : 1 / s < 2 := by rw [div_lt_iff₀ hs]; linarith
    have h2 : (Real.exp s / (Real.exp s - 1)) * Real.pi ^ 2 / s ^ 3 ≤ 60 / s ^ 2 := by
      calc (Real.exp s / (Real.exp s - 1)) * Real.pi ^ 2 / s ^ 3
          = ((Real.exp s / (Real.exp s - 1)) * Real.pi ^ 2 * (1 / s)) * (1 / s ^ 2) := by ring
        _ ≤ (3 * 10 * 2) * (1 / s ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have h12 : (Real.exp s / (Real.exp s - 1)) * Real.pi ^ 2 ≤ 3 * 10 :=
              mul_le_mul hratio hpi2.le (by positivity) (by norm_num)
            exact mul_le_mul h12 hinv.le (by positivity) (by norm_num)
        _ = 60 / s ^ 2 := by ring
    have h3 : 60 / s ^ 2 ≤ (Real.log (1 / t) + 60) / s ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)
    exact h1.trans (h2.trans h3)

/-- `F(t) = sum_{m >= 1} 2 * d(m) * (-log (1 - exp(-t m)))`. -/
noncomputable def F (t : ℝ) : ℝ :=
  ∑' m : ℕ, (2 * (d (m + 1) : ℝ)) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))

/-- `G(t) = sum_{m >= 1} 2 * m * d(m) * exp(-t m) / (1 - exp(-t m))`. -/
noncomputable def G (t : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℝ) * (2 * (d (m + 1) : ℝ))) *
    (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))

lemma summable_F_double {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ =>
      (2 * (d (p.1 + 1) : ℝ)) *
        (Real.exp (-t * (p.1 + 1 : ℝ)) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ))) := by
  let f : ℕ × ℕ → ℝ := fun p =>
    (2 * (d (p.1 + 1) : ℝ)) *
      (Real.exp (-t * (p.1 + 1 : ℝ)) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ))
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ f p := fun _ => by positivity
  have hrow : ∀ j : ℕ, Summable (fun m : ℕ => f (m, j)) := by
    intro j
    have h := (summable_L (show 0 < ((j + 1 : ℕ) : ℝ) * t by positivity)).mul_left
      (2 / ((j + 1 : ℕ) : ℝ))
    refine h.congr fun m => ?_
    simp only [f]
    rw [← Real.exp_nat_mul]
    have harg : -(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ) =
        ((j + 1 : ℕ) : ℝ) * (-t * (m + 1 : ℝ)) := by ring
    rw [harg]
    ring
  have hcol_eq : ∀ j : ℕ,
      ∑' m : ℕ, f (m, j) = (2 / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) := by
    intro j
    have heq : (fun m : ℕ => f (m, j)) =
        (fun m : ℕ => (2 / ((j + 1 : ℕ) : ℝ)) *
          ((d (m + 1) : ℝ) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) := by
      ext m
      simp only [f]
      rw [← Real.exp_nat_mul]
      have harg : -(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ) =
          ((j + 1 : ℕ) : ℝ) * (-t * (m + 1 : ℝ)) := by ring
      rw [harg]
      ring
    rw [heq, tsum_mul_left]
    rfl
  have hcol_sum : Summable (fun j : ℕ => ∑' m : ℕ, f (m, j)) := by
    simp_rw [hcol_eq]
    have hdom : Summable (fun j : ℕ =>
        (2 * Real.pi ^ 2 / (3 * t ^ 2)) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2)) :=
      hasSum_inv_sq_succ.summable.mul_left _
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hdom
    · exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
    · have hL := L_le_pi_sq_div (show 0 < ((j + 1 : ℕ) : ℝ) * t by positivity)
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      calc (2 / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t)
          ≤ (2 / ((j + 1 : ℕ) : ℝ)) * (Real.pi ^ 2 / (3 * (((j + 1 : ℕ) : ℝ) * t) ^ 2)) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ = (2 * Real.pi ^ 2 / (3 * t ^ 2)) * (1 / ((j + 1 : ℕ) : ℝ) ^ 3) := by ring
        _ ≤ (2 * Real.pi ^ 2 / (3 * t ^ 2)) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith [sq_nonneg ((j + 1 : ℕ) : ℝ)]
  have hswap : Summable (fun p : ℕ × ℕ => f (p.2, p.1)) :=
    (summable_prod_of_nonneg (fun p => hf_nn (p.2, p.1))).mpr ⟨hrow, hcol_sum⟩
  exact hswap.prod_symm

lemma summable_F {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ =>
      (2 * (d (m + 1) : ℝ)) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))) := by
  have hd := summable_F_double ht
  have h1 := ((summable_prod_of_nonneg (fun p => by positivity)).mp hd).2
  refine h1.congr fun m => ?_
  dsimp only
  have hu0 : 0 ≤ Real.exp (-t * (m + 1 : ℝ)) := (Real.exp_pos _).le
  have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  rw [tsum_mul_left, (hasSum_neg_log_one_sub hu0 hu1).tsum_eq]

lemma F_eq_tsum {t : ℝ} (ht : 0 < t) :
    F t = ∑' j : ℕ, (2 / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) := by
  have hd := summable_F_double ht
  have hcomm := Summable.tsum_comm' hd
    (fun m => (summable_prod_of_nonneg (fun p => by positivity)).mp hd |>.1 m)
    (fun j => (summable_prod_of_nonneg (fun p => by positivity)).mp hd.prod_symm |>.1 j)
  dsimp only at hcomm
  have hlhs : ∑' m : ℕ, ∑' j : ℕ,
      (2 * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) = F t := by
    unfold F
    congr 1
    ext m
    have hu0 : 0 ≤ Real.exp (-t * (m + 1 : ℝ)) := (Real.exp_pos _).le
    have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    rw [tsum_mul_left, (hasSum_neg_log_one_sub hu0 hu1).tsum_eq]
  have hrhs : ∑' j : ℕ, ∑' m : ℕ,
      (2 * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) =
      ∑' j : ℕ, (2 / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) := by
    congr 1
    ext j
    have heq : (fun m : ℕ => (2 * (d (m + 1) : ℝ)) *
          (Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) =
        (fun m : ℕ => (2 / ((j + 1 : ℕ) : ℝ)) *
          ((d (m + 1) : ℝ) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) := by
      ext m
      rw [← Real.exp_nat_mul]
      have harg : -(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ) =
          ((j + 1 : ℕ) : ℝ) * (-t * (m + 1 : ℝ)) := by ring
      rw [harg]
      ring
    rw [heq, tsum_mul_left]
    unfold L
    rfl
  exact hlhs.symm.trans (hcomm.symm.trans hrhs)

lemma summable_F_tsum {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ => (2 / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t)) := by
  have hd := (summable_F_double ht).prod_symm
  have h1 := ((summable_prod_of_nonneg (fun p => by positivity)).mp hd).2
  refine h1.congr fun j => ?_
  have heq : (fun m : ℕ => (2 * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) =
      (fun m : ℕ => (2 / ((j + 1 : ℕ) : ℝ)) *
        ((d (m + 1) : ℝ) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) := by
    ext m
    rw [← Real.exp_nat_mul]
    have harg : -(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ) =
        ((j + 1 : ℕ) : ℝ) * (-t * (m + 1 : ℝ)) := by ring
    rw [harg]
    ring
  change (∑' m : ℕ, (2 * (d (m + 1) : ℝ)) *
        (Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) = _
  rw [heq, tsum_mul_left]
  unfold L
  rfl

lemma summable_G_double {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ =>
      ((p.1 + 1 : ℝ) * (2 * (d (p.1 + 1) : ℝ))) *
        Real.exp (-t * (p.1 + 1 : ℝ)) ^ (p.2 + 1)) := by
  let g : ℕ × ℕ → ℝ := fun p =>
    ((p.1 + 1 : ℝ) * (2 * (d (p.1 + 1) : ℝ))) *
      Real.exp (-t * (p.1 + 1 : ℝ)) ^ (p.2 + 1)
  have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ g p := fun _ => by positivity
  have hrow : ∀ j : ℕ, Summable (fun m : ℕ => g (m, j)) := by
    intro j
    have h := (summable_L1 (show 0 < ((j + 1 : ℕ) : ℝ) * t by positivity)).mul_left 2
    refine h.congr fun m => ?_
    simp only [g]
    rw [← Real.exp_nat_mul]
    have harg : -(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ) =
        ((j + 1 : ℕ) : ℝ) * (-t * (m + 1 : ℝ)) := by ring
    rw [harg]
    ring
  have hcol_eq : ∀ j : ℕ,
      ∑' m : ℕ, g (m, j) = 2 * L1 (((j + 1 : ℕ) : ℝ) * t) := by
    intro j
    have heq : (fun m : ℕ => g (m, j)) =
        (fun m : ℕ => 2 * (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) := by
      ext m
      simp only [g]
      rw [← Real.exp_nat_mul]
      have harg : -(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ) =
          ((j + 1 : ℕ) : ℝ) * (-t * (m + 1 : ℝ)) := by ring
      rw [harg]
      ring
    rw [heq, tsum_mul_left]
    rfl
  have hcol_sum : Summable (fun j : ℕ => ∑' m : ℕ, g (m, j)) := by
    simp_rw [hcol_eq]
    have hsub_t : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht]
    have hdom : Summable (fun j : ℕ =>
        (2 * (Real.exp t / (Real.exp t - 1)) * Real.pi ^ 2 / t ^ 3) *
          ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2)) :=
      hasSum_inv_sq_succ.summable.mul_left _
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hdom
    · exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
    · set s : ℝ := ((j + 1 : ℕ) : ℝ) * t
      have hs : 0 < s := by positivity
      have hts : t ≤ s := by
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        nlinarith
      have hsub_s : 0 < Real.exp s - 1 := by linarith [Real.one_lt_exp_iff.mpr hs]
      have hratio : Real.exp s / (Real.exp s - 1) ≤ Real.exp t / (Real.exp t - 1) := by
        have h1 : Real.exp s / (Real.exp s - 1) = 1 + 1 / (Real.exp s - 1) := by
          field_simp [hsub_s.ne']; ring
        have h2 : Real.exp t / (Real.exp t - 1) = 1 + 1 / (Real.exp t - 1) := by
          field_simp [hsub_t.ne']; ring
        rw [h1, h2]
        have hexp_le : Real.exp t - 1 ≤ Real.exp s - 1 := by linarith [Real.exp_le_exp.mpr hts]
        linarith [one_div_le_one_div_of_le hsub_t hexp_le]
      have hL1 := L1_le_of_pos hs
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      calc 2 * L1 s
          ≤ 2 * ((Real.exp s / (Real.exp s - 1)) * Real.pi ^ 2 / s ^ 3) :=
            mul_le_mul_of_nonneg_left hL1 (by norm_num)
        _ ≤ 2 * ((Real.exp t / (Real.exp t - 1)) * Real.pi ^ 2 / s ^ 3) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (2 * (Real.exp t / (Real.exp t - 1)) * Real.pi ^ 2 / t ^ 3) *
              (1 / ((j + 1 : ℕ) : ℝ) ^ 3) := by simp only [s]; ring
        _ ≤ (2 * (Real.exp t / (Real.exp t - 1)) * Real.pi ^ 2 / t ^ 3) *
              ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith [sq_nonneg ((j + 1 : ℕ) : ℝ)]
  have hswap : Summable (fun p : ℕ × ℕ => g (p.2, p.1)) :=
    (summable_prod_of_nonneg (fun p => hg_nn (p.2, p.1))).mpr ⟨hrow, hcol_sum⟩
  exact hswap.prod_symm

lemma summable_G {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ =>
      ((m + 1 : ℝ) * (2 * (d (m + 1) : ℝ))) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))) := by
  have hd := summable_G_double ht
  have h1 := ((summable_prod_of_nonneg (fun p => by positivity)).mp hd).2
  refine h1.congr fun m => ?_
  dsimp only
  have hu0 : 0 ≤ Real.exp (-t * (m + 1 : ℝ)) := (Real.exp_pos _).le
  have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  rw [tsum_mul_left, (hasSum_div_one_sub hu0 hu1).tsum_eq]

lemma G_eq_tsum {t : ℝ} (ht : 0 < t) :
    G t = ∑' j : ℕ, 2 * L1 (((j + 1 : ℕ) : ℝ) * t) := by
  let g : ℕ → ℕ → ℝ := fun m j =>
    ((m + 1 : ℝ) * (2 * (d (m + 1) : ℝ))) * Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1)
  have hd : Summable (Function.uncurry g) := summable_G_double ht
  have hcomm : (∑' j : ℕ, ∑' m : ℕ, g m j) = ∑' m : ℕ, ∑' j : ℕ, g m j :=
    Summable.tsum_comm' hd
      (fun m => ((summable_prod_of_nonneg (fun p => by simp only [Function.uncurry, g]; positivity)).mp hd).1 m)
      (fun j => ((summable_prod_of_nonneg (fun p => by simp only [Function.uncurry, g]; positivity)).mp hd.prod_symm).1 j)
  have hlhs : (∑' m : ℕ, ∑' j : ℕ, g m j) = G t := by
    unfold G
    congr 1
    ext m
    simp only [g]
    have hu0 : 0 ≤ Real.exp (-t * (m + 1 : ℝ)) := (Real.exp_pos _).le
    have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    rw [tsum_mul_left, (hasSum_div_one_sub hu0 hu1).tsum_eq]
  have hrhs : (∑' j : ℕ, ∑' m : ℕ, g m j) =
      ∑' j : ℕ, 2 * L1 (((j + 1 : ℕ) : ℝ) * t) := by
    congr 1
    ext j
    have heq : (fun m : ℕ => g m j) =
        (fun m : ℕ => 2 * (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
          Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) := by
      ext m
      simp only [g]
      rw [← Real.exp_nat_mul]
      have harg : -(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ) =
          ((j + 1 : ℕ) : ℝ) * (-t * (m + 1 : ℝ)) := by ring
      rw [harg]
      ring
    rw [heq, tsum_mul_left]
    unfold L1
    rfl
  exact hlhs.symm.trans (hcomm.symm.trans hrhs)

lemma summable_G_tsum {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ => 2 * L1 (((j + 1 : ℕ) : ℝ) * t)) := by
  have hd := (summable_G_double ht).prod_symm
  have h1 := ((summable_prod_of_nonneg (fun p => by positivity)).mp hd).2
  refine h1.congr fun j => ?_
  have heq : (fun m : ℕ => ((m + 1 : ℝ) * (2 * (d (m + 1) : ℝ))) *
        Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1)) =
      (fun m : ℕ => 2 * (((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)))) := by
    ext m
    rw [← Real.exp_nat_mul]
    have harg : -(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ) =
        ((j + 1 : ℕ) : ℝ) * (-t * (m + 1 : ℝ)) := by ring
    rw [harg]
    ring
  change (∑' m : ℕ, ((m + 1 : ℝ) * (2 * (d (m + 1) : ℝ))) *
        Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1)) = _
  rw [heq, tsum_mul_left]
  unfold L1
  rfl

lemma tendsto_F :
    Tendsto (fun t : ℝ => F t / (Real.log (1 / t) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 3)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hzeta := Metric.tendsto_nhds.mp tendsto_sum_inv_sq_succ (ε / 10) (by linarith)
  rcases hzeta.exists with ⟨K, hK⟩
  rw [Real.dist_eq] at hK
  have htail_sq : ∑' j : ℕ, (1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2 < ε / 10 := by
    have hsp := hasSum_inv_sq_succ.summable.sum_add_tsum_nat_add K
    rw [hasSum_inv_sq_succ.tsum_eq] at hsp
    have hlt := (abs_lt.mp hK).1
    linarith
  have hpart : Tendsto (fun t : ℝ =>
      ∑ j ∈ Finset.range K,
        (2 / ((j + 1 : ℕ) : ℝ)) * (L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := tendsto_finsetSum (Finset.range K) fun j _ =>
      (tendsto_L_mul (j + 1) (Nat.succ_pos j)).const_mul (2 / ((j + 1 : ℕ) : ℝ))
    convert h using 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum_close : Real.pi ^ 2 / 3 - ε / 5 <
      ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
    have h2 : ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 =
        2 * ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [h2]
    linarith [(abs_lt.mp hK).1]
  have hsum_le : ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 3 := by
    have h2 : ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 =
        2 * ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [h2]
    have hle := Summable.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
      hasSum_inv_sq_succ.summable
    rw [hasSum_inv_sq_succ.tsum_eq] at hle
    linarith
  have hev1 := hpart.eventually (Ioi_mem_nhds (by linarith :
    Real.pi ^ 2 / 3 - ε < ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2))
  have hev2 := hpart.eventually (Iio_mem_nhds (by linarith :
    ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 < Real.pi ^ 2 / 3 + ε / 2))
  have hbound_t : (0 : ℝ) < min (1 / 2) (Real.exp (-7)) := by positivity
  filter_upwards [hev1, hev2, Ioo_mem_nhdsGT hbound_t] with t ht1 ht2 ht
  have ht0 : 0 < t := ht.1
  have ht2' : t ≤ 1 / 2 := (lt_of_lt_of_le ht.2 (min_le_left _ _)).le
  have hte : t < Real.exp (-7) := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hlog7 : 7 ≤ Real.log (1 / t) := by
    have h1 : Real.exp 7 < 1 / t := by
      rw [lt_div_iff₀ ht0]
      have h2 := mul_lt_mul_of_pos_left hte (Real.exp_pos 7)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith
    have h2 := Real.log_lt_log (Real.exp_pos 7) h1
    rw [Real.log_exp] at h2
    linarith
  have hlogpos : 0 < Real.log (1 / t) := by linarith
  have hden : 0 < Real.log (1 / t) / t := div_pos hlogpos ht0
  have hsplit := (summable_F_tsum ht0).sum_add_tsum_nat_add K
  rw [← F_eq_tsum ht0] at hsplit
  have htail_nn : 0 ≤ ∑' j : ℕ, (2 / (((j + K) + 1 : ℕ) : ℝ)) * L ((((j + K) + 1 : ℕ) : ℝ) * t) :=
    tsum_nonneg fun _ => mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  have hF_ge : (∑ j ∈ Finset.range K,
      (2 / ((j + 1 : ℕ) : ℝ)) * (L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t))) ≤
      F t / (Real.log (1 / t) / t) := by
    have h := div_le_div_of_nonneg_right (by linarith :
      ∑ j ∈ Finset.range K, (2 / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) ≤ F t) hden.le
    rw [Finset.sum_div] at h
    simpa [mul_div_assoc] using h
  have htail_le : (∑' j : ℕ, (2 / (((j + K) + 1 : ℕ) : ℝ)) * L ((((j + K) + 1 : ℕ) : ℝ) * t)) ≤
      4 * (Real.log (1 / t) / t) * (∑' j : ℕ, (1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2) := by
    have hsh : Summable (fun j : ℕ => (1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2) :=
      hasSum_inv_sq_succ.summable.comp_injective (add_left_injective K)
    have hle : (∑' j : ℕ, (2 / (((j + K) + 1 : ℕ) : ℝ)) * L ((((j + K) + 1 : ℕ) : ℝ) * t)) ≤
        ∑' j : ℕ, (4 * (Real.log (1 / t) / t)) * ((1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2) := by
      apply Summable.tsum_le_tsum _
        ((summable_F_tsum ht0).comp_injective (add_left_injective K)) (hsh.mul_left _)
      intro j
      have hL := L_upper_mul ht0 ht2' (j + K)
      have h7 : Real.log (1 / t) + 7 ≤ 2 * Real.log (1 / t) := by linarith
      calc (2 / (((j + K) + 1 : ℕ) : ℝ)) * L ((((j + K) + 1 : ℕ) : ℝ) * t)
          ≤ (2 / (((j + K) + 1 : ℕ) : ℝ)) *
              ((Real.log (1 / t) + 7) / ((((j + K) + 1 : ℕ) : ℝ) * t)) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ (2 / (((j + K) + 1 : ℕ) : ℝ)) *
              ((2 * Real.log (1 / t)) / ((((j + K) + 1 : ℕ) : ℝ) * t)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_right h7 (by positivity)
        _ = (4 * (Real.log (1 / t) / t)) * ((1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2) := by ring
    exact hle.trans_eq tsum_mul_left
  have hF_le : F t / (Real.log (1 / t) / t) ≤
      (∑ j ∈ Finset.range K,
        (2 / ((j + 1 : ℕ) : ℝ)) * (L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t))) +
      4 * (ε / 10) := by
    rw [← hsplit, add_div, Finset.sum_div]
    have hdiv_tail : (∑' j : ℕ, (2 / (((j + K) + 1 : ℕ) : ℝ)) *
        L ((((j + K) + 1 : ℕ) : ℝ) * t)) / (Real.log (1 / t) / t) ≤ 4 * (ε / 10) := by
      calc _ ≤ (4 * (Real.log (1 / t) / t) *
              (∑' j : ℕ, (1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2)) / (Real.log (1 / t) / t) :=
            div_le_div_of_nonneg_right htail_le hden.le
        _ = 4 * (∑' j : ℕ, (1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2) := by
            field_simp [hden.ne']
        _ ≤ 4 * (ε / 10) := by linarith
    have heq_sum : (∑ j ∈ Finset.range K,
        (2 / ((j + 1 : ℕ) : ℝ)) * L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)) =
        ∑ j ∈ Finset.range K,
          (2 / ((j + 1 : ℕ) : ℝ)) * (L (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t)) := by
      apply Finset.sum_congr rfl
      intro j _; ring
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma tendsto_G :
    Tendsto (fun t : ℝ => G t / (Real.log (1 / t) / t ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 3)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hzeta := Metric.tendsto_nhds.mp tendsto_sum_inv_sq_succ (ε / 10) (by linarith)
  rcases hzeta.exists with ⟨K, hK⟩
  rw [Real.dist_eq] at hK
  have htail_sq : ∑' j : ℕ, (1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2 < ε / 10 := by
    have hsp := hasSum_inv_sq_succ.summable.sum_add_tsum_nat_add K
    rw [hasSum_inv_sq_succ.tsum_eq] at hsp
    have hlt := (abs_lt.mp hK).1
    linarith
  have hpart : Tendsto (fun t : ℝ =>
      ∑ j ∈ Finset.range K,
        2 * (L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := tendsto_finsetSum (Finset.range K) fun j _ =>
      (tendsto_L1_mul (j + 1) (Nat.succ_pos j)).const_mul 2
    convert h using 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum_close : Real.pi ^ 2 / 3 - ε / 5 <
      ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
    have h2 : ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 =
        2 * ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [h2]
    linarith [(abs_lt.mp hK).1]
  have hsum_le : ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 3 := by
    have h2 : ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 =
        2 * ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [h2]
    have hle := Summable.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
      hasSum_inv_sq_succ.summable
    rw [hasSum_inv_sq_succ.tsum_eq] at hle
    linarith
  have hev1 := hpart.eventually (Ioi_mem_nhds (by linarith :
    Real.pi ^ 2 / 3 - ε < ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2))
  have hev2 := hpart.eventually (Iio_mem_nhds (by linarith :
    ∑ j ∈ Finset.range K, (2 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 < Real.pi ^ 2 / 3 + ε / 2))
  have hbound_t : (0 : ℝ) < min (1 / 2) (Real.exp (-60)) := by positivity
  filter_upwards [hev1, hev2, Ioo_mem_nhdsGT hbound_t] with t ht1 ht2 ht
  have ht0 : 0 < t := ht.1
  have ht2' : t ≤ 1 / 2 := (lt_of_lt_of_le ht.2 (min_le_left _ _)).le
  have hte : t < Real.exp (-60) := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hlog60 : 60 ≤ Real.log (1 / t) := by
    have h1 : Real.exp 60 < 1 / t := by
      rw [lt_div_iff₀ ht0]
      have h2 := mul_lt_mul_of_pos_left hte (Real.exp_pos 60)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith
    have h2 := Real.log_lt_log (Real.exp_pos 60) h1
    rw [Real.log_exp] at h2
    linarith
  have hlogpos : 0 < Real.log (1 / t) := by linarith
  have hden : 0 < Real.log (1 / t) / t ^ 2 := div_pos hlogpos (sq_pos_of_pos ht0)
  have hsplit := (summable_G_tsum ht0).sum_add_tsum_nat_add K
  rw [← G_eq_tsum ht0] at hsplit
  have htail_nn : 0 ≤ ∑' j : ℕ, 2 * L1 ((((j + K) + 1 : ℕ) : ℝ) * t) :=
    tsum_nonneg fun _ => mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  have hG_ge : (∑ j ∈ Finset.range K,
      2 * (L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2))) ≤
      G t / (Real.log (1 / t) / t ^ 2) := by
    have h := div_le_div_of_nonneg_right (by linarith :
      ∑ j ∈ Finset.range K, 2 * L1 (((j + 1 : ℕ) : ℝ) * t) ≤ G t) hden.le
    rw [Finset.sum_div] at h
    simpa [mul_div_assoc] using h
  have htail_le : (∑' j : ℕ, 2 * L1 ((((j + K) + 1 : ℕ) : ℝ) * t)) ≤
      4 * (Real.log (1 / t) / t ^ 2) * (∑' j : ℕ, (1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2) := by
    have hsh : Summable (fun j : ℕ => (1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2) :=
      hasSum_inv_sq_succ.summable.comp_injective (add_left_injective K)
    have hle : (∑' j : ℕ, 2 * L1 ((((j + K) + 1 : ℕ) : ℝ) * t)) ≤
        ∑' j : ℕ, (4 * (Real.log (1 / t) / t ^ 2)) * ((1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2) := by
      apply Summable.tsum_le_tsum _
        ((summable_G_tsum ht0).comp_injective (add_left_injective K)) (hsh.mul_left _)
      intro j
      have hL1 := L1_upper_mul ht0 ht2' (j + K)
      have h60 : Real.log (1 / t) + 60 ≤ 2 * Real.log (1 / t) := by linarith
      calc 2 * L1 ((((j + K) + 1 : ℕ) : ℝ) * t)
          ≤ 2 * ((Real.log (1 / t) + 60) / ((((j + K) + 1 : ℕ) : ℝ) * t) ^ 2) :=
            mul_le_mul_of_nonneg_left hL1 (by norm_num)
        _ ≤ 2 * ((2 * Real.log (1 / t)) / ((((j + K) + 1 : ℕ) : ℝ) * t) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact div_le_div_of_nonneg_right h60 (by positivity)
        _ = (4 * (Real.log (1 / t) / t ^ 2)) * ((1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2) := by ring
    exact hle.trans_eq tsum_mul_left
  have hG_le : G t / (Real.log (1 / t) / t ^ 2) ≤
      (∑ j ∈ Finset.range K,
        2 * (L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2))) +
      4 * (ε / 10) := by
    rw [← hsplit, add_div, Finset.sum_div]
    have hdiv_tail : (∑' j : ℕ, 2 * L1 ((((j + K) + 1 : ℕ) : ℝ) * t)) /
        (Real.log (1 / t) / t ^ 2) ≤ 4 * (ε / 10) := by
      calc _ ≤ (4 * (Real.log (1 / t) / t ^ 2) *
              (∑' j : ℕ, (1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2)) / (Real.log (1 / t) / t ^ 2) :=
            div_le_div_of_nonneg_right htail_le hden.le
        _ = 4 * (∑' j : ℕ, (1 : ℝ) / (((j + K) + 1 : ℕ) : ℝ) ^ 2) := by
            field_simp [hden.ne']
        _ ≤ 4 * (ε / 10) := by linarith
    have heq_sum : (∑ j ∈ Finset.range K,
        2 * L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)) =
        ∑ j ∈ Finset.range K,
          2 * (L1 (((j + 1 : ℕ) : ℝ) * t) / (Real.log (1 / t) / t ^ 2)) := by
      apply Finset.sum_congr rfl
      intro j _; ring
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma F_tail_le {t C : ℝ} (ht : 0 < t) (hC : 2 ≤ C) (M : ℕ) (hM : C - 1 ≤ t * (M : ℝ)) :
    F t - ∑ m ∈ Finset.range M,
        (2 * (d (m + 1) : ℝ)) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤
      4 * Real.exp (-(C - 1) / 2) * L (t / 2) := by
  have hsplit := (summable_F ht).sum_add_tsum_nat_add M
  have hdiff : F t - ∑ m ∈ Finset.range M,
        (2 * (d (m + 1) : ℝ)) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) =
      ∑' m : ℕ, (2 * (d ((m + M) + 1) : ℝ)) *
        (-Real.log (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)))) := by
    unfold F
    linarith [hsplit]
  rw [hdiff]
  have hsF_shift : Summable (fun m : ℕ =>
      (2 * (d ((m + M) + 1) : ℝ)) * (-Real.log (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) :=
    (summable_F ht).comp_injective (add_left_injective M)
  have hdom : Summable (fun m : ℕ =>
      (4 * Real.exp (-(C - 1) / 2)) *
        ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)))) :=
    ((summable_L (by linarith)).comp_injective (add_left_injective M)).mul_left _
  have h1 : (∑' m : ℕ, (2 * (d ((m + M) + 1) : ℝ)) *
        (-Real.log (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) ≤
      ∑' m : ℕ, (4 * Real.exp (-(C - 1) / 2)) *
        ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := by
    apply Summable.tsum_le_tsum _ hsF_shift hdom
    intro m
    set u : ℝ := Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))
    have hu0 : 0 < u := Real.exp_pos _
    have harg1 : 1 ≤ t * ((m + M : ℕ) + 1 : ℝ) := by
      have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    have hu_half : u ≤ 1 / 2 := by
      have h1 : Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h1.trans h2
    have h1u : 0 < 1 - u := by linarith
    have hlog : -Real.log (1 - u) ≤ 2 * u := by
      have h1 : -Real.log (1 - u) = Real.log ((1 - u)⁻¹) := by rw [Real.log_inv]
      have h2 : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
      have h3 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
      have h4 : u / (1 - u) ≤ 2 * u := by
        rw [div_le_iff₀ h1u]
        nlinarith
      linarith
    have hexp : u ≤ Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := by
      simp only [u]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    have hlog2 : -Real.log (1 - u) ≤
        2 * (Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left hlog2
      (show (0 : ℝ) ≤ 2 * (d ((m + M) + 1) : ℝ) by positivity)
    linarith
  have htail : (∑' m : ℕ, (d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) ≤
      L (t / 2) := by
    have hsp := (summable_L (show 0 < t / 2 by linarith)).sum_add_tsum_nat_add M
    have hnn : 0 ≤ ∑ m ∈ Finset.range M, (d (m + 1) : ℝ) * Real.exp (-(t / 2) * (m + 1 : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    unfold L
    linarith
  calc _ ≤ ∑' m : ℕ, (4 * Real.exp (-(C - 1) / 2)) *
          ((d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := h1
    _ = (4 * Real.exp (-(C - 1) / 2)) *
          ∑' m : ℕ, (d ((m + M) + 1) : ℝ) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) :=
        tsum_mul_left
    _ ≤ 4 * Real.exp (-(C - 1) / 2) * L (t / 2) :=
        mul_le_mul_of_nonneg_left htail (by positivity)

lemma G_tail_le {t C : ℝ} (ht : 0 < t) (hC : 2 ≤ C) (M : ℕ) (hM : C - 1 ≤ t * (M : ℝ)) :
    G t - ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (2 * (d (m + 1) : ℝ))) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤
      4 * Real.exp (-(C - 1) / 2) * L1 (t / 2) := by
  have hsplit := (summable_G ht).sum_add_tsum_nat_add M
  have hdiff : G t - ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (2 * (d (m + 1) : ℝ))) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) =
      ∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (2 * (d ((m + M) + 1) : ℝ))) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)))) := by
    unfold G
    linarith [hsplit]
  rw [hdiff]
  have hsG_shift : Summable (fun m : ℕ =>
      (((m + M : ℕ) + 1 : ℝ) * (2 * (d ((m + M) + 1) : ℝ))) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) :=
    (summable_G ht).comp_injective (add_left_injective M)
  have hdom : Summable (fun m : ℕ =>
      (4 * Real.exp (-(C - 1) / 2)) *
        ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
          Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)))) :=
    ((summable_L1 (by linarith)).comp_injective (add_left_injective M)).mul_left _
  have h1 : (∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (2 * (d ((m + M) + 1) : ℝ))) *
        (Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) / (1 - Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))))) ≤
      ∑' m : ℕ, (4 * Real.exp (-(C - 1) / 2)) *
        ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
          Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := by
    apply Summable.tsum_le_tsum _ hsG_shift hdom
    intro m
    set u : ℝ := Real.exp (-t * ((m + M : ℕ) + 1 : ℝ))
    have hu0 : 0 < u := Real.exp_pos _
    have harg1 : 1 ≤ t * ((m + M : ℕ) + 1 : ℝ) := by
      have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    have hu_half : u ≤ 1 / 2 := by
      have h1 : Real.exp (-t * ((m + M : ℕ) + 1 : ℝ)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h1.trans h2
    have h1u : 0 < 1 - u := by linarith
    have hdiv : u / (1 - u) ≤ 2 * u := by
      rw [div_le_iff₀ h1u]
      nlinarith
    have hexp : u ≤ Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := by
      simp only [u]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm : (M : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    have hdiv2 : u / (1 - u) ≤
        2 * (Real.exp (-(C - 1) / 2) * Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left hdiv2
      (show (0 : ℝ) ≤ ((m + M : ℕ) + 1 : ℝ) * (2 * (d ((m + M) + 1) : ℝ)) by positivity)
    linarith
  have htail : (∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
        Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) ≤ L1 (t / 2) := by
    have hsp := (summable_L1 (show 0 < t / 2 by linarith)).sum_add_tsum_nat_add M
    have hnn : 0 ≤ ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (d (m + 1) : ℝ)) *
        Real.exp (-(t / 2) * (m + 1 : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    unfold L1
    linarith
  calc _ ≤ ∑' m : ℕ, (4 * Real.exp (-(C - 1) / 2)) *
          ((((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
            Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ))) := h1
    _ = (4 * Real.exp (-(C - 1) / 2)) *
          ∑' m : ℕ, (((m + M : ℕ) + 1 : ℝ) * (d ((m + M) + 1) : ℝ)) *
            Real.exp (-(t / 2) * ((m + M : ℕ) + 1 : ℝ)) := tsum_mul_left
    _ ≤ 4 * Real.exp (-(C - 1) / 2) * L1 (t / 2) :=
        mul_le_mul_of_nonneg_left htail (by positivity)

lemma sum_neg_log_one_sub_exp_le {t : ℝ} (ht : 0 < t) (M : ℕ) :
    ∑ m ∈ Finset.range M, (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤
      (Real.pi ^ 2 / 6) / t := by
  have hterm : ∀ m ∈ Finset.range M,
      -Real.log (1 - Real.exp (-t * (m + 1 : ℝ))) =
        ∑' j : ℕ, Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
    intro m _
    have hu0 : 0 ≤ Real.exp (-t * (m + 1 : ℝ)) := (Real.exp_pos _).le
    have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    exact (hasSum_neg_log_one_sub hu0 hu1).tsum_eq.symm
  rw [Finset.sum_congr rfl hterm]
  have hs_m : ∀ m ∈ Finset.range M,
      Summable (fun j : ℕ => Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := by
    intro m _
    have hu0 : 0 ≤ Real.exp (-t * (m + 1 : ℝ)) := (Real.exp_pos _).le
    have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    exact (hasSum_neg_log_one_sub hu0 hu1).summable
  rw [← Summable.tsum_finsetSum hs_m]
  have hdom : Summable (fun j : ℕ => (1 / t) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2)) :=
    hasSum_inv_sq_succ.summable.mul_left _
  have hle : (∑' j : ℕ, ∑ m ∈ Finset.range M,
        Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) ≤
      ∑' j : ℕ, (1 / t) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    apply Summable.tsum_le_tsum _ (summable_sum hs_m) hdom
    intro j
    rw [← Finset.sum_div]
    have hgeom : ∑ m ∈ Finset.range M, Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1) ≤
        1 / (Real.exp (((j + 1 : ℕ) : ℝ) * t) - 1) := by
      have hrewrite : ∀ m ∈ Finset.range M,
          Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1) =
            Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ)) := by
        intro m _
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [Finset.sum_congr rfl hrewrite, ← tsum_exp_succ (show 0 < ((j + 1 : ℕ) : ℝ) * t by positivity)]
      have hsumm : Summable (fun m : ℕ => Real.exp (-(((j + 1 : ℕ) : ℝ) * t) * (m + 1 : ℝ))) := by
        have hr : ‖Real.exp (-(((j + 1 : ℕ) : ℝ) * t))‖ < 1 := by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
        have h := (summable_geometric_of_norm_lt_one hr).comp_injective Nat.succ_injective
        refine h.congr fun m => ?_
        simp only [Function.comp_apply]
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      exact Summable.sum_le_tsum (Finset.range M) (fun _ _ => (Real.exp_pos _).le) hsumm
    have hexp : ((j + 1 : ℕ) : ℝ) * t ≤ Real.exp (((j + 1 : ℕ) : ℝ) * t) - 1 := by
      linarith [Real.add_one_le_exp (((j + 1 : ℕ) : ℝ) * t)]
    have hinv : 1 / (Real.exp (((j + 1 : ℕ) : ℝ) * t) - 1) ≤ 1 / (((j + 1 : ℕ) : ℝ) * t) :=
      one_div_le_one_div_of_le (by positivity) hexp
    calc (∑ m ∈ Finset.range M, Real.exp (-t * (m + 1 : ℝ)) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)
        ≤ (1 / (((j + 1 : ℕ) : ℝ) * t)) / ((j + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hgeom.trans hinv) (by positivity)
      _ = (1 / t) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by ring
  rw [tsum_mul_left, hasSum_inv_sq_succ.tsum_eq] at hle
  linarith [hle, show (1 / t) * (Real.pi ^ 2 / 6) = (Real.pi ^ 2 / 6) / t by ring]

/-! ### Section 4: Power series upper and lower bounds -/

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

/-- Truncated geometric polynomial `sum_{j = 0}^n X^(m * j)`. -/
noncomputable def geomPoly (n m : ℕ) : Polynomial ℕ :=
  ∑ j ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℕ) ^ (m * j)

lemma coeff_geomPoly_eq_geom {n m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ n) :
    (geomPoly n m).coeff i = PowerSeries.coeff i (geom m) := by
  unfold geomPoly geom
  rw [Polynomial.finsetSum_coeff, PowerSeries.coeff_mk]
  simp_rw [Polynomial.coeff_X_pow]
  by_cases hdiv : m ∣ i
  · rw [if_pos hdiv]
    rcases hdiv with ⟨j0, rfl⟩
    have hj0_mem : j0 ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      have : j0 ≤ m * j0 := Nat.le_mul_of_pos_left j0 hm
      omega
    rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hne
      have hne' : ¬(m * j0 = m * j) := fun h => hne (Nat.eq_of_mul_eq_mul_left hm h).symm
      simp [hne']
    · intro h; exact absurd hj0_mem h
  · rw [if_neg hdiv]
    apply Finset.sum_eq_zero
    intro j _
    have hne : ¬(i = m * j) := fun h => hdiv ⟨j, h⟩
    simp [hne]

lemma coeff_mul_eq_of_le {n : ℕ} {P₁ P₂ Q₁ Q₂ : PowerSeries ℕ}
    (hP : ∀ i ≤ n, PowerSeries.coeff i P₁ = PowerSeries.coeff i P₂)
    (hQ : ∀ i ≤ n, PowerSeries.coeff i Q₁ = PowerSeries.coeff i Q₂) :
    ∀ i ≤ n, PowerSeries.coeff i (P₁ * Q₁) = PowerSeries.coeff i (P₂ * Q₂) := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hsum : p.1 + p.2 = i := by simpa using hp
  rw [hP p.1 (by omega), hQ p.2 (by omega)]

lemma coeff_pow_eq_of_le {n k : ℕ} {P₁ P₂ : PowerSeries ℕ}
    (hP : ∀ i ≤ n, PowerSeries.coeff i P₁ = PowerSeries.coeff i P₂) :
    ∀ i ≤ n, PowerSeries.coeff i (P₁ ^ k) = PowerSeries.coeff i (P₂ ^ k) := by
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_le ih hP i hi

lemma coeff_prod_eq_of_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {n : ℕ}
    {f g : ι → PowerSeries ℕ}
    (hfg : ∀ m ∈ s, ∀ i ≤ n, PowerSeries.coeff i (f m) = PowerSeries.coeff i (g m)) :
    ∀ i ≤ n, PowerSeries.coeff i (∏ m ∈ s, f m) = PowerSeries.coeff i (∏ m ∈ s, g m) := by
  induction s using Finset.induction with
  | empty => intro i _; simp
  | @insert a s ha ih =>
    intro i hi
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine coeff_mul_eq_of_le (hfg a (Finset.mem_insert_self a s))
      (ih fun m hm => hfg m (Finset.mem_insert_of_mem hm)) i hi

lemma a_eq_poly_coeff (n : ℕ) :
    a n = (∏ m ∈ Finset.Icc 1 n, (geomPoly n m) ^ (2 * d m)).coeff n := by
  unfold a
  have hcast : ((∏ m ∈ Finset.Icc 1 n, (geomPoly n m) ^ (2 * d m) : Polynomial ℕ) : PowerSeries ℕ) =
      ∏ m ∈ Finset.Icc 1 n, ((geomPoly n m : PowerSeries ℕ) ^ (2 * d m)) := by
    change Polynomial.coeToPowerSeries.ringHom
      (∏ m ∈ Finset.Icc 1 n, (geomPoly n m) ^ (2 * d m)) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro m _
    rw [map_pow]
    rfl
  rw [← Polynomial.coeff_coe, hcast]
  apply coeff_prod_eq_of_le (Finset.Icc 1 n) _ n le_rfl
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  apply coeff_pow_eq_of_le
  intro i hi
  rw [Polynomial.coeff_coe]
  exact (coeff_geomPoly_eq_geom hm1 hi).symm

lemma eval₂_geomPoly_le (n m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hm : 1 ≤ m) :
    Polynomial.eval₂ (Nat.castRingHom ℝ) x (geomPoly n m) ≤ (1 - x ^ m)⁻¹ := by
  unfold geomPoly
  rw [Polynomial.eval₂_finsetSum]
  simp_rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, pow_mul]
  have hxm0 : 0 ≤ x ^ m := pow_nonneg hx0 m
  have hxm1 : x ^ m < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  have h1 : 0 < 1 - x ^ m := by linarith
  have hgeom : (∑ j ∈ Finset.range (n + 1), (x ^ m) ^ j) * (1 - x ^ m) =
      1 - (x ^ m) ^ (n + 1) := by
    have h := geom_sum_mul (x ^ m) (n + 1)
    linarith
  have hle : (∑ j ∈ Finset.range (n + 1), (x ^ m) ^ j) * (1 - x ^ m) ≤ 1 := by
    rw [hgeom]
    linarith [pow_nonneg hxm0 (n + 1)]
  rw [← one_div, le_div_iff₀ h1]
  exact hle

lemma log_a_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (a n : ℝ) ≤ t * (n : ℝ) + F t := by
  by_cases ha : a n = 0
  · rw [ha, Nat.cast_zero, Real.log_zero]
    have hF : 0 ≤ F t := tsum_nonneg fun m => by
      have hu1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have hlog : Real.log (1 - Real.exp (-t * (m + 1 : ℝ))) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-t * (m + 1 : ℝ))])
      exact mul_nonneg (by positivity) (by linarith)
    positivity
  · have hapos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    let P : Polynomial ℕ := ∏ m ∈ Finset.Icc 1 n, (geomPoly n m) ^ (2 * d m)
    have hP : (a n : ℝ) * (Real.exp (-t)) ^ n ≤
        Polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-t)) P := by
      rw [a_eq_poly_coeff n]
      exact coeff_mul_x_pow_le_eval₂ P n (Real.exp_pos _).le
    have hx0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hx1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have heval_le : Polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-t)) P ≤
        ∏ m ∈ Finset.Icc 1 n, ((1 - Real.exp (-t * (m : ℝ)))⁻¹) ^ (2 * d m) := by
      simp only [P, Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow]
      apply Finset.prod_le_prod
      · intro m _
        apply pow_nonneg
        unfold geomPoly
        rw [Polynomial.eval₂_finsetSum]
        exact Finset.sum_nonneg fun _ _ => by rw [Polynomial.eval₂_pow, Polynomial.eval₂_X]; positivity
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        apply pow_le_pow_left₀
        · unfold geomPoly
          rw [Polynomial.eval₂_finsetSum]
          exact Finset.sum_nonneg fun _ _ => by rw [Polynomial.eval₂_pow, Polynomial.eval₂_X]; positivity
        · have h := eval₂_geomPoly_le n m hx0 hx1 hm1
          have hpow : (Real.exp (-t)) ^ m = Real.exp (-t * (m : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rwa [hpow] at h
    have hprod_le := hP.trans heval_le
    have hlog := Real.log_le_log (mul_pos hapos (pow_pos (Real.exp_pos _) _)) hprod_le
    rw [Real.log_mul hapos.ne' (pow_pos (Real.exp_pos _) _).ne', Real.log_pow, Real.log_exp] at hlog
    have hterm_pos : ∀ m ∈ Finset.Icc 1 n,
        0 < ((1 - Real.exp (-t * (m : ℝ)))⁻¹) ^ (2 * d m) := by
      intro m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have h1 : Real.exp (-t * (m : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      positivity
    rw [Real.log_prod (fun m hm => (hterm_pos m hm).ne')] at hlog
    simp_rw [Real.log_pow, Real.log_inv] at hlog
    have hreindex : (∑ m ∈ Finset.Icc 1 n,
        ((2 * d m : ℕ) : ℝ) * (-Real.log (1 - Real.exp (-t * (m : ℝ))))) =
        ∑ k ∈ Finset.range n,
          (2 * (d (k + 1) : ℝ)) * (-Real.log (1 - Real.exp (-t * (k + 1 : ℝ)))) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_Icc] at hm₁ hm₂
        omega
      · intro k hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
        omega
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hsub : m - 1 + 1 = m := by omega
        have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hsub
        rw [hsub, hcast]
        push_cast
        ring
    rw [hreindex] at hlog
    have hsum_le : (∑ k ∈ Finset.range n,
        (2 * (d (k + 1) : ℝ)) * (-Real.log (1 - Real.exp (-t * (k + 1 : ℝ))))) ≤ F t := by
      unfold F
      apply Summable.sum_le_tsum (Finset.range n) _ (summable_F ht)
      intro k _
      have hu1 : Real.exp (-t * (k + 1 : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have hln : Real.log (1 - Real.exp (-t * (k + 1 : ℝ))) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-t * (k + 1 : ℝ))])
      exact mul_nonneg (by positivity) (by linarith)
    linarith

lemma sum_range_add_choose (D n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Nat.choose (i + D) i = Nat.choose (n + D + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (n + D + 1) n
    simp only [Nat.succ_eq_add_one] at h
    have h1 : n + 1 + D + 1 = n + D + 1 + 1 := by omega
    have h2 : n + 1 + D = n + D + 1 := by omega
    rw [h1, h2]
    exact h.symm

lemma hasSum_neg_binom (D : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun j : ℕ => (Nat.choose (j + D) j : ℝ) * x ^ j) (((1 - x) ^ (D + 1))⁻¹) := by
  induction D with
  | zero =>
    simpa [Nat.choose_self] using hasSum_geometric_of_lt_one hx0 hx1
  | succ D ih =>
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
    have hg := hasSum_geometric_of_lt_one hx0 hx1
    let aseq : ℕ → ℝ := fun i => (Nat.choose (i + D) i : ℝ) * x ^ i
    let bseq : ℕ → ℝ := fun j => x ^ j
    let A : ℕ → ℝ := fun N => ∑ i ∈ Finset.range N, aseq i
    let B : ℕ → ℝ := fun N => ∑ j ∈ Finset.range N, bseq j
    have hA : Tendsto A atTop (nhds (((1 - x) ^ (D + 1))⁻¹)) := ih.tendsto_sum_nat
    have hB : Tendsto B atTop (nhds ((1 - x)⁻¹)) := hg.tendsto_sum_nat
    have hhalf : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨2 * b, fun n hn => by omega⟩
    have hval : ((1 - x) ^ (D + 1))⁻¹ * (1 - x)⁻¹ = ((1 - x) ^ (D + 1 + 1))⁻¹ := by
      rw [pow_succ (1 - x) (D + 1), mul_inv]
    have hlo : Tendsto (fun N : ℕ => A (N / 2) * B (N / 2)) atTop (nhds (((1 - x) ^ (D + 1 + 1))⁻¹)) := by
      rw [← hval]; exact (hA.comp hhalf).mul (hB.comp hhalf)
    have hhi : Tendsto (fun N : ℕ => A N * B N) atTop (nhds (((1 - x) ^ (D + 1 + 1))⁻¹)) := by
      rw [← hval]; exact hA.mul hB
    have hS_eq : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (Nat.choose (n + (D + 1)) n : ℝ) * x ^ n =
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => p.1 + p.2 < N),
            aseq p.1 * bseq p.2 := by
      intro N
      have hterm : ∀ n ∈ Finset.range N,
          (Nat.choose (n + (D + 1)) n : ℝ) * x ^ n =
            ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => p.1 + p.2 = n),
              aseq p.1 * bseq p.2 := by
        intro n hn
        have hnN : n < N := Finset.mem_range.mp hn
        have hbij : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => p.1 + p.2 = n),
              aseq p.1 * bseq p.2 =
            ∑ i ∈ Finset.range (n + 1), aseq i * bseq (n - i) := by
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            omega
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_filter] at hp₁ hp₂
            ext
            · exact h
            · omega
          · intro i hi
            refine ⟨(i, n - i), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi ⊢
            omega
          · intro p hp
            simp only [Finset.mem_filter] at hp
            have hp2 : p.2 = n - p.1 := by omega
            rw [hp2]
        rw [hbij]
        have hinner : ∀ i ∈ Finset.range (n + 1),
            aseq i * bseq (n - i) = (Nat.choose (i + D) i : ℝ) * x ^ n := by
          intro i hi
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp only [aseq, bseq]
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hin]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Nat.cast_sum, sum_range_add_choose D n]
        have harg : n + D + 1 = n + (D + 1) := by omega
        rw [harg]
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        constructor
        · rintro ⟨n, hn, hp, hsum⟩
          exact ⟨hp, by omega⟩
        · rintro ⟨hp, hlt⟩
          exact ⟨p.1 + p.2, hlt, hp, rfl⟩
      · intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hne (hp1.2.symm.trans hp2.2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
    · intro N
      dsimp only
      rw [hS_eq N]
      have hmul : A (N / 2) * B (N / 2) =
          ∑ p ∈ Finset.range (N / 2) ×ˢ Finset.range (N / 2), aseq p.1 * bseq p.2 := by
        simp only [A, B, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hmul]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro _ _ _; simp only [aseq, bseq]; positivity
    · intro N
      dsimp only
      rw [hS_eq N]
      have hmul : A N * B N =
          ∑ p ∈ Finset.range N ×ˢ Finset.range N, aseq p.1 * bseq p.2 := by
        simp only [A, B, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hmul]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro _ _ _; simp only [aseq, bseq]; positivity

lemma neg_binom_mode_ineq (D : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let k : ℕ := ⌊(D : ℝ) * x / (1 - x)⌋₊
    ((1 - x) ^ (D + 1))⁻¹ ≤
      ((2 * ((D + 1 : ℕ) : ℝ) + 4) / (1 - x)) * ((Nat.choose (k + D) k : ℝ) * x ^ k) := by
  intro k
  let w : ℕ → ℝ := fun j => (Nat.choose (j + D) j : ℝ) * x ^ j
  have h1x : 0 < 1 - x := by linarith
  have hch : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + D) (j + 1) : ℝ) =
      ((j + D + 1 : ℕ) : ℝ) * (Nat.choose (j + D) j : ℝ) := by
    intro j
    have h := Nat.choose_mul (n := j + D + 1) (k := j + 1) (s := 1) (by omega)
    have hsub1 : j + D + 1 - 1 = j + D := by omega
    have hsub2 : j + 1 - 1 = j := by omega
    rw [hsub1, hsub2, Nat.choose_one_right, Nat.choose_one_right] at h
    have h1 : j + 1 + D = j + D + 1 := by omega
    rw [h1]
    exact_mod_cast (by linarith : (j + 1) * Nat.choose (j + D + 1) (j + 1) = (j + D + 1) * Nat.choose (j + D) j)
  have hinc : ∀ j < k, w j ≤ w (j + 1) := by
    intro j hj
    have hjfl : j + 1 ≤ k := Nat.succ_le_of_lt hj
    have hjp : ((j + 1 : ℕ) : ℝ) ≤ (D : ℝ) * x / (1 - x) :=
      (Nat.le_floor_iff (by positivity)).mp hjfl
    have hmul : ((j + 1 : ℕ) : ℝ) * (1 - x) ≤ (D : ℝ) * x := by
      have h := mul_le_mul_of_nonneg_right hjp h1x.le
      rwa [div_mul_cancel₀ _ h1x.ne'] at h
    have hratio : ((j + 1 : ℕ) : ℝ) ≤ ((j + D + 1 : ℕ) : ℝ) * x := by
      push_cast at hmul ⊢
      linarith
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((j + 1 : ℕ) : ℝ) * w j ≤ ((j + 1 : ℕ) : ℝ) * w (j + 1) := by
      simp only [w, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose (j + D) j : ℝ) * x ^ j)
          ≤ (((j + D + 1 : ℕ) : ℝ) * x) * ((Nat.choose (j + D) j : ℝ) * x ^ j) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (((j + D + 1 : ℕ) : ℝ) * (Nat.choose (j + D) j : ℝ)) * (x ^ j * x) := by ring
        _ = (((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + D) (j + 1) : ℝ)) * (x ^ j * x) := by rw [← hch j]
        _ = ((j + 1 : ℕ) : ℝ) * ((Nat.choose (j + 1 + D) (j + 1) : ℝ) * (x ^ j * x)) := by ring
    exact le_of_mul_le_mul_left hstep hpos
  have hdec : ∀ j, k ≤ j → w (j + 1) ≤ w j := by
    intro j hkj
    have hjp : (D : ℝ) * x / (1 - x) < ((j + 1 : ℕ) : ℝ) := by
      have h1 : (D : ℝ) * x / (1 - x) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (k : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hkj
      linarith
    have hmul : (D : ℝ) * x < ((j + 1 : ℕ) : ℝ) * (1 - x) := by
      have h := mul_lt_mul_of_pos_right hjp h1x
      rwa [div_mul_cancel₀ _ h1x.ne'] at h
    have hratio : ((j + D + 1 : ℕ) : ℝ) * x ≤ ((j + 1 : ℕ) : ℝ) := by
      push_cast at hmul ⊢
      linarith
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((j + 1 : ℕ) : ℝ) * w (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * w j := by
      simp only [w, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose (j + 1 + D) (j + 1) : ℝ) * (x ^ j * x))
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + D) (j + 1) : ℝ)) * (x ^ j * x) := by ring
        _ = (((j + D + 1 : ℕ) : ℝ) * (Nat.choose (j + D) j : ℝ)) * (x ^ j * x) := by rw [hch j]
        _ = (((j + D + 1 : ℕ) : ℝ) * x) * ((Nat.choose (j + D) j : ℝ) * x ^ j) := by ring
        _ ≤ ((j + 1 : ℕ) : ℝ) * ((Nat.choose (j + D) j : ℝ) * x ^ j) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
    exact le_of_mul_le_mul_left hstep hpos
  have hmax : ∀ j : ℕ, w j ≤ w k := by
    intro j
    rcases le_total j k with hjk | hkj
    · have haux : ∀ m, j ≤ m → m ≤ k → w j ≤ w m := by
        intro m hjm hmk
        induction m, hjm using Nat.le_induction with
        | base => exact le_rfl
        | succ m _ ih => exact (ih (Nat.le_of_succ_le hmk)).trans (hinc m hmk)
      exact haux k hjk le_rfl
    · induction j, hkj using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact (hdec m hm).trans ih
  let J : ℕ := 2 * k + 2
  let r : ℝ := (1 + x) / 2
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  have hgeo_step : ∀ j ≥ J, w (j + 1) ≤ r * w j := by
    intro j hj
    have hlt1 : (D : ℝ) * x / (1 - x) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt2 : 2 * ((D : ℝ) * x / (1 - x)) < ((j + 1 : ℕ) : ℝ) := by
      have hj' : (2 * k + 2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      push_cast
      linarith
    have hmul : 2 * ((D : ℝ) * x) < ((j + 1 : ℕ) : ℝ) * (1 - x) := by
      have h := mul_lt_mul_of_pos_right hlt2 h1x
      have heq : 2 * ((D : ℝ) * x / (1 - x)) * (1 - x) = 2 * ((D : ℝ) * x) := by
        field_simp [h1x.ne']
      linarith
    have hratio : ((j + D + 1 : ℕ) : ℝ) * x ≤ ((j + 1 : ℕ) : ℝ) * r := by
      simp only [r]
      push_cast at hmul ⊢
      linarith
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((j + 1 : ℕ) : ℝ) * w (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * (r * w j) := by
      simp only [w, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose (j + 1 + D) (j + 1) : ℝ) * (x ^ j * x))
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + D) (j + 1) : ℝ)) * (x ^ j * x) := by ring
        _ = (((j + D + 1 : ℕ) : ℝ) * (Nat.choose (j + D) j : ℝ)) * (x ^ j * x) := by rw [hch j]
        _ = (((j + D + 1 : ℕ) : ℝ) * x) * ((Nat.choose (j + D) j : ℝ) * x ^ j) := by ring
        _ ≤ (((j + 1 : ℕ) : ℝ) * r) * ((Nat.choose (j + D) j : ℝ) * x ^ j) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = ((j + 1 : ℕ) : ℝ) * (r * ((Nat.choose (j + D) j : ℝ) * x ^ j)) := by ring
    exact le_of_mul_le_mul_left hstep hpos
  have hgeo_tail : ∀ i : ℕ, w (i + J) ≤ r ^ i * w k := by
    intro i
    induction i with
    | zero => simpa using hmax J
    | succ i ih =>
      have h1 : w (i + 1 + J) = w ((i + J) + 1) := by congr 1; omega
      rw [h1, pow_succ']
      calc w ((i + J) + 1)
          ≤ r * w (i + J) := hgeo_step (i + J) (by omega)
        _ ≤ r * (r ^ i * w k) := mul_le_mul_of_nonneg_left ih hr0
        _ = r * r ^ i * w k := by ring
  have hhs := hasSum_neg_binom D hx0.le hx1
  have hsplit := hhs.summable.sum_add_tsum_nat_add J
  rw [hhs.tsum_eq] at hsplit
  have hhead : ∑ j ∈ Finset.range J, w j ≤ (J : ℝ) * w k := by
    calc ∑ j ∈ Finset.range J, w j
        ≤ ∑ _j ∈ Finset.range J, w k := Finset.sum_le_sum fun j _ => hmax j
      _ = (J : ℝ) * w k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htail : ∑' i : ℕ, w (i + J) ≤ (2 / (1 - x)) * w k := by
    have hgr := hasSum_geometric_of_lt_one hr0 hr1
    have hdom := hgr.summable.mul_right (w k)
    have h1 : ∑' i : ℕ, w (i + J) ≤ ∑' i : ℕ, r ^ i * w k :=
      Summable.tsum_le_tsum hgeo_tail (hhs.summable.comp_injective (add_left_injective J)) hdom
    rw [tsum_mul_right, hgr.tsum_eq] at h1
    have h1r : 1 - r = (1 - x) / 2 := by simp only [r]; ring
    have hinv : (1 - r)⁻¹ = 2 / (1 - x) := by rw [h1r, inv_div]
    rwa [hinv] at h1
  have hcoeff : (J : ℝ) + 2 / (1 - x) ≤ (2 * ((D + 1 : ℕ) : ℝ) + 4) / (1 - x) := by
    have hk_le : (k : ℝ) ≤ (D : ℝ) * x / (1 - x) := Nat.floor_le (by positivity)
    have hJ : (J : ℝ) = 2 * (k : ℝ) + 2 := by simp only [J]; push_cast; ring
    rw [hJ]
    have h1 : 2 * (k : ℝ) + 2 + 2 / (1 - x) ≤ 2 * ((D : ℝ) * x / (1 - x)) + 2 + 2 / (1 - x) := by
      linarith
    have h2 : 2 * ((D : ℝ) * x / (1 - x)) + 2 + 2 / (1 - x) ≤
        (2 * ((D + 1 : ℕ) : ℝ) + 4) / (1 - x) := by
      rw [le_div_iff₀ h1x]
      have hmul : (2 * ((D : ℝ) * x / (1 - x)) + 2 + 2 / (1 - x)) * (1 - x) =
          2 * (D : ℝ) * x + 2 * (1 - x) + 2 := by field_simp [h1x.ne']
      rw [hmul]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    exact h1.trans h2
  have hwk_nn : 0 ≤ w k := by simp only [w]; positivity
  calc ((1 - x) ^ (D + 1))⁻¹
      = (∑ j ∈ Finset.range J, w j) + (∑' i : ℕ, w (i + J)) := hsplit.symm
    _ ≤ (J : ℝ) * w k + (2 / (1 - x)) * w k := add_le_add hhead htail
    _ = ((J : ℝ) + 2 / (1 - x)) * w k := by ring
    _ ≤ ((2 * ((D + 1 : ℕ) : ℝ) + 4) / (1 - x)) * w k :=
        mul_le_mul_of_nonneg_right hcoeff hwk_nn

lemma coeff_mul_ge (P Q : PowerSeries ℕ) (i j : ℕ) :
    PowerSeries.coeff i P * PowerSeries.coeff j Q ≤ PowerSeries.coeff (i + j) (P * Q) := by
  rw [PowerSeries.coeff_mul]
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by simp
  exact Finset.single_le_sum (f := fun x => PowerSeries.coeff x.1 P * PowerSeries.coeff x.2 Q)
    (fun _ _ => Nat.zero_le _) hmem

lemma coeff_finset_prod_ge {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℕ) (c : ι → ℕ) :
    (∏ i ∈ s, PowerSeries.coeff (c i) (f i)) ≤ PowerSeries.coeff (∑ i ∈ s, c i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans
      (coeff_mul_ge (f a) (∏ i ∈ s, f i) (c a) (∑ i ∈ s, c i))

lemma coeff_geom_pow_ge (m D j : ℕ) (hm : 1 ≤ m) :
    Nat.choose (j + D) j ≤ PowerSeries.coeff (m * j) (geom m ^ (D + 1)) := by
  induction D generalizing j with
  | zero =>
    simp [geom, pow_one, dvd_mul_right]
  | succ D ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    let emb : ℕ ↪ ℕ × ℕ :=
      ⟨fun i => (m * i, m * (j - i)), fun i₁ i₂ h => by
        have h1 : m * i₁ = m * i₂ := congrArg Prod.fst h
        exact Nat.eq_of_mul_eq_mul_left hm h1⟩
    have hsub : (Finset.range (j + 1)).map emb ⊆ Finset.HasAntidiagonal.antidiagonal (m * j) := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨i, hi, rfl⟩
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      change m * i + m * (j - i) = m * j
      rw [← mul_add, Nat.add_sub_of_le hij]
    have hsum1 : ∑ p ∈ (Finset.range (j + 1)).map emb,
        PowerSeries.coeff p.1 (geom m ^ (D + 1)) * PowerSeries.coeff p.2 (geom m) ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m * j),
          PowerSeries.coeff p.1 (geom m ^ (D + 1)) * PowerSeries.coeff p.2 (geom m) :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_map] at hsum1
    have hsum2 : ∑ i ∈ Finset.range (j + 1), Nat.choose (i + D) i ≤
        ∑ i ∈ Finset.range (j + 1),
          PowerSeries.coeff (m * i) (geom m ^ (D + 1)) * PowerSeries.coeff (m * (j - i)) (geom m) := by
      apply Finset.sum_le_sum
      intro i _
      have hg : PowerSeries.coeff (m * (j - i)) (geom m) = 1 := by
        simp [geom, dvd_mul_right]
      rw [hg, mul_one]
      exact ih i
    rw [sum_range_add_choose D j] at hsum2
    have harg : j + D + 1 = j + (D + 1) := by omega
    rw [harg] at hsum2
    exact hsum2.trans hsum1

lemma prod_choose_le_a (n M : ℕ) (k : ℕ → ℕ)
    (hS : ∑ m ∈ Finset.range M, (m + 1) * k m + M < n) :
    (∏ m ∈ Finset.range M, Nat.choose (k m + (2 * d (m + 1) - 1)) (k m)) ≤ a n := by
  set S : ℕ := ∑ m ∈ Finset.range M, (m + 1) * k m
  set r : ℕ := n - S
  have hrM : M < r := by omega
  have hrn : r ≤ n := Nat.sub_le n S
  let c : ℕ → ℕ := fun m =>
    if m ≤ M then m * k (m - 1)
    else if m = r then r
    else 0
  let f : ℕ → PowerSeries ℕ := fun m => (geom m) ^ (2 * d m)
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (by omega)
  have hsum : ∑ m ∈ Finset.Icc 1 n, c m = n := by
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 M ∪ (Finset.Icc 1 n \ Finset.Icc 1 M) :=
      (Finset.union_sdiff_of_subset hsub).symm
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have h1 : ∑ m ∈ Finset.Icc 1 M, c m = S := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_Icc] at hm₁ hm₂
        omega
      · intro j hj
        refine ⟨j + 1, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
        omega
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
        simp only [c, if_pos hmM]
        have hsub1 : m - 1 + 1 = m := by omega
        rw [hsub1]
    have hr_mem : r ∈ Finset.Icc 1 n \ Finset.Icc 1 M := by
      simp only [Finset.mem_sdiff, Finset.mem_Icc]
      omega
    have h2 : ∑ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, c m = r := by
      rw [← Finset.add_sum_erase _ _ hr_mem]
      have hcr : c r = r := by
        simp [c, show ¬(r ≤ M) by omega]
      have hrest : ∑ m ∈ (Finset.Icc 1 n \ Finset.Icc 1 M).erase r, c m = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_Icc] at hm
        have hnot : ¬(m ≤ M) := by omega
        simp [c, hnot, hm.1]
      rw [hcr, hrest, add_zero]
    rw [h1, h2]
    omega
  have hge := coeff_finset_prod_ge (Finset.Icc 1 n) f c
  rw [hsum] at hge
  have ha_eq : PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 n, f m) = a n := rfl
  rw [ha_eq] at hge
  refine le_trans ?_ hge
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 M ∪ (Finset.Icc 1 n \ Finset.Icc 1 M) :=
    (Finset.union_sdiff_of_subset hsub).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  have hprod1 : (∏ m ∈ Finset.range M, Nat.choose (k m + (2 * d (m + 1) - 1)) (k m)) ≤
      ∏ m ∈ Finset.Icc 1 M, PowerSeries.coeff (c m) (f m) := by
    have hreindex : (∏ m ∈ Finset.Icc 1 M, PowerSeries.coeff (c m) (f m)) =
        ∏ m ∈ Finset.range M, PowerSeries.coeff ((m + 1) * k m) (f (m + 1)) := by
      refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj; refine ⟨j + 1, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
        simp only [c, if_pos hmM]
        have hsub1 : m - 1 + 1 = m := by omega
        rw [hsub1]
    rw [hreindex]
    apply Finset.prod_le_prod'
    intro m _
    have hd1 : 1 ≤ d (m + 1) := by
      unfold d
      exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.succ_ne_zero m⟩⟩
    have hD : 2 * d (m + 1) = (2 * d (m + 1) - 1) + 1 := by omega
    simp only [f]
    rw [hD]
    exact coeff_geom_pow_ge (m + 1) (2 * d (m + 1) - 1) (k m) (Nat.succ_pos m)
  have hprod2 : 1 ≤ ∏ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, PowerSeries.coeff (c m) (f m) := by
    apply Finset.one_le_prod'
    intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_Icc] at hm
    have hm1 : 1 ≤ m := hm.1.1
    have hnot : ¬(m ≤ M) := by omega
    have hd1 : 1 ≤ d m := by
      unfold d
      exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
    have hD : 2 * d m = (2 * d m - 1) + 1 := by omega
    by_cases hmr : m = r
    · simp only [c, if_neg hnot, if_pos hmr, f]
      rw [hD, hmr]
      have hch := coeff_geom_pow_ge r (2 * d r - 1) 1 (by omega)
      rw [mul_one] at hch
      exact (Nat.succ_le_of_lt (Nat.choose_pos (by omega))).trans hch
    · simp only [c, if_neg hnot, if_neg hmr, f]
      rw [hD]
      have hch := coeff_geom_pow_ge m (2 * d m - 1) 0 hm1
      simpa using hch
  calc (∏ m ∈ Finset.range M, Nat.choose (k m + (2 * d (m + 1) - 1)) (k m))
      = (∏ m ∈ Finset.range M, Nat.choose (k m + (2 * d (m + 1) - 1)) (k m)) * 1 := (mul_one _).symm
    _ ≤ (∏ m ∈ Finset.Icc 1 M, PowerSeries.coeff (c m) (f m)) *
          (∏ m ∈ Finset.Icc 1 n \ Finset.Icc 1 M, PowerSeries.coeff (c m) (f m)) :=
        Nat.mul_le_mul hprod1 hprod2

/-! ### Section 5: Asymptotic limits and main theorem -/

/-- Optimal Rankin saddle parameter `t_n = pi * sqrt (log n / (6 * n))`. -/
noncomputable def tn (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (Real.log (n : ℝ) / (6 * (n : ℝ)))

/-- Normalization denominator `sqrt (2 * n * log n / 3)`. -/
noncomputable def denom (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3)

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
    tn n * (n : ℝ) / denom n = Real.pi / 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  unfold tn denom
  have hden : Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) =
      2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
    rw [show 2 * (n : ℝ) * Real.log (n : ℝ) / 3 = 4 * ((n : ℝ) * Real.log (n : ℝ) / 6) by ring,
      Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hden, Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
    Real.sqrt_div (by positivity), Real.sqrt_mul hn0.le]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogpos).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
  field_simp [hsn, hsl, hs6]
  nlinarith [hsqn]

lemma log_div_tn_div_denom {n : ℕ} (hn2 : 2 ≤ n) :
    (Real.log (n : ℝ) / tn n) / denom n = 3 / Real.pi := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  unfold tn denom
  have hden : Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) =
      2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
    rw [show 2 * (n : ℝ) * Real.log (n : ℝ) / 3 = 4 * ((n : ℝ) * Real.log (n : ℝ) / 6) by ring,
      Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hden, Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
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

lemma eventually_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (a n : ℝ) / denom n < Real.pi + ε := by
  have hF : Tendsto (fun n : ℕ => F (tn n) / (Real.log (1 / tn n) / tn n))
      atTop (nhds (Real.pi ^ 2 / 3)) :=
    tendsto_F.comp tendsto_tn_nhdsGT
  have hlog := tendsto_log_inv_tn_div_log (c := 1) one_pos
  simp only [one_mul] at hlog
  have hprod : Tendsto (fun n : ℕ =>
      (Real.pi / 2) + (F (tn n) / (Real.log (1 / tn n) / tn n)) *
        (Real.log (1 / tn n) / Real.log (n : ℝ)) * (3 / Real.pi))
      atTop (nhds Real.pi) := by
    have h := (tendsto_const_nhds (x := Real.pi / 2)).add ((hF.mul hlog).mul_const (3 / Real.pi))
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
  have hdenpos : 0 < denom n := Real.sqrt_pos.mpr (by positivity)
  have hle := div_le_div_of_nonneg_right (log_a_le n htnpos) hdenpos.le
  have hterm1 := tn_mul_n_div_denom hn2
  have hterm2 : F (tn n) / denom n =
      (F (tn n) / (Real.log (1 / tn n) / tn n)) *
        (Real.log (1 / tn n) / Real.log (n : ℝ)) * (3 / Real.pi) := by
    have hratio := log_div_tn_div_denom hn2
    have hlog1 : 0 < Real.log (1 / tn n) := Real.log_pos (by rw [one_lt_div htnpos]; linarith [htn.2])
    rw [← hratio]
    field_simp [hlog1.ne', htnpos.ne', hlogpos.ne', hdenpos.ne']
  rw [add_div, hterm1, hterm2] at hle
  linarith

lemma tendsto_G_div_n {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => G (c * tn n) / (n : ℝ)) atTop (nhds (1 / c ^ 2)) := by
  have hG : Tendsto (fun n : ℕ => G (c * tn n) / (Real.log (1 / (c * tn n)) / (c * tn n) ^ 2))
      atTop (nhds (Real.pi ^ 2 / 3)) :=
    tendsto_G.comp (tendsto_c_tn_nhdsGT hc)
  have hlog := tendsto_log_inv_tn_div_log hc
  have hprod : Tendsto (fun n : ℕ =>
      (G (c * tn n) / (Real.log (1 / (c * tn n)) / (c * tn n) ^ 2)) *
        (Real.log (1 / (c * tn n)) / Real.log (n : ℝ)) * (6 / (Real.pi ^ 2 * c ^ 2)))
      atTop (nhds (1 / c ^ 2)) := by
    have h := (hG.mul hlog).mul_const (6 / (Real.pi ^ 2 * c ^ 2))
    have hval : Real.pi ^ 2 / 3 * (1 / 2) * (6 / (Real.pi ^ 2 * c ^ 2)) = 1 / c ^ 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hc.ne']
      ring
    rwa [hval] at h
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn2 htn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < c * tn n := htn.1
  have hlog1 : 0 < Real.log (1 / (c * tn n)) := Real.log_pos (by rw [one_lt_div ht0]; linarith [htn.2])
  have hsq : (c * tn n) ^ 2 = c ^ 2 * Real.pi ^ 2 * (Real.log (n : ℝ) / (6 * (n : ℝ))) := by
    unfold tn
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [hsq]
  field_simp [hlog1.ne', hlogpos.ne', hn0.ne', hpi, hc.ne']

lemma tendsto_L1_half_div_n {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => L1 (c * tn n / 2) / (n : ℝ))
      atTop (nhds (12 / (Real.pi ^ 2 * c ^ 2))) := by
  have hc2 : 0 < c / 2 := by linarith
  have hL1 : Tendsto (fun n : ℕ =>
      L1 ((c / 2) * tn n) / (Real.log (1 / ((c / 2) * tn n)) / ((c / 2) * tn n) ^ 2))
      atTop (nhds 1) := by
    have h := (tendsto_L1_mul 1 le_rfl).comp (tendsto_c_tn_nhdsGT hc2)
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    rw [h1] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_one, one_mul]
  have hlog := tendsto_log_inv_tn_div_log hc2
  have hprod : Tendsto (fun n : ℕ =>
      (L1 ((c / 2) * tn n) / (Real.log (1 / ((c / 2) * tn n)) / ((c / 2) * tn n) ^ 2)) *
        (Real.log (1 / ((c / 2) * tn n)) / Real.log (n : ℝ)) * (24 / (Real.pi ^ 2 * c ^ 2)))
      atTop (nhds (12 / (Real.pi ^ 2 * c ^ 2))) := by
    have h := (hL1.mul hlog).mul_const (24 / (Real.pi ^ 2 * c ^ 2))
    have hval : 1 * (1 / 2) * (24 / (Real.pi ^ 2 * c ^ 2)) = 12 / (Real.pi ^ 2 * c ^ 2) := by ring
    rwa [hval] at h
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc2).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn2 htn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < (c / 2) * tn n := htn.1
  have hlog1 : 0 < Real.log (1 / ((c / 2) * tn n)) :=
    Real.log_pos (by rw [one_lt_div ht0]; linarith [htn.2])
  have harg : (c / 2) * tn n = c * tn n / 2 := by ring
  have hlog1' : Real.log (2 / (c * tn n)) ≠ 0 := by
    have heq : 1 / ((c / 2) * tn n) = 2 / (c * tn n) := by ring
    rw [heq] at hlog1
    exact hlog1.ne'
  have hsq : ((c / 2) * tn n) ^ 2 = (c ^ 2 / 4) * Real.pi ^ 2 * (Real.log (n : ℝ) / (6 * (n : ℝ))) := by
    unfold tn
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [hsq, harg]
  have hdiv2 : 1 / (c * tn n / 2) = 2 / (c * tn n) := by ring
  rw [hdiv2]
  field_simp [hlog1', hlogpos.ne', hn0.ne', hpi, hc.ne']
  ring

lemma tendsto_F_c_div_denom {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => F (c * tn n) / denom n) atTop (nhds (Real.pi / (2 * c))) := by
  have hF : Tendsto (fun n : ℕ => F (c * tn n) / (Real.log (1 / (c * tn n)) / (c * tn n)))
      atTop (nhds (Real.pi ^ 2 / 3)) :=
    tendsto_F.comp (tendsto_c_tn_nhdsGT hc)
  have hlog := tendsto_log_inv_tn_div_log hc
  have hprod : Tendsto (fun n : ℕ =>
      (F (c * tn n) / (Real.log (1 / (c * tn n)) / (c * tn n))) *
        (Real.log (1 / (c * tn n)) / Real.log (n : ℝ)) * (3 / (Real.pi * c)))
      atTop (nhds (Real.pi / (2 * c))) := by
    have h := (hF.mul hlog).mul_const (3 / (Real.pi * c))
    have hval : Real.pi ^ 2 / 3 * (1 / 2) * (3 / (Real.pi * c)) = Real.pi / (2 * c) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hc.ne']
    rwa [hval] at h
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn2 htn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < c * tn n := htn.1
  have htn_ne : tn n ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ht0; exact lt_irrefl 0 ht0
  have hlog1 : 0 < Real.log (1 / (c * tn n)) := Real.log_pos (by rw [one_lt_div ht0]; linarith [htn.2])
  have hdenpos : 0 < denom n := Real.sqrt_pos.mpr (by positivity)
  have hratio := log_div_tn_div_denom hn2
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h3 : 3 / (Real.pi * c) = (Real.log (n : ℝ) / tn n / denom n) / c := by
    rw [hratio]; ring
  rw [h3]
  field_simp [hlog1.ne', ht0.ne', htn_ne, hlogpos.ne', hdenpos.ne', hc.ne']

lemma tendsto_L_half_div_denom {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => L (c * tn n / 2) / denom n) atTop (nhds (3 / (Real.pi * c))) := by
  have hc2 : 0 < c / 2 := by linarith
  have hL : Tendsto (fun n : ℕ =>
      L ((c / 2) * tn n) / (Real.log (1 / ((c / 2) * tn n)) / ((c / 2) * tn n)))
      atTop (nhds 1) := by
    have h := (tendsto_L_mul 1 le_rfl).comp (tendsto_c_tn_nhdsGT hc2)
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_one, one_mul]
  have hlog := tendsto_log_inv_tn_div_log hc2
  have hprod : Tendsto (fun n : ℕ =>
      (L ((c / 2) * tn n) / (Real.log (1 / ((c / 2) * tn n)) / ((c / 2) * tn n))) *
        (Real.log (1 / ((c / 2) * tn n)) / Real.log (n : ℝ)) * (6 / (Real.pi * c)))
      atTop (nhds (3 / (Real.pi * c))) := by
    have h := (hL.mul hlog).mul_const (6 / (Real.pi * c))
    have hval : 1 * (1 / 2) * (6 / (Real.pi * c)) = 3 / (Real.pi * c) := by ring
    rwa [hval] at h
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_c_tn_nhdsGT hc2).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn2 htn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have ht0 : 0 < (c / 2) * tn n := htn.1
  have hlog1 : 0 < Real.log (1 / ((c / 2) * tn n)) :=
    Real.log_pos (by rw [one_lt_div ht0]; linarith [htn.2])
  have hlog1' : Real.log (2 / (c * tn n)) ≠ 0 := by
    have heq : 1 / ((c / 2) * tn n) = 2 / (c * tn n) := by ring
    rw [heq] at hlog1
    exact hlog1.ne'
  have hdenpos : 0 < denom n := Real.sqrt_pos.mpr (by positivity)
  have hratio := log_div_tn_div_denom hn2
  have harg : (c / 2) * tn n = c * tn n / 2 := by ring
  have h6 : 6 / (Real.pi * c) = 2 * ((Real.log (n : ℝ) / tn n / denom n) / c) := by
    rw [hratio]; ring
  rw [h6, harg]
  have hdiv2 : 1 / (c * tn n / 2) = 2 / (c * tn n) := by ring
  rw [hdiv2]
  have htn_ne : tn n ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ht0; exact lt_irrefl 0 ht0
  field_simp [hlog1', hlogpos.ne', hdenpos.ne', hc.ne', htn_ne]

lemma tendsto_M_err_div_n {c C : ℝ} (hc : 0 < c) (hC : 2 ≤ C) :
    Tendsto (fun n : ℕ =>
      ((⌊C / (c * tn n)⌋₊ : ℝ) / (c * tn n) + (⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 +
        (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ))
      atTop (nhds 0) := by
  have hlog_inv : Tendsto (fun n : ℕ => (1 : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hhi : Tendsto (fun n : ℕ => (6 * (C + C ^ 2 + C) / (c ^ 2 * Real.pi ^ 2)) * (1 / Real.log (n : ℝ)))
      atTop (nhds 0) := by
    simpa using hlog_inv.const_mul (6 * (C + C ^ 2 + C) / (c ^ 2 * Real.pi ^ 2))
  refine squeeze_zero' ?_ ?_ hhi
  · filter_upwards [eventually_ge_atTop 2,
      (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))] with n _ htn
    have ht0 : 0 < c * tn n := htn.1
    positivity
  · filter_upwards [eventually_ge_atTop 2,
      (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))] with n hn2 htn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have ht0 : 0 < c * tn n := htn.1
    have ht1 : c * tn n < 1 := htn.2
    have hM_le : (⌊C / (c * tn n)⌋₊ : ℝ) ≤ C / (c * tn n) := Nat.floor_le (by positivity)
    have hM_div : (⌊C / (c * tn n)⌋₊ : ℝ) / (c * tn n) ≤ C / (c * tn n) ^ 2 := by
      calc (⌊C / (c * tn n)⌋₊ : ℝ) / (c * tn n)
          ≤ (C / (c * tn n)) / (c * tn n) := div_le_div_of_nonneg_right hM_le ht0.le
        _ = C / (c * tn n) ^ 2 := by ring
    have hM_sq : (⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 ≤ C ^ 2 / (c * tn n) ^ 2 := by
      calc (⌊C / (c * tn n)⌋₊ : ℝ) ^ 2
          ≤ (C / (c * tn n)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 2
        _ = C ^ 2 / (c * tn n) ^ 2 := by ring
    have hM_one : (⌊C / (c * tn n)⌋₊ : ℝ) ≤ C / (c * tn n) ^ 2 := by
      have h1 : 1 / (c * tn n) ≤ 1 / (c * tn n) ^ 2 := by
        apply one_div_le_one_div_of_le (sq_pos_of_pos ht0)
        nlinarith
      calc (⌊C / (c * tn n)⌋₊ : ℝ)
          ≤ C * (1 / (c * tn n)) := by linarith [show C / (c * tn n) = C * (1 / (c * tn n)) by ring]
        _ ≤ C * (1 / (c * tn n) ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = C / (c * tn n) ^ 2 := by ring
    have hsq : (c * tn n) ^ 2 = c ^ 2 * Real.pi ^ 2 * (Real.log (n : ℝ) / (6 * (n : ℝ))) := by
      unfold tn
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsum : (⌊C / (c * tn n)⌋₊ : ℝ) / (c * tn n) + (⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 +
        (⌊C / (c * tn n)⌋₊ : ℝ) ≤ (C + C ^ 2 + C) / (c * tn n) ^ 2 := by
      linarith [show C / (c * tn n) ^ 2 + C ^ 2 / (c * tn n) ^ 2 + C / (c * tn n) ^ 2 =
        (C + C ^ 2 + C) / (c * tn n) ^ 2 by ring]
    calc ((⌊C / (c * tn n)⌋₊ : ℝ) / (c * tn n) + (⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 +
            (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ)
        ≤ ((C + C ^ 2 + C) / (c * tn n) ^ 2) / (n : ℝ) := div_le_div_of_nonneg_right hsum hn0.le
      _ = (6 * (C + C ^ 2 + C) / (c ^ 2 * Real.pi ^ 2)) * (1 / Real.log (n : ℝ)) := by
          rw [hsq]
          field_simp [hlogpos.ne', hn0.ne', hpi, hc.ne']

lemma tendsto_err_div_denom {c C : ℝ} (hc : 0 < c) (hC : 2 ≤ C) :
    Tendsto (fun n : ℕ =>
      ((⌊C / (c * tn n)⌋₊ : ℝ) * (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 4) +
        (Real.pi ^ 2 / 6) / (c * tn n)) / denom n)
      atTop (nhds 0) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    simp only [one_mul, add_zero, pow_one] at h
    exact h.comp hlogn
  have hinv_log : Tendsto (fun n : ℕ => (1 : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogn
  have hconst_lim : Tendsto (fun n : ℕ =>
      (3 * (C + Real.pi ^ 2 / 6) / (Real.pi * c)) *
        (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) + (4 + Real.log 4) * (1 / Real.log (n : ℝ))))
      atTop (nhds 0) := by
    have h := (hloglog.add (hinv_log.const_mul (4 + Real.log 4))).const_mul
      (3 * (C + Real.pi ^ 2 / 6) / (Real.pi * c))
    simpa using h
  refine squeeze_zero' ?_ ?_ hconst_lim
  · filter_upwards [eventually_ge_atTop 2,
      (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < C / 2 by linarith))] with n hn2 htn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have ht0 : 0 < c * tn n := htn.1
    have hM1 : 1 ≤ ⌊C / (c * tn n)⌋₊ := Nat.le_floor (by rw [Nat.cast_one, one_le_div ht0]; linarith [htn.2])
    have hM1r : (1 : ℝ) ≤ (⌊C / (c * tn n)⌋₊ : ℝ) := by exact_mod_cast hM1
    have hlogM : 0 ≤ Real.log (⌊C / (c * tn n)⌋₊ : ℝ) := Real.log_nonneg hM1r
    have hloglogM : 0 ≤ Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) :=
      Real.log_nonneg (by linarith)
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hdenpos : 0 < denom n := Real.sqrt_pos.mpr (by positivity)
    positivity
  · have hM_lt_n : ∀ᶠ n : ℕ in atTop, C / (c * tn n) ≤ (n : ℝ) := by
      have hdiv : Tendsto (fun n : ℕ => (C / (c * tn n)) / (n : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => Real.sqrt (6 / ((n : ℝ) * Real.log (n : ℝ))) * (C / (c * Real.pi)))
            atTop (nhds 0) := by
          have hnlog : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlogn
          have hinv : Tendsto (fun n : ℕ => 6 / ((n : ℝ) * Real.log (n : ℝ))) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hnlog
          have hsq := (Real.continuous_sqrt.tendsto 0).comp hinv
          rw [Real.sqrt_zero] at hsq
          simpa using hsq.mul_const (C / (c * Real.pi))
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn2
        have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
        have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
        unfold tn
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_mul hn0.le,
          Real.sqrt_div hlogpos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
        have hsl : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogpos).ne'
        have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
        have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hsn, hsl, hs6, hpi, hc.ne']
        rw [hsqn]
      filter_upwards [hdiv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        eventually_ge_atTop 2] with n hlt hn2
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      exact ((div_lt_one hn0).mp hlt).le
    filter_upwards [eventually_ge_atTop 8, hM_lt_n,
      (tendsto_c_tn_nhdsGT hc).eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < C / 2 by linarith))] with n hn8 hMn htn
    have hn2 : 2 ≤ n := by omega
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog2 : 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp 2 ≤ (n : ℝ) := by
        have he : Real.exp 1 ≤ 2.8 := by linarith [Real.exp_one_lt_d9]
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have hn8r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
        nlinarith [Real.exp_pos 1]
      have h2 := Real.log_le_log (Real.exp_pos 2) h1
      rwa [Real.log_exp] at h2
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have ht0 : 0 < c * tn n := htn.1
    have hM1 : 1 ≤ ⌊C / (c * tn n)⌋₊ := Nat.le_floor (by rw [Nat.cast_one, one_le_div ht0]; linarith [htn.2])
    have hM1r : (1 : ℝ) ≤ (⌊C / (c * tn n)⌋₊ : ℝ) := by exact_mod_cast hM1
    have hM_le : (⌊C / (c * tn n)⌋₊ : ℝ) ≤ C / (c * tn n) := Nat.floor_le (by positivity)
    have hlogM_le : Real.log (⌊C / (c * tn n)⌋₊ : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (hM_le.trans hMn)
    have hloglog_le : Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 4 ≤
        Real.log (Real.log (n : ℝ)) + (4 + Real.log 4) := by
      have h1 : Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2 ≤ 2 * Real.log (n : ℝ) := by linarith
      have h2 : Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) ≤ Real.log (2 * Real.log (n : ℝ)) :=
        Real.log_le_log (by linarith [Real.log_nonneg hM1r]) h1
      rw [Real.log_mul (by norm_num) hlogpos.ne'] at h2
      have hlog2_le : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      linarith
    have hdenpos : 0 < denom n := Real.sqrt_pos.mpr (by positivity)
    have hratio := log_div_tn_div_denom hn2
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
    have hnum : (⌊C / (c * tn n)⌋₊ : ℝ) *
          (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 4) +
          (Real.pi ^ 2 / 6) / (c * tn n) ≤
        ((C + Real.pi ^ 2 / 6) / (c * tn n)) * (Real.log (Real.log (n : ℝ)) + (4 + Real.log 4)) := by
      have h1 : (⌊C / (c * tn n)⌋₊ : ℝ) *
            (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 4) ≤
          (C / (c * tn n)) * (Real.log (Real.log (n : ℝ)) + (4 + Real.log 4)) :=
        mul_le_mul hM_le hloglog_le (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2 by linarith [Real.log_nonneg hM1r])]) (by positivity)
      have h2 : (Real.pi ^ 2 / 6) / (c * tn n) ≤
          ((Real.pi ^ 2 / 6) / (c * tn n)) * (Real.log (Real.log (n : ℝ)) + (4 + Real.log 4)) := by
        have hge1 : 1 ≤ Real.log (Real.log (n : ℝ)) + (4 + Real.log 4) := by linarith
        nlinarith [show (0 : ℝ) ≤ (Real.pi ^ 2 / 6) / (c * tn n) by positivity]
      linarith [show ((C + Real.pi ^ 2 / 6) / (c * tn n)) * (Real.log (Real.log (n : ℝ)) + (4 + Real.log 4)) =
        (C / (c * tn n)) * (Real.log (Real.log (n : ℝ)) + (4 + Real.log 4)) +
        ((Real.pi ^ 2 / 6) / (c * tn n)) * (Real.log (Real.log (n : ℝ)) + (4 + Real.log 4)) by ring]
    calc ((⌊C / (c * tn n)⌋₊ : ℝ) *
            (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 4) +
            (Real.pi ^ 2 / 6) / (c * tn n)) / denom n
        ≤ (((C + Real.pi ^ 2 / 6) / (c * tn n)) *
            (Real.log (Real.log (n : ℝ)) + (4 + Real.log 4))) / denom n :=
          div_le_div_of_nonneg_right hnum hdenpos.le
      _ = (3 * (C + Real.pi ^ 2 / 6) / (Real.pi * c)) *
            (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) + (4 + Real.log 4) * (1 / Real.log (n : ℝ))) := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have htn_ne : tn n ≠ 0 := by
            intro h0; rw [h0, mul_zero] at ht0; exact lt_irrefl 0 ht0
          have h3 : 3 / Real.pi = (Real.log (n : ℝ) / tn n) / denom n := hratio.symm
          calc (((C + Real.pi ^ 2 / 6) / (c * tn n)) *
                  (Real.log (Real.log (n : ℝ)) + (4 + Real.log 4))) / denom n
              = (((Real.log (n : ℝ) / tn n) / denom n) * ((C + Real.pi ^ 2 / 6) / c)) *
                  (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) + (4 + Real.log 4) * (1 / Real.log (n : ℝ))) := by
                field_simp [htn_ne, hc.ne', hdenpos.ne', hlogpos.ne']
            _ = (3 * (C + Real.pi ^ 2 / 6) / (Real.pi * c)) *
                  (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) + (4 + Real.log 4) * (1 / Real.log (n : ℝ))) := by
                rw [hratio]; ring

lemma log_a_lower_pointwise {n M : ℕ} {t C : ℝ}
    (ht0 : 0 < t) (hC2 : 2 ≤ C) (hM1 : 1 ≤ M) (hCM : C - 1 ≤ t * (M : ℝ))
    (hS_ok : G t + (M : ℝ) < (n : ℝ)) :
    t * (G t - 4 * Real.exp (-(C - 1) / 2) * L1 (t / 2) - (M : ℝ) / t - (M : ℝ) ^ 2) +
      (F t - 4 * Real.exp (-(C - 1) / 2) * L (t / 2)) -
      ((M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1 + Real.log 4) + (Real.pi ^ 2 / 6) / t) ≤
        Real.log (a n : ℝ) := by
  let k : ℕ → ℕ := fun m =>
    ⌊((2 * d (m + 1) - 1 : ℕ) : ℝ) * Real.exp (-t * (m + 1 : ℝ)) /
      (1 - Real.exp (-t * (m + 1 : ℝ)))⌋₊
  let S : ℕ := ∑ m ∈ Finset.range M, (m + 1) * k m
  have hd_pos : ∀ m : ℕ, 1 ≤ d (m + 1) := by
    intro m; unfold d
    exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.succ_ne_zero m⟩⟩
  have hk_bounds : ∀ m : ℕ,
      (2 * (d (m + 1) : ℝ)) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) -
        (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) - 1 ≤ (k m : ℝ) ∧
      (k m : ℝ) ≤
        (2 * (d (m + 1) : ℝ)) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) := by
    intro m
    set x : ℝ := Real.exp (-t * (m + 1 : ℝ))
    have hx0 : 0 < x := Real.exp_pos _
    have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have h1x : 0 < 1 - x := by linarith
    have hcast : ((2 * d (m + 1) - 1 : ℕ) : ℝ) = 2 * (d (m + 1) : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * d (m + 1) := by have := hd_pos m; omega
      rw [Nat.cast_sub h1]; push_cast; ring
    constructor
    · have hlt : ((2 * d (m + 1) - 1 : ℕ) : ℝ) * x / (1 - x) < (k m : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [hcast] at hlt
      have heq : (2 * (d (m + 1) : ℝ) - 1) * x / (1 - x) =
          (2 * (d (m + 1) : ℝ)) * (x / (1 - x)) - (x / (1 - x)) := by ring
      linarith
    · have hle : (k m : ℝ) ≤ ((2 * d (m + 1) - 1 : ℕ) : ℝ) * x / (1 - x) :=
        Nat.floor_le (by positivity)
      rw [hcast] at hle
      have heq : (2 * (d (m + 1) : ℝ) - 1) * x / (1 - x) =
          (2 * (d (m + 1) : ℝ)) * (x / (1 - x)) - (x / (1 - x)) := by ring
      have hx_nn : 0 ≤ x / (1 - x) := by positivity
      linarith
  have hsum_lin : ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
    calc ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ)
        ≤ ∑ _m ∈ Finset.range M, (M : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          exact_mod_cast Finset.mem_range.mp hm
      _ = (M : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  have hsum_x : ∑ m ∈ Finset.range M,
      ((m + 1 : ℕ) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤
      (M : ℝ) / t := by
    calc ∑ m ∈ Finset.range M,
          ((m + 1 : ℕ) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))))
        ≤ ∑ _m ∈ Finset.range M, (1 / t) := by
          apply Finset.sum_le_sum
          intro m _
          set u : ℝ := t * (m + 1 : ℝ)
          have hu : 0 < u := by positivity
          have hexp : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
          have hsub : 0 < Real.exp u - 1 := by linarith
          have heq : Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ))) =
              1 / (Real.exp u - 1) := by
            have hneg : -t * (m + 1 : ℝ) = -u := by simp only [u]; ring
            rw [hneg, Real.exp_neg]
            have hep : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
            field_simp [hep, hsub.ne']
          rw [heq]
          calc ((m + 1 : ℕ) : ℝ) * (1 / (Real.exp u - 1))
              ≤ ((m + 1 : ℕ) : ℝ) * (1 / u) :=
                mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hu hexp) (by positivity)
            _ = 1 / t := by
                simp only [u]; push_cast
                have hm : (m : ℝ) + 1 ≠ 0 := by positivity
                field_simp [ht0.ne', hm]
      _ = (M : ℝ) / t := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hS_upper : (S : ℝ) ≤ G t := by
    have h1 : (S : ℝ) ≤ ∑ m ∈ Finset.range M,
        ((m + 1 : ℝ) * (2 * (d (m + 1) : ℝ))) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) := by
      simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply Finset.sum_le_sum
      intro m _
      have h := (hk_bounds m).2
      have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left h hm
      linarith
    have hG_ge : ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * (2 * (d (m + 1) : ℝ))) *
        (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤ G t :=
      Summable.sum_le_tsum (Finset.range M) (fun m _ => by
        have hx1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
        have h1x : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
        positivity) (summable_G ht0)
    exact h1.trans hG_ge
  have hS_lt_n : S + M < n := by
    have hreal : (S : ℝ) + (M : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hreal
  have hS_lower : G t - 4 * Real.exp (-(C - 1) / 2) * L1 (t / 2) - (M : ℝ) / t - (M : ℝ) ^ 2 ≤
      (S : ℝ) := by
    have h1 : ∑ m ∈ Finset.range M,
        (((m + 1 : ℝ) * (2 * (d (m + 1) : ℝ))) *
          (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) -
          ((m + 1 : ℕ) : ℝ) * (Real.exp (-t * (m + 1 : ℝ)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) -
          ((m + 1 : ℕ) : ℝ)) ≤ (S : ℝ) := by
      simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply Finset.sum_le_sum
      intro m _
      have h := (hk_bounds m).1
      have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left h hm
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
    have htail := G_tail_le ht0 hC2 M hCM
    linarith
  have ha_ge : (∏ m ∈ Finset.range M, Nat.choose (k m + (2 * d (m + 1) - 1)) (k m)) ≤ a n :=
    prod_choose_le_a n M k hS_lt_n
  have hterm_ge : ∀ m ∈ Finset.range M,
      ((1 - Real.exp (-t * (m + 1 : ℝ))) ^ (2 * d (m + 1)))⁻¹ *
        Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        ((4 * ((d (m + 1) : ℝ) + 1)) / (1 - Real.exp (-t * (m + 1 : ℝ)))) ≤
      (Nat.choose (k m + (2 * d (m + 1) - 1)) (k m) : ℝ) := by
    intro m _
    set x : ℝ := Real.exp (-t * (m + 1 : ℝ))
    have hx0 : 0 < x := Real.exp_pos _
    have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have h1x : 0 < 1 - x := by linarith
    have hD : (2 * d (m + 1) - 1) + 1 = 2 * d (m + 1) := by have := hd_pos m; omega
    have hbm := neg_binom_mode_ineq (2 * d (m + 1) - 1) hx0 hx1
    rw [hD] at hbm
    have hcoef : 2 * ((2 * d (m + 1) : ℕ) : ℝ) + 4 = 4 * ((d (m + 1) : ℝ) + 1) := by
      push_cast; ring
    rw [hcoef] at hbm
    have hmul := mul_le_mul_of_nonneg_right hbm (Real.exp_pos (t * (m + 1 : ℝ) * (k m : ℝ))).le
    have hcancel : x ^ k m * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) = 1 := by
      simp only [x]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have h0 : (k m : ℝ) * (-t * (m + 1 : ℝ)) + t * (m + 1 : ℝ) * (k m : ℝ) = 0 := by ring
      rw [h0, Real.exp_zero]
    have hne : ((4 * ((d (m + 1) : ℝ) + 1)) / (1 - x)) *
        ((Nat.choose (k m + (2 * d (m + 1) - 1)) (k m) : ℝ) * x ^ k m) *
        Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) =
        ((4 * ((d (m + 1) : ℝ) + 1)) / (1 - x)) *
          (Nat.choose (k m + (2 * d (m + 1) - 1)) (k m) : ℝ) := by
      calc _ = ((4 * ((d (m + 1) : ℝ) + 1)) / (1 - x)) *
            (Nat.choose (k m + (2 * d (m + 1) - 1)) (k m) : ℝ) *
            (x ^ k m * Real.exp (t * (m + 1 : ℝ) * (k m : ℝ))) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [hne] at hmul
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hprod_pos : 0 < ∏ m ∈ Finset.range M,
      (((1 - Real.exp (-t * (m + 1 : ℝ))) ^ (2 * d (m + 1)))⁻¹ *
        Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        ((4 * ((d (m + 1) : ℝ) + 1)) / (1 - Real.exp (-t * (m + 1 : ℝ))))) := by
    apply Finset.prod_pos
    intro m _
    have hx1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have h1x : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
    positivity
  have hprod_ge : (∏ m ∈ Finset.range M,
      (((1 - Real.exp (-t * (m + 1 : ℝ))) ^ (2 * d (m + 1)))⁻¹ *
        Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        ((4 * ((d (m + 1) : ℝ) + 1)) / (1 - Real.exp (-t * (m + 1 : ℝ)))))) ≤ (a n : ℝ) := by
    have h1 := Finset.prod_le_prod (fun m _ => by
      have hx1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have h1x : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
      positivity) hterm_ge
    have h2 : (∏ m ∈ Finset.range M, (Nat.choose (k m + (2 * d (m + 1) - 1)) (k m) : ℝ)) ≤ (a n : ℝ) := by
      exact_mod_cast ha_ge
    exact h1.trans h2
  have hlog_ge := Real.log_le_log hprod_pos hprod_ge
  rw [Real.log_prod (fun m _ => by
    have hx1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have h1x : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
    positivity)] at hlog_ge
  have hlog_expand : (∑ m ∈ Finset.range M,
      Real.log (((1 - Real.exp (-t * (m + 1 : ℝ))) ^ (2 * d (m + 1)))⁻¹ *
        Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
        ((4 * ((d (m + 1) : ℝ) + 1)) / (1 - Real.exp (-t * (m + 1 : ℝ)))))) =
      t * (S : ℝ) +
      (∑ m ∈ Finset.range M,
        (2 * (d (m + 1) : ℝ)) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))) -
      ((M : ℝ) * Real.log 4 +
        (∑ m ∈ Finset.range M, Real.log ((d (m + 1) : ℝ) + 1)) +
        (∑ m ∈ Finset.range M, (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))))) := by
    have hterm : ∀ m ∈ Finset.range M,
        Real.log (((1 - Real.exp (-t * (m + 1 : ℝ))) ^ (2 * d (m + 1)))⁻¹ *
          Real.exp (t * (m + 1 : ℝ) * (k m : ℝ)) /
          ((4 * ((d (m + 1) : ℝ) + 1)) / (1 - Real.exp (-t * (m + 1 : ℝ))))) =
        t * (((m + 1 : ℕ) : ℝ) * (k m : ℝ)) +
          (2 * (d (m + 1) : ℝ)) * (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ)))) -
          (Real.log 4 + Real.log ((d (m + 1) : ℝ) + 1) +
            (-Real.log (1 - Real.exp (-t * (m + 1 : ℝ))))) := by
      intro m _
      have hx1 : Real.exp (-t * (m + 1 : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have h1x : 0 < 1 - Real.exp (-t * (m + 1 : ℝ)) := by linarith
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_inv, Real.log_pow, Real.log_exp,
        Real.log_div (by positivity) h1x.ne',
        Real.log_mul (by norm_num) (by positivity)]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 2
    simp [S, Nat.cast_sum, Nat.cast_mul]
  rw [hlog_expand] at hlog_ge
  have hF_tail := F_tail_le ht0 hC2 M hCM
  have hdiv_log := sum_log_divisors_le M hM1
  have hneg_log := sum_neg_log_one_sub_exp_le ht0 M
  have htS : t * (G t - 4 * Real.exp (-(C - 1) / 2) * L1 (t / 2) - (M : ℝ) / t - (M : ℝ) ^ 2) ≤
      t * (S : ℝ) :=
    mul_le_mul_of_nonneg_left hS_lower ht0.le
  linarith

lemma eventually_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.pi - ε < Real.log (a n : ℝ) / denom n := by
  let η : ℝ := min (1 / 4) (ε / (4 * Real.pi))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hηε : η ≤ ε / (4 * Real.pi) := min_le_right _ _
  let c : ℝ := 1 + η
  have hc0 : 0 < c := by simp only [c]; linarith
  have hc1 : 1 < c := by simp only [c]; linarith
  let C : ℝ := 1 + 2 * Real.log (200 / min ε 1) + 4
  have hC2 : 2 ≤ C := by
    have hmin : 0 < min ε 1 := lt_min hε one_pos
    have h1 : 1 ≤ 200 / min ε 1 := by rw [one_le_div hmin]; linarith [min_le_right ε 1]
    have h2 : 0 ≤ Real.log (200 / min ε 1) := Real.log_nonneg h1
    simp only [C]; linarith
  have hC_exp : Real.exp (-(C - 1) / 2) ≤ min ε 1 / 200 := by
    have hmin : 0 < min ε 1 := lt_min hε one_pos
    have harg : -(C - 1) / 2 = -Real.log (200 / min ε 1) - 2 := by simp only [C]; ring
    rw [harg, Real.exp_sub, Real.exp_neg, Real.exp_log (by positivity)]
    have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have h1 : (200 / min ε 1)⁻¹ = min ε 1 / 200 := by field_simp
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
    have hexp_le : Real.exp (-(C - 1) / 2) * (36 / (Real.pi * c)) ≤ 12 * (ε / 200) := by
      have h2 : Real.exp (-(C - 1) / 2) ≤ ε / 200 :=
        hC_exp.trans (div_le_div_of_nonneg_right (min_le_left ε 1) (by norm_num))
      calc Real.exp (-(C - 1) / 2) * (36 / (Real.pi * c))
          ≤ (ε / 200) * 12 := mul_le_mul h2 hcoef_le (by positivity) (by positivity)
        _ = 12 * (ε / 200) := by ring
    simp only [L_main]
    have hrew : 4 * Real.exp (-(C - 1) / 2) * (c * (Real.pi / 2) * (12 / (Real.pi ^ 2 * c ^ 2)) +
        3 / (Real.pi * c)) = Real.exp (-(C - 1) / 2) * (36 / (Real.pi * c)) := by
      rw [← hcoef]; ring
    rw [hrew]
    linarith
  have hS_upper_lim : Tendsto (fun n : ℕ =>
      G (c * tn n) / (n : ℝ) +
        ((⌊C / (c * tn n)⌋₊ : ℝ) / (c * tn n) + (⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 +
          (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ))
      atTop (nhds (1 / c ^ 2)) := by
    simpa using (tendsto_G_div_n hc0).add (tendsto_M_err_div_n hc0 hC2)
  have hS_lt1 : 1 / c ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hmain_lim : Tendsto (fun n : ℕ =>
      c * (Real.pi / 2) *
        (G (c * tn n) / (n : ℝ) - 4 * Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
          ((⌊C / (c * tn n)⌋₊ : ℝ) / (c * tn n) + (⌊C / (c * tn n)⌋₊ : ℝ) ^ 2 +
            (⌊C / (c * tn n)⌋₊ : ℝ)) / (n : ℝ)) +
      (F (c * tn n) / denom n -
        4 * Real.exp (-(C - 1) / 2) * (L (c * tn n / 2) / denom n)) -
      ((⌊C / (c * tn n)⌋₊ : ℝ) *
        (Real.log (Real.log (⌊C / (c * tn n)⌋₊ : ℝ) + 2) + 1 + Real.log 4) +
        (Real.pi ^ 2 / 6) / (c * tn n)) / denom n)
      atTop (nhds L_main) := by
    have h1 := (((tendsto_G_div_n hc0).sub
      ((tendsto_L1_half_div_n hc0).const_mul (4 * Real.exp (-(C - 1) / 2)))).sub
      (tendsto_M_err_div_n hc0 hC2)).const_mul (c * (Real.pi / 2))
    have h2 := (tendsto_F_c_div_denom hc0).sub
      ((tendsto_L_half_div_denom hc0).const_mul (4 * Real.exp (-(C - 1) / 2)))
    have h3 := (h1.add h2).sub (tendsto_err_div_denom hc0 hC2)
    have hval : c * (Real.pi / 2) *
        (1 / c ^ 2 - 4 * Real.exp (-(C - 1) / 2) * (12 / (Real.pi ^ 2 * c ^ 2)) - 0) +
        (Real.pi / (2 * c) - 4 * Real.exp (-(C - 1) / 2) * (3 / (Real.pi * c))) - 0 = L_main := by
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
  have hS_ok : G (c * tn n) + (M : ℝ) < (n : ℝ) := by
    have h := mul_lt_mul_of_pos_right hS_bound hn0
    rw [add_mul, div_mul_cancel₀ _ hn0.ne', div_mul_cancel₀ _ hn0.ne', one_mul] at h
    have hnn : 0 ≤ (M : ℝ) / (c * tn n) + (M : ℝ) ^ 2 := by positivity
    linarith
  have hpt := log_a_lower_pointwise ht0 hC2 hM1 hCM hS_ok
  have hdenpos : 0 < denom n := Real.sqrt_pos.mpr (by positivity)
  have hdiv := div_le_div_of_nonneg_right hpt hdenpos.le
  have hct_den : (c * tn n) * (n : ℝ) / denom n = c * (Real.pi / 2) := by
    rw [mul_assoc, mul_div_assoc, tn_mul_n_div_denom hn2]
  have hfirst : c * (Real.pi / 2) *
      (G (c * tn n) / (n : ℝ) - 4 * Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
        ((M : ℝ) / (c * tn n) + (M : ℝ) ^ 2 + (M : ℝ)) / (n : ℝ)) ≤
      (c * tn n) * (G (c * tn n) - 4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) -
        (M : ℝ) / (c * tn n) - (M : ℝ) ^ 2) / denom n := by
    have h1 : G (c * tn n) / (n : ℝ) - 4 * Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
        ((M : ℝ) / (c * tn n) + (M : ℝ) ^ 2 + (M : ℝ)) / (n : ℝ) ≤
        (G (c * tn n) - 4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) -
          (M : ℝ) / (c * tn n) - (M : ℝ) ^ 2) / (n : ℝ) := by
      have hMnn : 0 ≤ (M : ℝ) / (n : ℝ) := by positivity
      have hsub : (G (c * tn n) - 4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) -
            (M : ℝ) / (c * tn n) - (M : ℝ) ^ 2) / (n : ℝ) =
          G (c * tn n) / (n : ℝ) - 4 * Real.exp (-(C - 1) / 2) * (L1 (c * tn n / 2) / (n : ℝ)) -
            ((M : ℝ) / (c * tn n) + (M : ℝ) ^ 2) / (n : ℝ) := by ring
      have hadd : ((M : ℝ) / (c * tn n) + (M : ℝ) ^ 2 + (M : ℝ)) / (n : ℝ) =
          ((M : ℝ) / (c * tn n) + (M : ℝ) ^ 2) / (n : ℝ) + (M : ℝ) / (n : ℝ) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c * (Real.pi / 2) by positivity)
    have h3 : c * (Real.pi / 2) *
        ((G (c * tn n) - 4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) -
          (M : ℝ) / (c * tn n) - (M : ℝ) ^ 2) / (n : ℝ)) =
        (c * tn n) * (G (c * tn n) - 4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) -
          (M : ℝ) / (c * tn n) - (M : ℝ) ^ 2) / denom n := by
      rw [← hct_den]
      field_simp [hn0.ne', hdenpos.ne']
    linarith
  have hsplit : ((c * tn n) * (G (c * tn n) - 4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) -
        (M : ℝ) / (c * tn n) - (M : ℝ) ^ 2) +
      (F (c * tn n) - 4 * Real.exp (-(C - 1) / 2) * L (c * tn n / 2)) -
      ((M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1 + Real.log 4) +
        (Real.pi ^ 2 / 6) / (c * tn n))) / denom n =
      (c * tn n) * (G (c * tn n) - 4 * Real.exp (-(C - 1) / 2) * L1 (c * tn n / 2) -
        (M : ℝ) / (c * tn n) - (M : ℝ) ^ 2) / denom n +
      (F (c * tn n) / denom n -
        4 * Real.exp (-(C - 1) / 2) * (L (c * tn n / 2) / denom n)) -
      ((M : ℝ) * (Real.log (Real.log (M : ℝ) + 2) + 1 + Real.log 4) +
        (Real.pi ^ 2 / 6) / (c * tn n)) / denom n := by ring
  linarith

lemma tendsto_log_a_div_denom :
    Tendsto (fun n : ℕ => Real.log (a n : ℝ) / denom n) atTop (nhds Real.pi) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_upper ε hε, eventually_lower ε hε] with n hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.S_oeis_a320236.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a320236.main := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h := OMA.S_oeis_a320236.Proof.tendsto_log_a_div_denom.div_const Real.pi
    rw [div_self Real.pi_pos.ne'] at h
    refine h.congr fun n => ?_
    unfold OMA.S_oeis_a320236.Proof.denom
    simp only [Pi.div_apply]
    ring
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    exact (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne'
