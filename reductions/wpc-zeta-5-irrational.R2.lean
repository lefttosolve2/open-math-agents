import OMAStatements.S_wpc_zeta_5_irrational

/-!
# ζ(5) is irrational, reduced to four lemmas of A. Fauzan's proof

Credit: @t1c1

Mathematics: A. Fauzan, "ζ(5) is irrational" (Zenodo, 17 September 2026). The Lean statements follow
Moritz Firsching's Apache-2.0 formalization (mo271/Zeta5) of that proof.

The proof attaches to `K = 40 n` the polynomial `F_K = S_K · det G_K(X)` of degree `h = 37 n`, where `G_K` is
the `h × h` Hankel matrix of a `ℚ`-linear moment functional `μ_X` built from Bernoulli numbers and the values
`H_j^{(5)}` (Section 2.1). The hypotheses write `F_K` out in Mathlib terms.

* `H1` is the prime number theorem `θ(x) ~ x`.
* `H2` is Lemma 6.1, the explicit potential inequality `2 U_ρ(t) - V(t) ≤ M₀ = -1329/200` for `t > 0`, where
  `U_ρ` is the logarithmic potential of a sum of sixteen arcsine measures (Table 1) and `V` is the external
  field (6.1).
* `H3` is (2.9) with Proposition 6.3, from Lemma 6.1: `deg F_K = 37 n`, `0 < F_K(ζ(5))` and
  `log F_K(ζ(5)) ≤ U K² + 27 K log K + 200 K` with `U = -2733991/2000000`.
* `H4` is Propositions 5.1 and 5.2, from the prime number theorem: positive rationals `m_K` with
  `m_K F_K ∈ ℤ[X]` for all large `n` and `log m_K ≤ (1.36 + ε) K²` eventually.

`main` proves the target from these: since `1.36 + U < 0`, `m_K F_K` is eventually an integer polynomial
of degree `37 n` with `0 < m_K F_K(ζ(5)) < exp(-c n²)`, which is incompatible with `ζ(5)` rational.
-/

open Polynomial Filter Finset Real Topology

namespace OMA.R_wpc_zeta_5_irrational_R2

/-- The prime number theorem: `θ(x) ~ x`. -/
def H1 : Prop :=
  Asymptotics.IsEquivalent atTop Chebyshev.theta id

/-- Lemma 6.1 of the paper: `2 U_ρ(t) - V(t) ≤ M₀` for all `t > 0`. -/
def H2 : Prop :=
  ∀ t : ℝ, 0 < t → 2 * ∑ j : Fin 16,
    (let a : ℝ := ![3906748086,2312248264,1402286665,881725356,578197906,396324613,283911191,212206188,165097686,133347132,111522114,96349355,85815639,78667711,74129565,71741310] j / 10 ^ 12
     let b : ℝ := ![8992695531,15340997855,25730180724,41909578246,65851089563,99481037884,144325727458,201105762729,269345996903,347089554156,430806704415,515561896511,595448778546,664241383483,716160577112,746637295669] j / 10 ^ 12
     ![10515596180,29471737793,42934365099,58204231966,69037621310,78873099189,84856120711,88396082127,88303382125,85472321255,78899184238,70353471918,58838976615,44421321106,30462865791,5959622577] j / 10 ^ 12 *
      if a ≤ t ∧ t ≤ b then log ((b - a) / 4) else log ((|t - (a + b) / 2| + √((t - a) * (t - b))) / 2)) -
    (2 * π * √t + (∫ u in (0 : ℝ)..1, log (t + u ^ 2)) - 6 * ∫ u in (0 : ℝ)..3 / 40, log (t + u ^ 2)) ≤ -1329 / 200

/-- (2.9) and Proposition 6.3, given Lemma 6.1. -/
def H3 : Prop :=
  (∀ t : ℝ, 0 < t → 2 * ∑ j : Fin 16,
    (let a : ℝ := ![3906748086,2312248264,1402286665,881725356,578197906,396324613,283911191,212206188,165097686,133347132,111522114,96349355,85815639,78667711,74129565,71741310] j / 10 ^ 12
     let b : ℝ := ![8992695531,15340997855,25730180724,41909578246,65851089563,99481037884,144325727458,201105762729,269345996903,347089554156,430806704415,515561896511,595448778546,664241383483,716160577112,746637295669] j / 10 ^ 12
     ![10515596180,29471737793,42934365099,58204231966,69037621310,78873099189,84856120711,88396082127,88303382125,85472321255,78899184238,70353471918,58838976615,44421321106,30462865791,5959622577] j / 10 ^ 12 *
      if a ≤ t ∧ t ≤ b then log ((b - a) / 4) else log ((|t - (a + b) / 2| + √((t - a) * (t - b))) / 2)) -
    (2 * π * √t + (∫ u in (0 : ℝ)..1, log (t + u ^ 2)) - 6 * ∫ u in (0 : ℝ)..3 / 40, log (t + u ^ 2)) ≤ -1329 / 200) →
  ∀ n : ℕ, 0 < n →
  let D : ℕ → ℚ[X] := fun m => ∏ j ∈ Icc 1 m, (X + C ((j : ℚ) ^ 2))
  let μ : ℚ[X] → ℚ[X] := fun P => C ((P /ₘ D (40 * n)).sum fun e c =>
      c * ((-1) ^ e * _root_.bernoulli (2 * e + 2) * ((2 * e + 3) * (2 * e + 4) * (2 * e + 5)) / 24)) +
    ∑ j ∈ Icc 1 (40 * n), C (P.eval (-(j : ℚ) ^ 2) / (derivative (D (40 * n))).eval (-(j : ℚ) ^ 2)) *
      (C ((j : ℚ) ^ 4) * (X - C (∑ v ∈ Icc 1 j, 1 / (v : ℚ) ^ 5)) - C (1 / 4) + C (1 / (2 * (j : ℚ))))
  let F : ℚ[X] := C (((40 * n).factorial : ℚ) ^ (2 * (37 * n)) * 4 ^ (37 * n - 1) /
      (((3 * n).factorial : ℚ) ^ (12 * (37 * n)) * ∏ i ∈ Icc 1 (37 * n - 1), ((2 * i).factorial : ℚ) ^ 2)) *
    (Matrix.of fun i j : Fin (37 * n) => μ (D (3 * n) ^ 6 * X ^ ((i : ℕ) + (j : ℕ)))).det
  F.natDegree = 37 * n ∧ 0 < aeval (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 5) F ∧
    log (aeval (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 5) F) ≤
      -2733991 / 2000000 * (40 * n : ℝ) ^ 2 + 27 * (40 * n : ℝ) * log (40 * n : ℝ) + 200 * (40 * n : ℝ)

/-- Propositions 5.1 and 5.2, given the prime number theorem. -/
def H4 : Prop :=
  Asymptotics.IsEquivalent atTop Chebyshev.theta id →
  ∃ m : ℕ → ℚ, (∀ n, 0 < m n) ∧
  (∀ᶠ n in atTop,
  let D : ℕ → ℚ[X] := fun m => ∏ j ∈ Icc 1 m, (X + C ((j : ℚ) ^ 2))
  let μ : ℚ[X] → ℚ[X] := fun P => C ((P /ₘ D (40 * n)).sum fun e c =>
      c * ((-1) ^ e * _root_.bernoulli (2 * e + 2) * ((2 * e + 3) * (2 * e + 4) * (2 * e + 5)) / 24)) +
    ∑ j ∈ Icc 1 (40 * n), C (P.eval (-(j : ℚ) ^ 2) / (derivative (D (40 * n))).eval (-(j : ℚ) ^ 2)) *
      (C ((j : ℚ) ^ 4) * (X - C (∑ v ∈ Icc 1 j, 1 / (v : ℚ) ^ 5)) - C (1 / 4) + C (1 / (2 * (j : ℚ))))
  let F : ℚ[X] := C (((40 * n).factorial : ℚ) ^ (2 * (37 * n)) * 4 ^ (37 * n - 1) /
      (((3 * n).factorial : ℚ) ^ (12 * (37 * n)) * ∏ i ∈ Icc 1 (37 * n - 1), ((2 * i).factorial : ℚ) ^ 2)) *
    (Matrix.of fun i j : Fin (37 * n) => μ (D (3 * n) ^ 6 * X ^ ((i : ℕ) + (j : ℕ)))).det
  ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = C (m n) * F) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, log (m n) ≤ (136 / 100 + ε) * (40 * n : ℝ) ^ 2

/-- Clearing denominators: for `p : ℤ[X]` of degree at most `d`, `b ^ d * p(a / b)` is an integer. -/
lemma pow_mul_aeval_div_eq_intCast (p : ℤ[X]) {d : ℕ} (hd : p.natDegree ≤ d) (a b : ℤ)
    (hb : b ≠ 0) :
    (b : ℝ) ^ d * aeval ((a : ℝ) / b) p =
      ((∑ k ∈ Finset.range (d + 1), p.coeff k * a ^ k * b ^ (d - k) : ℤ) : ℝ) := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hlt : (p.map (algebraMap ℤ ℝ)).natDegree < d + 1 :=
    lt_of_le_of_lt natDegree_map_le (by omega)
  rw [aeval_def, eval₂_eq_eval_map, eval_eq_sum_range' hlt, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hpow : (b : ℝ) ^ d = (b : ℝ) ^ (d - k) * (b : ℝ) ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [coeff_map, hpow, div_pow]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp

/-- Irrationality criterion: if `b ^ (d n) * ε n → 0` for every positive integer `b`, and for all large `n`
some integer polynomial `Q` of degree at most `d n` has `0 < Q(ξ) ≤ ε n`, then `ξ` is irrational. -/
lemma irrational_of_eventually_exists_int_poly (ξ : ℝ) (d : ℕ → ℕ) (ε : ℕ → ℝ)
    (hε : ∀ b : ℕ, 0 < b → Tendsto (fun n => (b : ℝ) ^ d n * ε n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ Q : ℤ[X], Q.natDegree ≤ d n ∧ 0 < aeval ξ Q ∧ aeval ξ Q ≤ ε n) :
    Irrational ξ := by
  rintro ⟨q, hq⟩
  have hξ : ξ = ((q.num : ℤ) : ℝ) / ((q.den : ℤ) : ℝ) := by
    rw [← hq, Rat.cast_def, Int.cast_natCast]
  have hb0 : 0 < q.den := q.den_pos
  have hbR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hb0
  have hsmall : ∀ᶠ n in atTop, (q.den : ℝ) ^ d n * ε n < 1 :=
    (hε q.den hb0).eventually (gt_mem_nhds one_pos)
  obtain ⟨n, ⟨Q, hdeg, hpos, hle⟩, hlt⟩ := (h.and hsmall).exists
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = (q.den : ℝ) ^ d n * aeval ξ Q := by
    refine ⟨∑ k ∈ Finset.range (d n + 1), Q.coeff k * q.num ^ k * (q.den : ℤ) ^ (d n - k), ?_⟩
    have key := pow_mul_aeval_div_eq_intCast Q hdeg q.num (q.den : ℤ) (by exact_mod_cast hb0.ne')
    rw [hξ, ← key]
    simp only [Int.cast_natCast]
  have hm_pos : (0 : ℝ) < m := by
    rw [hm]; exact mul_pos (pow_pos hbR _) hpos
  have hm_ge : (1 : ℝ) ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hm_pos
    exact_mod_cast this
  have hm_lt : (m : ℝ) < 1 := by
    rw [hm]
    calc (q.den : ℝ) ^ d n * aeval ξ Q ≤ (q.den : ℝ) ^ d n * ε n :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hbR.le _)
      _ < 1 := hlt
  linarith

/-- `b ^ (37 n) * exp (-c n²) → 0` for every `c > 0`. -/
lemma tendsto_pow_mul_exp_neg_sq_of_pos {c : ℝ} (hc : 0 < c) (b : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (b : ℝ) ^ (37 * n) * Real.exp (-c * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hrw : ∀ n : ℕ, (b : ℝ) ^ (37 * n) * Real.exp (-c * (n : ℝ) ^ 2) =
      Real.exp ((37 * n) * Real.log b - c * (n : ℝ) ^ 2) := by
    intro n
    have hbpow : (0 : ℝ) < (b : ℝ) ^ (37 * n) := pow_pos hbR _
    rw [← Real.exp_log hbpow, ← Real.exp_add, Real.log_pow]
    congr 1; push_cast; ring
  simp_rw [hrw]
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => (Real.exp_pos _).le) ?_ hexp
  filter_upwards [eventually_ge_atTop (⌈(37 * Real.log b + 1) / c⌉₊)] with n hn
  apply Real.exp_le_exp.mpr
  have hn' : (37 * Real.log b + 1) / c ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hn'' : 37 * Real.log b + 1 ≤ c * n := by
    rw [div_le_iff₀ hc] at hn'; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left hn'' hn0]

/-- For every `δ > 0`, eventually `27 K log K + 200 K < δ K²` with `K = 40 n`. -/
lemma eventually_lower_order (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 27 * (40 * n : ℝ) * Real.log (40 * n : ℝ) + 200 * (40 * n : ℝ) <
      δ * (40 * n : ℝ) ^ 2 := by
  have hK : Tendsto (fun n : ℕ => (40 * n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 40)
  have h1 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ δ / 108 * ‖x‖ :=
    Real.isLittleO_log_id_atTop.def (by positivity)
  have h2 : ∀ᶠ x : ℝ in atTop, 200 < δ / 4 * x := by
    have := (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < δ / 4)).eventually_gt_atTop 200
    simpa using this
  have h3 : ∀ᶠ x : ℝ in atTop, (0 : ℝ) < x := eventually_gt_atTop 0
  filter_upwards [hK.eventually h1, hK.eventually h2, hK.eventually h3] with n h1 h2 h3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h3] at h1
  have h4 : Real.log (40 * n : ℝ) ≤ δ / 108 * (40 * n : ℝ) := le_trans (le_abs_self _) h1
  nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 27 * (40 * n : ℝ))]

/-- The argument of Section 7 for any family `F n` with the properties of `H3` and `H4` at a real `ξ`. -/
lemma irrational_of_estimates (ξ : ℝ) (F : ℕ → ℚ[X])
    (hreal : ∀ n : ℕ, 0 < n → (F n).natDegree = 37 * n ∧ 0 < aeval ξ (F n) ∧
      Real.log (aeval ξ (F n)) ≤
        -2733991 / 2000000 * (40 * n : ℝ) ^ 2 + 27 * (40 * n : ℝ) * Real.log (40 * n : ℝ) + 200 * (40 * n : ℝ))
    (hnorm : ∃ m : ℕ → ℚ, (∀ n, 0 < m n) ∧
      (∀ᶠ n in atTop, ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = C (m n) * F n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Real.log (m n) ≤ (136 / 100 + ε) * (40 * n : ℝ) ^ 2) :
    Irrational ξ := by
  obtain ⟨m, hm_pos, hm_int, hm_log⟩ := hnorm
  have hδ : (0 : ℝ) < 13991 / 2000000 := by norm_num
  refine irrational_of_eventually_exists_int_poly ξ (fun n => 37 * n)
    (fun n => Real.exp (-(800 * (13991 / 2000000)) * (n : ℝ) ^ 2))
    (tendsto_pow_mul_exp_neg_sq_of_pos (by positivity)) ?_
  filter_upwards [hm_int, hm_log (13991 / 2000000 / 4) (by positivity),
    eventually_lower_order (13991 / 2000000 / 4) (by positivity), eventually_gt_atTop 0]
    with n ⟨Q, hQ⟩ hlog hlow hn
  obtain ⟨hdeg, hFpos, hFlog⟩ := hreal n hn
  have hc : (0 : ℝ) < m n := by exact_mod_cast hm_pos n
  have hQeval : aeval ξ Q = (m n : ℝ) * aeval ξ (F n) := by
    rw [← aeval_map_algebraMap ℚ ξ Q]
    simp only [algebraMap_int_eq, hQ, map_mul, aeval_C]
    rfl
  refine ⟨Q, ?_, ?_, ?_⟩
  · have h1 : (Q.map (Int.castRingHom ℚ)).natDegree = Q.natDegree :=
      natDegree_map_eq_of_injective (Int.cast_injective) Q
    rw [← h1, hQ, natDegree_C_mul (by exact_mod_cast (hm_pos n).ne'), hdeg]
  · rw [hQeval]; exact mul_pos hc hFpos
  · rw [hQeval]
    refine le_of_lt ?_
    rw [← Real.log_lt_iff_lt_exp (mul_pos hc hFpos), Real.log_mul hc.ne' hFpos.ne']
    have hK2 : (40 * n : ℝ) ^ 2 = 1600 * (n : ℝ) ^ 2 := by ring
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [hK2] at hlog hFlog hlow
    nlinarith

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wpc_zeta_5_irrational.main := by
  intro h1 h2 h3 h4
  exact irrational_of_estimates _ _ (h3 h2) (h4 h1)

end OMA.R_wpc_zeta_5_irrational_R2
