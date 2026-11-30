import OMAStatements.S_mo_364731

/-!
# Proof of `mo-364731`: Positive definiteness of the reciprocal `j`-invariant of Frey curves

For `a, b > 0`, set `L(a, b) = a b / (a + b)² ∈ (0, 1/4]`.
1. Algebraic identity:
     `invJ a b = (1 / 256) * L(a, b)² / (1 - L(a, b))³`.
2. Convergent power series (valid for `|x| < 1`):
     `x² / (1 - x)³ = ∑' k : ℕ, (((k + 1) * (k + 2) : ℕ) / 2 : ℝ) * x ^ (k + 2)`.
3. For every `m ≥ 1`, the kernel `L(a, b)^m = a^m b^m / (a + b)^{2m}` is positive semidefinite:
   for `u > 0`, integrating `t^{2m-1} e^{-u t}` over `[0, R]` and letting `R → ∞` gives
   `(2m - 1)! / u^{2m}`, so
     `(2m - 1)! * ∑_i ∑_j c_i c_j L(a_i, a_j)^m`
       `= lim_{R → ∞} ∫ t in 0..R, t^{2m - 1} (∑_i c_i a_i^m e^{-a_i t})² ≥ 0`.
4. Summing over `k : ℕ` with positive weights `((k + 1)(k + 2) / 2) / 256` proves
   `0 ≤ ∑_i ∑_j c_i c_j invJ (a_i) (a_j)`.
-/

namespace OMA.Mo364731Proof

open Filter Topology

private noncomputable def kernelL (a b : ℝ) : ℝ :=
  a * b / (a + b) ^ 2

private lemma kernelL_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < kernelL a b := by
  unfold kernelL
  positivity

private lemma kernelL_le_quarter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    kernelL a b ≤ 1 / 4 := by
  unfold kernelL
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (a - b)]

private lemma invJ_eq_series_closed {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    OMA.S_mo_364731.invJ a b =
      (1 / 256 : ℝ) * (kernelL (a : ℝ) (b : ℝ) ^ 2 / (1 - kernelL (a : ℝ) (b : ℝ)) ^ 3) := by
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hab : (a : ℝ) + (b : ℝ) ≠ 0 := by linarith
  have hden : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 ≠ 0 := by positivity
  have h1sub : 1 - kernelL (a : ℝ) (b : ℝ) =
      ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) / ((a : ℝ) + (b : ℝ)) ^ 2 := by
    unfold kernelL
    field_simp
    ring
  unfold OMA.S_mo_364731.invJ kernelL at *
  rw [h1sub]
  field_simp
  ring

private lemma summable_binom_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ => (((k + 1) * (k + 2) : ℝ) / 2) * x ^ (k + 2)) := by
  have h1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * x ^ k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (k := 1)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
    have h0 := summable_geometric_of_lt_one hx0 hx1
    simpa [add_mul, pow_one] using h.add h0
  have h2 : Summable (fun k : ℕ => ((k : ℝ) ^ 2) * x ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one (k := 2)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
  have h0 := summable_geometric_of_lt_one hx0 hx1
  have hcomb : Summable (fun k : ℕ => ((((k : ℝ) ^ 2 + 3 * (k : ℝ) + 2) / 2) * x ^ 2) * x ^ k) := by
    have hlin : Summable (fun k : ℕ => (k : ℝ) * x ^ k) := by
      simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (k := 1)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
    have hsum := ((h2.add (hlin.mul_left 3)).add (h0.mul_left 2)).mul_left ((1 / 2 : ℝ) * x ^ 2)
    refine hsum.congr fun k => ?_
    ring
  refine hcomb.congr fun k => ?_
  rw [pow_add]
  ring

private lemma tsum_lin_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑' k : ℕ, ((k : ℝ) + 1) * x ^ k) = 1 / (1 - x) ^ 2 := by
  have h0 := summable_geometric_of_lt_one hx0 hx1
  have hlin : Summable (fun k : ℕ => ((k : ℝ) + 1) * x ^ k) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) * x ^ k) := by
      simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (k := 1)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
    simpa [add_mul] using h1.add h0
  have hshift : (∑' k : ℕ, ((k : ℝ) + 1) * x ^ k) - x * (∑' k : ℕ, ((k : ℝ) + 1) * x ^ k) =
      ∑' k : ℕ, x ^ k := by
    have h1 := hlin.tsum_eq_zero_add
    rw [← tsum_mul_left]
    have h2 : (∑' k : ℕ, x * (((k : ℝ) + 1) * x ^ k)) =
        ∑' k : ℕ, ((k : ℝ) + 1) * x ^ (k + 1) := by
      refine tsum_congr fun k => ?_; rw [pow_succ]; ring
    rw [h2, h1]
    have hlin_s : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hlin
    have hlin_s2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * x ^ (k + 1)) := by
      refine (hlin.mul_left x).congr fun k => ?_; rw [pow_succ]; ring
    have hsub : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1)) -
        (∑' k : ℕ, ((k : ℝ) + 1) * x ^ (k + 1)) = ∑' k : ℕ, x ^ (k + 1) := by
      rw [← hlin_s.tsum_sub hlin_s2]
      refine tsum_congr fun k => ?_; push_cast; ring
    have h0' := h0.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_add, pow_zero, one_mul] at h1 ⊢
    simp only [pow_zero] at h0'
    linarith
  have hgeom : (∑' k : ℕ, x ^ k) = (1 - x)⁻¹ := tsum_geometric_of_lt_one hx0 hx1
  have hne : 1 - x ≠ 0 := by linarith
  have hmul : (1 - x) * (∑' k : ℕ, ((k : ℝ) + 1) * x ^ k) = (1 - x)⁻¹ := by
    linarith
  field_simp [hne] at hmul ⊢
  nlinarith

private lemma tsum_binom_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑' k : ℕ, (((k + 1) * (k + 2) : ℝ) / 2) * x ^ (k + 2)) = x ^ 2 / (1 - x) ^ 3 := by
  have h0 := summable_geometric_of_lt_one hx0 hx1
  have hlin : Summable (fun k : ℕ => ((k : ℝ) + 1) * x ^ k) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) * x ^ k) := by
      simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (k := 1)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
    simpa [add_mul] using h1.add h0
  have hquad : Summable (fun k : ℕ => (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * x ^ k) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) * x ^ k) := by
      simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (k := 1)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
    have h2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * x ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one (k := 2)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
    refine (((h2.add (h1.mul_left 3)).add (h0.mul_left 2)).mul_left (1 / 2 : ℝ)).congr fun k => ?_
    ring
  have hquad_val : (∑' k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * x ^ k) = 1 / (1 - x) ^ 3 := by
    have hshift :
        (∑' k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * x ^ k) -
        x * (∑' k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * x ^ k) =
        ∑' k : ℕ, ((k : ℝ) + 1) * x ^ k := by
      have h1 := hquad.tsum_eq_zero_add
      rw [← tsum_mul_left]
      have h2 : (∑' k : ℕ, x * ((((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * x ^ k)) =
          ∑' k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * x ^ (k + 1) := by
        refine tsum_congr fun k => ?_; rw [pow_succ]; ring
      rw [h2, h1]
      have hs1 : Summable (fun k : ℕ =>
          ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 2) / 2) * x ^ (k + 1)) :=
        (summable_nat_add_iff 1).mpr hquad
      have hs2 : Summable (fun k : ℕ => (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * x ^ (k + 1)) := by
        refine (hquad.mul_left x).congr fun k => ?_; rw [pow_succ]; ring
      have hsub :
          (∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 2) / 2) * x ^ (k + 1)) -
          (∑' k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * x ^ (k + 1)) =
          ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1) := by
        rw [← hs1.tsum_sub hs2]
        refine tsum_congr fun k => ?_; push_cast; ring
      have hlin' := hlin.tsum_eq_zero_add
      simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, mul_one] at h1 hlin' ⊢
      norm_num at h1 hsub hlin' ⊢
      linarith
    rw [tsum_lin_pow hx0 hx1] at hshift
    have hne : 1 - x ≠ 0 := by linarith
    have hmul : (1 - x) * (∑' k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * x ^ k) =
        1 / (1 - x) ^ 2 := by
      linarith
    field_simp [hne] at hmul ⊢
    nlinarith
  have hfac : (∑' k : ℕ, (((k + 1) * (k + 2) : ℝ) / 2) * x ^ (k + 2)) =
      x ^ 2 * ∑' k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * x ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_add]
    ring
  rw [hfac, hquad_val]
  ring

private noncomputable def laplaceAntideriv (m : ℕ) (u t : ℝ) : ℝ :=
  -(Nat.factorial m : ℝ) * Real.exp (-u * t) *
    ∑ j ∈ Finset.range (m + 1), t ^ j / ((Nat.factorial j : ℝ) * u ^ (m + 1 - j))

private lemma hasDerivAt_laplaceAntideriv (m : ℕ) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    HasDerivAt (laplaceAntideriv m u) (t ^ m * Real.exp (-u * t)) t := by
  unfold laplaceAntideriv
  have h1 : HasDerivAt (fun s => -(Nat.factorial m : ℝ) * Real.exp (-u * s))
      (-(Nat.factorial m : ℝ) * (Real.exp (-u * t) * (-u))) t := by
    have hexp : HasDerivAt (fun s => Real.exp (-u * s)) (Real.exp (-u * t) * (-u)) t := by
      have hlin : HasDerivAt (fun s => -u * s) (-u) t := by
        simpa using (hasDerivAt_id t).const_mul (-u)
      simpa using hlin.exp
    simpa using hexp.const_mul (-(Nat.factorial m : ℝ))
  have h2 : HasDerivAt
      (fun s => ∑ j ∈ Finset.range (m + 1), s ^ j / ((Nat.factorial j : ℝ) * u ^ (m + 1 - j)))
      (∑ j ∈ Finset.range (m + 1),
        ((j : ℝ) * t ^ (j - 1)) / ((Nat.factorial j : ℝ) * u ^ (m + 1 - j))) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (hasDerivAt_pow j t).div_const _
  refine (h1.fun_mul h2).congr_deriv ?_
  have hsum_deriv :
      (∑ j ∈ Finset.range (m + 1),
        ((j : ℝ) * t ^ (j - 1)) / ((Nat.factorial j : ℝ) * u ^ (m + 1 - j))) =
      u * (∑ j ∈ Finset.range m, t ^ j / ((Nat.factorial j : ℝ) * u ^ (m + 1 - j))) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hpow : u ^ (m + 1 - j) = u * u ^ (m + 1 - (j + 1)) := by
      have hsub : m + 1 - j = (m + 1 - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ']
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfj : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have hup : u ^ (m + 1 - (j + 1)) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, hfac, hpow]
    field_simp [hu.ne', hj1, hfj, hup]
  rw [hsum_deriv, Finset.sum_range_succ (f := fun j => t ^ j / ((Nat.factorial j : ℝ) * u ^ (m + 1 - j)))]
  have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hsub1 : m + 1 - m = 1 := by omega
  rw [hsub1, pow_one]
  field_simp [hfm, hu.ne']
  ring

private lemma tendsto_laplaceAntideriv (m : ℕ) {u : ℝ} (hu : 0 < u) :
    Tendsto (laplaceAntideriv m u) atTop (𝓝 0) := by
  unfold laplaceAntideriv
  have hsum : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (m + 1),
      (Real.exp (-u * t) * t ^ j) / ((Nat.factorial j : ℝ) * u ^ (m + 1 - j)))
      atTop (𝓝 (∑ _j ∈ Finset.range (m + 1), (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have hterm : Tendsto (fun t : ℝ => Real.exp (-u * t) * t ^ j) atTop (𝓝 0) := by
      have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j
      have hscale : Tendsto (fun t : ℝ => (u * t) ^ j * Real.exp (-(u * t))) atTop (𝓝 0) :=
        hbase.comp (tendsto_id.const_mul_atTop hu)
      have hdiv := hscale.div_const (u ^ j)
      simp only [zero_div] at hdiv
      refine hdiv.congr fun t => ?_
      have hup : u ^ j ≠ 0 := by positivity
      rw [mul_pow, neg_mul]
      field_simp [hup]
    simpa using hterm.div_const ((Nat.factorial j : ℝ) * u ^ (m + 1 - j))
  have hmul := hsum.const_mul (-(Nat.factorial m : ℝ))
  simp only [Finset.sum_const_zero, mul_zero] at hmul
  refine hmul.congr fun t => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma tendsto_integral_laplace (m : ℕ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, t ^ m * Real.exp (-u * t))
      atTop (𝓝 ((Nat.factorial m : ℝ) / u ^ (m + 1))) := by
  have heq : ∀ R : ℝ,
      ∫ t in (0 : ℝ)..R, t ^ m * Real.exp (-u * t) =
        laplaceAntideriv m u R - laplaceAntideriv m u 0 := by
    intro R
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_laplaceAntideriv m hu t) ?_
    exact ((continuous_pow m).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 R
  have h0 : laplaceAntideriv m u 0 = -(Nat.factorial m : ℝ) / u ^ (m + 1) := by
    unfold laplaceAntideriv
    rw [Finset.sum_eq_single 0]
    · simp [div_eq_mul_inv, neg_mul]
    · intro j _ hj0
      simp [zero_pow hj0]
    · intro h; simp at h
  have htend := (tendsto_laplaceAntideriv m hu).sub_const (laplaceAntideriv m u 0)
  have h0_eq : (0 : ℝ) - laplaceAntideriv m u 0 = (Nat.factorial m : ℝ) / u ^ (m + 1) := by
    rw [h0]; ring
  rw [h0_eq] at htend
  refine htend.congr fun R => (heq R).symm

private lemma kernelL_pow_psd {n : ℕ} (a : Fin n → ℚ) (c : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * kernelL (a i : ℝ) (a j : ℝ) ^ k := by
  set m : ℕ := 2 * k - 1
  have hm1 : m + 1 = 2 * k := by omega
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  have hlim : Tendsto
      (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        t ^ m * (∑ i : Fin n, c i * (a i : ℝ) ^ k * Real.exp (-(a i : ℝ) * t)) ^ 2)
      atTop
      (𝓝 ((Nat.factorial m : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * kernelL (a i : ℝ) (a j : ℝ) ^ k)) := by
    have hsum_tend : Tendsto
        (fun R : ℝ => ∑ i : Fin n, ∑ j : Fin n,
          (c i * c j * (a i : ℝ) ^ k * (a j : ℝ) ^ k) *
            ∫ t in (0 : ℝ)..R, t ^ m * Real.exp (-((a i : ℝ) + (a j : ℝ)) * t))
        atTop
        (𝓝 (∑ i : Fin n, ∑ j : Fin n,
          (c i * c j * (a i : ℝ) ^ k * (a j : ℝ) ^ k) *
            ((Nat.factorial m : ℝ) / ((a i : ℝ) + (a j : ℝ)) ^ (m + 1)))) := by
      refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
      have hu : (0 : ℝ) < (a i : ℝ) + (a j : ℝ) := by
        have hai : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast ha i
        have haj : (0 : ℝ) < (a j : ℝ) := by exact_mod_cast ha j
        linarith
      exact (tendsto_integral_laplace m hu).const_mul _
    have hlim_eq : (∑ i : Fin n, ∑ j : Fin n,
          (c i * c j * (a i : ℝ) ^ k * (a j : ℝ) ^ k) *
            ((Nat.factorial m : ℝ) / ((a i : ℝ) + (a j : ℝ)) ^ (m + 1))) =
        (Nat.factorial m : ℝ) *
          ∑ i : Fin n, ∑ j : Fin n, c i * c j * kernelL (a i : ℝ) (a j : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold kernelL
      rw [hm1, div_pow, mul_pow, ← pow_mul, mul_comm 2 k]
      ring
    rw [hlim_eq] at hsum_tend
    refine hsum_tend.congr fun R => ?_
    have hexpand : ∀ t : ℝ,
        t ^ m * (∑ i : Fin n, c i * (a i : ℝ) ^ k * Real.exp (-(a i : ℝ) * t)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (c i * c j * (a i : ℝ) ^ k * (a j : ℝ) ^ k) *
            (t ^ m * Real.exp (-((a i : ℝ) + (a j : ℝ)) * t)) := by
      intro t
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : Real.exp (-(a i : ℝ) * t) * Real.exp (-(a j : ℝ) * t) =
          Real.exp (-((a i : ℝ) + (a j : ℝ)) * t) := by
        rw [← Real.exp_add]
        congr 1; ring
      calc t ^ m * (c i * (a i : ℝ) ^ k * Real.exp (-(a i : ℝ) * t) *
            (c j * (a j : ℝ) ^ k * Real.exp (-(a j : ℝ) * t)))
          = (c i * c j * (a i : ℝ) ^ k * (a j : ℝ) ^ k) *
            (t ^ m * (Real.exp (-(a i : ℝ) * t) * Real.exp (-(a j : ℝ) * t))) := by ring
        _ = _ := by rw [hexp]
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro j _
        exact (continuous_const.mul ((continuous_pow m).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 R
    · intro i _
      exact (continuous_finset_sum _ fun j _ =>
        continuous_const.mul ((continuous_pow m).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 R
  have hnonneg : ∀ᶠ R in atTop,
      0 ≤ ∫ t in (0 : ℝ)..R,
        t ^ m * (∑ i : Fin n, c i * (a i : ℝ) ^ k * Real.exp (-(a i : ℝ) * t)) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    refine intervalIntegral.integral_nonneg hR fun t ht => ?_
    exact mul_nonneg (pow_nonneg ht.1 m) (sq_nonneg _)
  have hmul_nn : 0 ≤ (Nat.factorial m : ℝ) *
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * kernelL (a i : ℝ) (a j : ℝ) ^ k :=
    ge_of_tendsto hlim hnonneg
  exact nonneg_of_mul_nonneg_right hmul_nn hfac_pos

end OMA.Mo364731Proof

theorem OMA.solution : type_of% @OMA.S_mo_364731.main := by
  open OMA.Mo364731Proof in
  intro n a c ha
  have hterm : ∀ i j : Fin n,
      c i * c j * OMA.S_mo_364731.invJ (a i) (a j) =
        ∑' k : ℕ, (1 / 256 : ℝ) * ((((k + 1) * (k + 2) : ℝ) / 2) *
          (c i * c j * kernelL (a i : ℝ) (a j : ℝ) ^ (k + 2))) := by
    intro i j
    have hai : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast ha i
    have haj : (0 : ℝ) < (a j : ℝ) := by exact_mod_cast ha j
    have hL0 : 0 ≤ kernelL (a i : ℝ) (a j : ℝ) := le_of_lt (kernelL_pos hai haj)
    have hL1 : kernelL (a i : ℝ) (a j : ℝ) < 1 :=
      lt_of_le_of_lt (kernelL_le_quarter hai haj) (by norm_num)
    rw [invJ_eq_series_closed (ha i) (ha j), ← tsum_binom_pow hL0 hL1,
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  have hsumm : ∀ i j : Fin n,
      Summable (fun k : ℕ => (1 / 256 : ℝ) * ((((k + 1) * (k + 2) : ℝ) / 2) *
        (c i * c j * kernelL (a i : ℝ) (a j : ℝ) ^ (k + 2)))) := by
    intro i j
    have hai : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast ha i
    have haj : (0 : ℝ) < (a j : ℝ) := by exact_mod_cast ha j
    have hL0 : 0 ≤ kernelL (a i : ℝ) (a j : ℝ) := le_of_lt (kernelL_pos hai haj)
    have hL1 : kernelL (a i : ℝ) (a j : ℝ) < 1 :=
      lt_of_le_of_lt (kernelL_le_quarter hai haj) (by norm_num)
    refine ((summable_binom_mul_pow hL0 hL1).mul_left ((1 / 256 : ℝ) * (c i * c j))).congr fun k => ?_
    ring
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, ∑' k : ℕ, (1 / 256 : ℝ) * ((((k + 1) * (k + 2) : ℝ) / 2) *
        (c i * c j * kernelL (a i : ℝ) (a j : ℝ) ^ (k + 2)))) =
      ∑' k : ℕ, ∑ j : Fin n, (1 / 256 : ℝ) * ((((k + 1) * (k + 2) : ℝ) / 2) *
        (c i * c j * kernelL (a i : ℝ) (a j : ℝ) ^ (k + 2))) := fun i =>
    (Summable.tsum_finsetSum (fun j _ => hsumm i j)).symm
  simp_rw [hterm, hinner]
  rw [← Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hsumm i j)]
  refine tsum_nonneg fun k => ?_
  have hpull : (∑ i : Fin n, ∑ j : Fin n,
      (1 / 256 : ℝ) * ((((k + 1) * (k + 2) : ℝ) / 2) *
        (c i * c j * kernelL (a i : ℝ) (a j : ℝ) ^ (k + 2)))) =
      (1 / 256 : ℝ) * ((((k + 1) * (k + 2) : ℝ) / 2) *
        (∑ i : Fin n, ∑ j : Fin n, c i * c j * kernelL (a i : ℝ) (a j : ℝ) ^ (k + 2))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hpull]
  exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (kernelL_pow_psd a c ha (k + 2) (by omega)))
