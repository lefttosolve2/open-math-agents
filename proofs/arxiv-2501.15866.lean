import OMAStatements.S_arxiv_2501_15866

open scoped BigOperators
open Filter Topology Real

namespace OMA.P_arxiv_2501_15866

open OMA.S_arxiv_2501_15866

/-! ### Part 1: Summability and lower bound `1 < ‖z‖` -/

private lemma summable_tri_norm (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun j : ℕ => q ^ (j * (j + 1) / 2) * r ^ j) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, q ^ N * r ≤ (1 / 2 : ℝ) := by
    have ht : Tendsto (fun n : ℕ => q ^ n * r) atTop (nhds (0 * r)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const r
    rw [zero_mul] at ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (1 / 2 : ℝ) (by norm_num))
    exact ⟨N, (hN N le_rfl).le⟩
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [eventually_ge_atTop (2 * N)] with j hj
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg hr _))]
  have hexp : N * j ≤ j * (j + 1) / 2 := by
    have : 2 * (N * j) ≤ j * (j + 1) := by nlinarith
    omega
  calc
    q ^ (j * (j + 1) / 2) * r ^ j ≤ q ^ (N * j) * r ^ j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0.le hq1.le hexp) (pow_nonneg hr _)
    _ = (q ^ N * r) ^ j := by rw [pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq0.le _) hr) hN j

private lemma summable_partialTheta (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun j : ℕ => (q : ℂ) ^ (j * (j + 1) / 2) * z ^ j) := by
  refine Summable.of_norm ?_
  have h := summable_tri_norm q hq0 hq1 ‖z‖ (norm_nonneg z)
  refine h.congr fun j => ?_
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]

private lemma one_lt_norm_of_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (him : z.im ≠ 0) (hzero : partialTheta q z = 0) : 1 < ‖z‖ := by
  by_contra hle
  push Not at hle
  have hzre_lt : z.re < 1 := by
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have him2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
    have hle2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    nlinarith
  let a : ℕ → ℝ := fun j => q ^ (j * (j + 1) / 2)
  let c : ℕ → ℝ := fun j => a j - a (j + 1)
  have hc_pos : ∀ j, 0 < c j := by
    intro j
    have hexp : j * (j + 1) / 2 < (j + 1) * (j + 2) / 2 := by
      have : (j + 1) * (j + 2) = j * (j + 1) + 2 * (j + 1) := by ring
      omega
    exact sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hexp)
  have ha_tendsto : Tendsto a atTop (nhds 0) := by
    refine squeeze_zero (fun j => pow_nonneg hq0.le _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
    have hj : j ≤ j * (j + 1) / 2 := by
      have : 2 * j ≤ j * (j + 1) := by rcases j with _ | j <;> nlinarith
      omega
    exact pow_le_pow_of_le_one hq0.le hq1.le hj
  have hc_hasSum : HasSum c 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (hc_pos j).le)]
    have hsum : ∀ n, ∑ j ∈ Finset.range n, c j = 1 - a n := by
      intro n
      have h := Finset.sum_range_sub' a n
      simp only [a, Nat.zero_mul, Nat.zero_div, pow_zero] at h
      exact h
    simp_rw [hsum]
    simpa using tendsto_const_nhds.sub ha_tendsto
  have hs_pt := summable_partialTheta q hq0 hq1 z
  have hs_shift : Summable (fun j : ℕ => (a (j + 1) : ℂ) * z ^ (j + 1)) := by
    simpa [a] using (summable_nat_add_iff 1).mpr hs_pt
  have hs_z : Summable (fun j : ℕ => (a j : ℂ) * z ^ (j + 1)) := by
    have := hs_pt.mul_left z
    refine this.congr fun j => ?_
    simp only [a, Complex.ofReal_pow, pow_succ']; ring
  have hmul : (1 - z) * partialTheta q z = 1 - ∑' j : ℕ, (c j : ℂ) * z ^ (j + 1) := by
    have h1 : partialTheta q z = 1 + ∑' j : ℕ, (a (j + 1) : ℂ) * z ^ (j + 1) := by
      unfold partialTheta
      rw [hs_pt.tsum_eq_zero_add]
      simp [a]
    have h2 : z * partialTheta q z = ∑' j : ℕ, (a j : ℂ) * z ^ (j + 1) := by
      unfold partialTheta
      rw [← tsum_mul_left]
      congr 1; ext j; simp only [a, Complex.ofReal_pow, pow_succ']; ring
    have h3 : (1 - z) * partialTheta q z = partialTheta q z - z * partialTheta q z := by ring
    rw [h3, h2, h1]
    have hsub : (∑' j : ℕ, (a j : ℂ) * z ^ (j + 1)) - (∑' j : ℕ, (a (j + 1) : ℂ) * z ^ (j + 1)) =
        ∑' j : ℕ, (c j : ℂ) * z ^ (j + 1) := by
      rw [← hs_z.tsum_sub hs_shift]
      congr 1; ext j; simp only [c, Complex.ofReal_sub]; ring
    linear_combination -hsub
  rw [hzero, mul_zero] at hmul
  have hs_cz : Summable (fun j : ℕ => (c j : ℂ) * z ^ (j + 1)) := by
    have := hs_z.sub hs_shift
    refine this.congr fun j => ?_
    simp only [c, Complex.ofReal_sub]; ring
  have hre0 : (0 : ℝ) = 1 - ∑' j : ℕ, c j * (z ^ (j + 1)).re := by
    have h := congrArg Complex.re hmul
    simp only [Complex.zero_re, Complex.sub_re, Complex.one_re] at h
    rw [Complex.re_tsum hs_cz] at h
    convert h using 2
    congr 1; ext j
    simp [Complex.mul_re]
  have hs_re : Summable (fun j : ℕ => c j * (z ^ (j + 1)).re) := by
    have := Complex.reCLM.summable hs_cz
    refine this.congr fun j => ?_
    simp [Complex.mul_re]
  have hs_diff : Summable (fun j : ℕ => c j * (1 - (z ^ (j + 1)).re)) := by
    have := hc_hasSum.summable.sub hs_re
    refine this.congr fun j => ?_
    ring
  have hdiff_eq : ∑' j : ℕ, c j * (1 - (z ^ (j + 1)).re) = 0 := by
    have : (∑' j : ℕ, c j * (1 - (z ^ (j + 1)).re)) =
        (∑' j : ℕ, c j) - ∑' j : ℕ, c j * (z ^ (j + 1)).re := by
      rw [← hc_hasSum.summable.tsum_sub hs_re]
      congr 1; ext j; ring
    rw [this, hc_hasSum.tsum_eq, ← hre0]
  have hterm_nonneg : ∀ j : ℕ, 0 ≤ c j * (1 - (z ^ (j + 1)).re) := by
    intro j
    refine mul_nonneg (hc_pos j).le ?_
    have hre_le : (z ^ (j + 1)).re ≤ 1 := by
      calc
        (z ^ (j + 1)).re ≤ ‖z ^ (j + 1)‖ := Complex.re_le_norm _
        _ = ‖z‖ ^ (j + 1) := norm_pow z (j + 1)
        _ ≤ 1 ^ (j + 1) := pow_le_pow_left₀ (norm_nonneg z) hle _
        _ = 1 := one_pow _
    linarith
  have h0_pos : 0 < c 0 * (1 - (z ^ 1).re) := by
    rw [pow_one]
    exact mul_pos (hc_pos 0) (by linarith)
  have hge : c 0 * (1 - (z ^ 1).re) ≤ ∑' j : ℕ, c j * (1 - (z ^ (j + 1)).re) :=
    hs_diff.le_tsum 0 (fun j _ => hterm_nonneg j)
  linarith

/-! ### Part 2: Tail function `G` and finite Jacobi Triple Product -/

private noncomputable def tailG (q : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (q : ℂ) ^ (n * (n + 1) / 2) * z⁻¹ ^ (n + 1)

private lemma summable_tailG (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℕ => (q : ℂ) ^ (n * (n + 1) / 2) * z⁻¹ ^ (n + 1)) := by
  have h := (summable_partialTheta q hq0 hq1 z⁻¹).mul_right z⁻¹
  refine h.congr fun n => ?_
  rw [pow_succ]; ring

private lemma norm_tailG_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 5 ≤ ‖z‖) :
    ‖tailG q z‖ ≤ 1 / 4 := by
  have hs := summable_tailG q hq0 hq1 z
  have hgeom : Summable (fun n : ℕ => (1 / 5 : ℝ) ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one (r := (1 / 5 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 5)
    refine this.congr fun n => ?_; rw [pow_succ']
  have hle : ∀ n : ℕ, ‖(q : ℂ) ^ (n * (n + 1) / 2) * z⁻¹ ^ (n + 1)‖ ≤ (1 / 5 : ℝ) ^ (n + 1) := by
    intro n
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, norm_inv]
    have hqle : q ^ (n * (n + 1) / 2) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hinv : ‖z‖⁻¹ ≤ 1 / 5 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hz
    calc
      q ^ (n * (n + 1) / 2) * ‖z‖⁻¹ ^ (n + 1) ≤ 1 * (1 / 5 : ℝ) ^ (n + 1) :=
        mul_le_mul hqle (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg z)) hinv _)
          (pow_nonneg (inv_nonneg.mpr (norm_nonneg z)) _) zero_le_one
      _ = (1 / 5 : ℝ) ^ (n + 1) := one_mul _
  have hsum_val : ∑' n : ℕ, (1 / 5 : ℝ) ^ (n + 1) = 1 / 4 := by
    have h : (fun n : ℕ => (1 / 5 : ℝ) ^ (n + 1)) = fun n => (1 / 5 : ℝ) * (1 / 5 : ℝ) ^ n := by
      ext n; rw [pow_succ']
    rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc
    ‖tailG q z‖ ≤ ∑' n : ℕ, ‖(q : ℂ) ^ (n * (n + 1) / 2) * z⁻¹ ^ (n + 1)‖ :=
      norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ, (1 / 5 : ℝ) ^ (n + 1) := hs.norm.tsum_le_tsum hle hgeom
    _ = 1 / 4 := hsum_val

private def triZ (k : ℤ) : ℕ := (k * (k + 1) / 2).toNat

private lemma triZ_mul_two (k : ℤ) : (2 * (triZ k : ℤ)) = k * (k + 1) := by
  have hev : Even (k * (k + 1)) := Int.even_mul_succ_self k
  obtain ⟨m, hm⟩ := hev
  have hnn : 0 ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with hk | hk
    · exact mul_nonneg hk (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hm_nn : 0 ≤ m := by omega
  have hdiv : k * (k + 1) / 2 = m := by omega
  unfold triZ; rw [hdiv]; omega

private lemma triZ_nat (n : ℕ) : triZ (n : ℤ) = n * (n + 1) / 2 := by
  have h := triZ_mul_two (n : ℤ)
  have : 2 * triZ (n : ℤ) = n * (n + 1) := by exact_mod_cast h
  omega

private lemma triZ_neg_succ (n : ℕ) : triZ (-((n + 1 : ℕ) : ℤ)) = n * (n + 1) / 2 := by
  have h := triZ_mul_two (-((n + 1 : ℕ) : ℤ))
  have h2 : (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) + 1) = ((n * (n + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [h2] at h
  have : 2 * triZ (-((n + 1 : ℕ) : ℤ)) = n * (n + 1) := by exact_mod_cast h
  omega

private lemma triZ_step (N j : ℕ) :
    N + triZ ((j + 1 : ℕ) - (N : ℤ)) = (j + 1) + triZ ((j : ℤ) - (N : ℤ)) := by
  have h1 := triZ_mul_two ((j + 1 : ℕ) - (N : ℤ))
  have h2 := triZ_mul_two ((j : ℤ) - (N : ℤ))
  have h3 : 2 * ((N : ℤ) + (triZ ((j + 1 : ℕ) - (N : ℤ)) : ℤ)) =
      2 * (((j + 1 : ℕ) : ℤ) + (triZ ((j : ℤ) - (N : ℤ)) : ℤ)) := by
    push_cast at h1 h2 ⊢
    linarith [show (((j : ℤ) + 1 - N) * ((j : ℤ) + 1 - N + 1) - ((j : ℤ) - N) * ((j : ℤ) - N + 1)) =
      2 * ((j : ℤ) + 1 - N) by ring]
  omega

private def qPoch (q : ℝ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - (q : ℂ) ^ (j + 1))

private lemma qPoch_zero (q : ℝ) : qPoch q 0 = 1 := by simp [qPoch]

private lemma qPoch_succ (q : ℝ) (n : ℕ) :
    qPoch q (n + 1) = qPoch q n * (1 - (q : ℂ) ^ (n + 1)) := by
  unfold qPoch; rw [Finset.prod_range_succ]

private lemma qPoch_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : qPoch q n ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro j _
  have hlt : q ^ (j + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j)
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hr
  have : ((q : ℂ) ^ (j + 1)).re = q ^ (j + 1) := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  linarith

private noncomputable def polyP1 (q : ℝ) (N : ℕ) : Polynomial ℂ :=
  ∏ m ∈ Finset.range N, (1 + Polynomial.C ((q : ℂ) ^ (m + 1)) * Polynomial.X)

private noncomputable def polyP2 (q : ℝ) (N : ℕ) : Polynomial ℂ :=
  ∏ m ∈ Finset.range N, (Polynomial.X + Polynomial.C ((q : ℂ) ^ m))

private noncomputable def polyR (q : ℝ) (N : ℕ) : Polynomial ℂ :=
  polyP1 q N * polyP2 q N

private lemma polyP1_deg_coeff (q : ℝ) (N : ℕ) :
    (polyP1 q N).natDegree ≤ N ∧ (polyP1 q N).coeff N = (q : ℂ) ^ (N * (N + 1) / 2) := by
  induction N with
  | zero => simp [polyP1]
  | succ N ih =>
    have hsplit : polyP1 q (N + 1) =
        polyP1 q N * (1 + Polynomial.C ((q : ℂ) ^ (N + 1)) * Polynomial.X) := by
      unfold polyP1; rw [Finset.prod_range_succ]
    rw [hsplit]
    have hlin_deg : (1 + Polynomial.C ((q : ℂ) ^ (N + 1)) * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    refine ⟨le_trans (Polynomial.natDegree_mul_le) (by omega), ?_⟩
    rw [mul_add, mul_one, Polynomial.coeff_add,
      show polyP1 q N * (Polynomial.C ((q : ℂ) ^ (N + 1)) * Polynomial.X) =
        Polynomial.C ((q : ℂ) ^ (N + 1)) * (polyP1 q N * Polynomial.X) by ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, ih.2]
    have h0 : (polyP1 q N).coeff (N + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, zero_add, ← pow_add]
    congr 1
    have : (N + 1) * (N + 1 + 1) = N * (N + 1) + 2 * (N + 1) := by ring
    omega

private lemma polyP2_deg_coeff (q : ℝ) (N : ℕ) :
    (polyP2 q N).natDegree ≤ N ∧ (polyP2 q N).coeff N = 1 := by
  induction N with
  | zero => simp [polyP2]
  | succ N ih =>
    have hsplit : polyP2 q (N + 1) =
        polyP2 q N * (Polynomial.X + Polynomial.C ((q : ℂ) ^ N)) := by
      unfold polyP2; rw [Finset.prod_range_succ]
    rw [hsplit]
    have hlin_deg : (Polynomial.X + Polynomial.C ((q : ℂ) ^ N)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp
    refine ⟨le_trans (Polynomial.natDegree_mul_le) (by omega), ?_⟩
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih.2]
    have h0 : (polyP2 q N).coeff (N + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, zero_mul, add_zero]

private lemma polyR_deg_coeff {q : ℝ} (hq0 : 0 < q) (N : ℕ) :
    (polyR q N).natDegree ≤ 2 * N ∧ (polyR q N).coeff (2 * N) = (q : ℂ) ^ (N * (N + 1) / 2) := by
  obtain ⟨hd1, hc1⟩ := polyP1_deg_coeff q N
  obtain ⟨hd2, hc2⟩ := polyP2_deg_coeff q N
  have hne1c : (polyP1 q N).coeff N ≠ 0 := by
    rw [hc1]; exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq0.ne')
  have hne2c : (polyP2 q N).coeff N ≠ 0 := by rw [hc2]; exact one_ne_zero
  have hd1_eq : (polyP1 q N).natDegree = N :=
    le_antisymm hd1 (Polynomial.le_natDegree_of_ne_zero hne1c)
  have hd2_eq : (polyP2 q N).natDegree = N :=
    le_antisymm hd2 (Polynomial.le_natDegree_of_ne_zero hne2c)
  have hne1 : polyP1 q N ≠ 0 := fun h => hne1c (by rw [h, Polynomial.coeff_zero])
  have hne2 : polyP2 q N ≠ 0 := fun h => hne2c (by rw [h, Polynomial.coeff_zero])
  have hdR : (polyR q N).natDegree = 2 * N := by
    unfold polyR
    rw [Polynomial.natDegree_mul hne1 hne2, hd1_eq, hd2_eq]
    omega
  refine ⟨hdR.le, ?_⟩
  rw [← hdR, Polynomial.coeff_natDegree]
  unfold polyR
  rw [Polynomial.leadingCoeff_mul, ← Polynomial.coeff_natDegree, ← Polynomial.coeff_natDegree,
    hd1_eq, hd2_eq, hc1, hc2, mul_one]

private lemma polyR_func_eq (q : ℝ) (N : ℕ) :
    (Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C ((q : ℂ) ^ N)) *
        (polyR q N).comp (Polynomial.C (q : ℂ) * Polynomial.X) =
      Polynomial.C ((q : ℂ) ^ N) * (1 + Polynomial.C ((q : ℂ) ^ (N + 1)) * Polynomial.X) *
        polyR q N := by
  have h1 : (1 + Polynomial.C (q : ℂ) * Polynomial.X) *
      (polyP1 q N).comp (Polynomial.C (q : ℂ) * Polynomial.X) =
      polyP1 q N * (1 + Polynomial.C ((q : ℂ) ^ (N + 1)) * Polynomial.X) := by
    unfold polyP1
    rw [Polynomial.prod_comp]
    have hshift : ∏ m ∈ Finset.range N,
        (1 + Polynomial.C ((q : ℂ) ^ (m + 1)) * Polynomial.X).comp (Polynomial.C (q : ℂ) * Polynomial.X) =
        ∏ m ∈ Finset.range N, (1 + Polynomial.C ((q : ℂ) ^ (m + 2)) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        pow_succ, mul_assoc, mul_left_comm, map_mul]
    rw [hshift]
    have hL := Finset.prod_range_succ'
      (fun m => (1 : Polynomial ℂ) + Polynomial.C ((q : ℂ) ^ (m + 1)) * Polynomial.X) N
    have hR := Finset.prod_range_succ
      (fun m => (1 : Polynomial ℂ) + Polynomial.C ((q : ℂ) ^ (m + 1)) * Polynomial.X) N
    simp only [Nat.zero_add, pow_one] at hL
    rw [mul_comm, ← hL, hR]
  have h2 : (Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C ((q : ℂ) ^ N)) *
      (polyP2 q N).comp (Polynomial.C (q : ℂ) * Polynomial.X) =
      (1 + Polynomial.C (q : ℂ) * Polynomial.X) * Polynomial.C ((q : ℂ) ^ N) * polyP2 q N := by
    unfold polyP2
    rw [Polynomial.prod_comp]
    have hcomp : ∏ m ∈ Finset.range N,
        (Polynomial.X + Polynomial.C ((q : ℂ) ^ m)).comp (Polynomial.C (q : ℂ) * Polynomial.X) =
        ∏ m ∈ Finset.range N, (Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C ((q : ℂ) ^ m)) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [hcomp]
    have hR := Finset.prod_range_succ
      (fun m => Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C ((q : ℂ) ^ m)) N
    have hL := Finset.prod_range_succ'
      (fun m => Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C ((q : ℂ) ^ m)) N
    rw [mul_comm, ← hR, hL]
    have hfac : ∏ m ∈ Finset.range N,
        (Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C ((q : ℂ) ^ (m + 1))) =
        Polynomial.C ((q : ℂ) ^ N) * ∏ m ∈ Finset.range N, (Polynomial.X + Polynomial.C ((q : ℂ) ^ m)) := by
      have : ∀ m, Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C ((q : ℂ) ^ (m + 1)) =
          Polynomial.C (q : ℂ) * (Polynomial.X + Polynomial.C ((q : ℂ) ^ m)) := by
        intro m; rw [pow_succ', map_mul]; ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, map_pow]
    rw [hfac]
    simp only [pow_zero, map_one]
    ring
  unfold polyR
  rw [Polynomial.mul_comp]
  calc
    (Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C ((q : ℂ) ^ N)) *
        ((polyP1 q N).comp (Polynomial.C (q : ℂ) * Polynomial.X) *
          (polyP2 q N).comp (Polynomial.C (q : ℂ) * Polynomial.X))
      = (polyP1 q N).comp (Polynomial.C (q : ℂ) * Polynomial.X) *
          ((Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C ((q : ℂ) ^ N)) *
            (polyP2 q N).comp (Polynomial.C (q : ℂ) * Polynomial.X)) := by ring
    _ = (polyP1 q N).comp (Polynomial.C (q : ℂ) * Polynomial.X) *
          ((1 + Polynomial.C (q : ℂ) * Polynomial.X) * Polynomial.C ((q : ℂ) ^ N) * polyP2 q N) := by
        rw [h2]
    _ = Polynomial.C ((q : ℂ) ^ N) *
          ((1 + Polynomial.C (q : ℂ) * Polynomial.X) *
            (polyP1 q N).comp (Polynomial.C (q : ℂ) * Polynomial.X)) * polyP2 q N := by ring
    _ = Polynomial.C ((q : ℂ) ^ N) *
          (polyP1 q N * (1 + Polynomial.C ((q : ℂ) ^ (N + 1)) * Polynomial.X)) * polyP2 q N := by
        rw [h1]
    _ = Polynomial.C ((q : ℂ) ^ N) * (1 + Polynomial.C ((q : ℂ) ^ (N + 1)) * Polynomial.X) *
          (polyP1 q N * polyP2 q N) := by ring

private lemma coeff_comp_C_mul_X (P : Polynomial ℂ) (a : ℂ) (k : ℕ) :
    (P.comp (Polynomial.C a * Polynomial.X)).coeff k = a ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n c =>
    simp only [Polynomial.monomial_comp, Polynomial.coeff_monomial, mul_pow, ← map_pow]
    rw [show Polynomial.C c * (Polynomial.C (a ^ n) * Polynomial.X ^ n) =
      Polynomial.C (c * a ^ n) * Polynomial.X ^ n by rw [map_mul]; ring,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = n
    · subst h; simp; ring
    · have h' : n ≠ k := Ne.symm h
      simp [h, h']

private lemma polyR_coeff_rec (q : ℝ) (N j : ℕ) :
    (q : ℂ) ^ N * (1 - (q : ℂ) ^ (j + 1)) * (polyR q N).coeff (j + 1) =
      (q : ℂ) ^ (j + 1) * (1 - (q : ℂ) ^ (2 * N - j)) * (polyR q N).coeff j ∨ 2 * N < j + 1 := by
  by_cases hle : j + 1 ≤ 2 * N
  · left
    have h := congrArg (fun P => P.coeff (j + 1)) (polyR_func_eq q N)
    rw [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, coeff_comp_C_mul_X, coeff_comp_C_mul_X] at h
    rw [show Polynomial.C ((q : ℂ) ^ N) * (1 + Polynomial.C ((q : ℂ) ^ (N + 1)) * Polynomial.X) *
        polyR q N =
      Polynomial.C ((q : ℂ) ^ N) * polyR q N +
        Polynomial.C ((q : ℂ) ^ (2 * N + 1)) * (Polynomial.X * polyR q N) by
        have hpow : (q : ℂ) ^ (2 * N + 1) = (q : ℂ) ^ N * (q : ℂ) ^ (N + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, map_mul]; ring,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul] at h
    have hpow1 : (q : ℂ) * (q : ℂ) ^ j = (q : ℂ) ^ (j + 1) := by rw [pow_succ']
    have hpow2 : (q : ℂ) ^ (2 * N + 1) = (q : ℂ) ^ (j + 1) * (q : ℂ) ^ (2 * N - j) := by
      rw [← pow_add]; congr 1; omega
    linear_combination -h + hpow1 * (polyR q N).coeff j - hpow2 * (polyR q N).coeff j
  · right; omega

private lemma polyR_coeff_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    ∀ d ≤ 2 * N,
      (polyR q N).coeff (2 * N - d) =
        (q : ℂ) ^ (triZ (((2 * N - d : ℕ) : ℤ) - (N : ℤ))) *
          (qPoch q (2 * N) / (qPoch q (2 * N - d) * qPoch q d)) := by
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero, qPoch_zero, mul_one, div_self (qPoch_ne_zero hq0 hq1 (2 * N)), mul_one]
    have hk : ((2 * N : ℕ) : ℤ) - (N : ℤ) = (N : ℤ) := by omega
    rw [hk, triZ_nat]
    exact (polyR_deg_coeff hq0 N).2
  | succ d ih =>
    have hd_le : d ≤ 2 * N := by omega
    set j := 2 * N - (d + 1) with hj_def
    have hj1 : j + 1 = 2 * N - d := by omega
    have h2Nj : 2 * N - j = d + 1 := by omega
    have hrec := polyR_coeff_rec q N j
    rcases hrec with hrec | habs
    · rw [hj1, h2Nj, ih hd_le] at hrec
      have hne_q : (q : ℂ) ^ (j + 1) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq0.ne')
      have hne_1q : (1 : ℂ) - (q : ℂ) ^ (d + 1) ≠ 0 := by
        have hlt : q ^ (d + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero d)
        intro h
        have hr := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hr
        have : ((q : ℂ) ^ (d + 1)).re = q ^ (d + 1) := by
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        linarith
      have hne_fac : (q : ℂ) ^ (j + 1) * (1 - (q : ℂ) ^ (d + 1)) ≠ 0 :=
        mul_ne_zero hne_q hne_1q
      apply mul_left_cancel₀ hne_fac
      rw [← hj1] at hrec; rw [← hrec]
      have hp1 : qPoch q (j + 1) = qPoch q j * (1 - (q : ℂ) ^ (j + 1)) := qPoch_succ q j
      have hp2 : qPoch q (d + 1) = qPoch q d * (1 - (q : ℂ) ^ (d + 1)) := qPoch_succ q d
      have htri : (q : ℂ) ^ N * (q : ℂ) ^ (triZ (((j + 1 : ℕ) : ℤ) - (N : ℤ))) =
          (q : ℂ) ^ (j + 1) * (q : ℂ) ^ (triZ ((j : ℤ) - (N : ℤ))) := by
        rw [← pow_add, ← pow_add, triZ_step]
      have hne_pj : qPoch q j ≠ 0 := qPoch_ne_zero hq0 hq1 j
      have hne_pd : qPoch q d ≠ 0 := qPoch_ne_zero hq0 hq1 d
      have hne_1qj : (1 : ℂ) - (q : ℂ) ^ (j + 1) ≠ 0 := by
        have hlt : q ^ (j + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j)
        intro h
        have hr := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hr
        have : ((q : ℂ) ^ (j + 1)).re = q ^ (j + 1) := by
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        linarith
      rw [hp1, hp2]
      have hL : (q : ℂ) ^ N * (1 - (q : ℂ) ^ (j + 1)) *
          ((q : ℂ) ^ triZ (((j + 1 : ℕ) : ℤ) - (N : ℤ)) *
            (qPoch q (2 * N) / (qPoch q j * (1 - (q : ℂ) ^ (j + 1)) * qPoch q d))) =
          ((q : ℂ) ^ N * (q : ℂ) ^ triZ (((j + 1 : ℕ) : ℤ) - (N : ℤ))) *
            (qPoch q (2 * N) / (qPoch q j * qPoch q d)) := by
        field_simp [hne_pj, hne_pd, hne_1qj]
      have hR : (q : ℂ) ^ (j + 1) * (1 - (q : ℂ) ^ (d + 1)) *
          ((q : ℂ) ^ triZ ((j : ℤ) - (N : ℤ)) *
            (qPoch q (2 * N) / (qPoch q j * (qPoch q d * (1 - (q : ℂ) ^ (d + 1)))))) =
          ((q : ℂ) ^ (j + 1) * (q : ℂ) ^ triZ ((j : ℤ) - (N : ℤ))) *
            (qPoch q (2 * N) / (qPoch q j * qPoch q d)) := by
        field_simp [hne_pj, hne_pd, hne_1q]
      rw [hL, hR, htri]
    · omega

private def jtpWeight (q : ℝ) (N : ℕ) (k : ℤ) : ℝ :=
  if |k| ≤ N then
    (∏ j ∈ Finset.Ico (N - k.natAbs) N, (1 - q ^ (j + 1))) *
      (∏ j ∈ Finset.Ico (N + k.natAbs) (2 * N), (1 - q ^ (j + 1)))
  else 0

private lemma qPoch_div_eq_prod_Ico {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℕ} (hab : a ≤ b) :
    qPoch q b / qPoch q a = ∏ j ∈ Finset.Ico a b, (1 - (q : ℂ) ^ (j + 1)) := by
  have hmul : qPoch q a * (∏ j ∈ Finset.Ico a b, (1 - (q : ℂ) ^ (j + 1))) = qPoch q b := by
    unfold qPoch
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [div_eq_iff (qPoch_ne_zero hq0 hq1 a), mul_comm, hmul]

private lemma jtpWeight_cast {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) {k : ℤ}
    (hk : |k| ≤ N) :
    (jtpWeight q N k : ℂ) =
      qPoch q N * qPoch q (2 * N) /
        (qPoch q ((N : ℤ) + k).toNat * qPoch q ((N : ℤ) - k).toNat) := by
  have hr : k.natAbs ≤ N := by have := abs_le.mp hk; omega
  have h1 : (jtpWeight q N k : ℂ) =
      (∏ j ∈ Finset.Ico (N - k.natAbs) N, (1 - (q : ℂ) ^ (j + 1))) *
        (∏ j ∈ Finset.Ico (N + k.natAbs) (2 * N), (1 - (q : ℂ) ^ (j + 1))) := by
    unfold jtpWeight; rw [if_pos hk]
    push_cast; rfl
  rw [h1, ← qPoch_div_eq_prod_Ico hq0 hq1 (Nat.sub_le N k.natAbs),
    ← qPoch_div_eq_prod_Ico hq0 hq1 (by omega : N + k.natAbs ≤ 2 * N), div_mul_div_comm]
  rcases le_or_gt 0 k with hk0 | hk0
  · have ha : ((N : ℤ) + k).toNat = N + k.natAbs := by omega
    have hb : ((N : ℤ) - k).toNat = N - k.natAbs := by omega
    rw [ha, hb, mul_comm (qPoch q (N + k.natAbs))]
  · have ha : ((N : ℤ) + k).toNat = N - k.natAbs := by omega
    have hb : ((N : ℤ) - k).toNat = N + k.natAbs := by omega
    rw [ha, hb]

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a s)
    have h1a := h1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma jtpWeight_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) (k : ℤ) :
    0 ≤ jtpWeight q N k ∧ jtpWeight q N k ≤ 1 := by
  unfold jtpWeight
  split_ifs with hk
  · have hpos : ∀ s : Finset ℕ, 0 ≤ ∏ j ∈ s, (1 - q ^ (j + 1)) := fun s =>
      Finset.prod_nonneg fun j _ => sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
    have hle1 : ∀ s : Finset ℕ, ∏ j ∈ s, (1 - q ^ (j + 1)) ≤ 1 := fun s =>
      Finset.prod_le_one (fun j _ => sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))
        (fun j _ => by linarith [pow_pos hq0 (j + 1)])
    exact ⟨mul_nonneg (hpos _) (hpos _),
      mul_le_one₀ (hle1 _) (hpos _) (hle1 _)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma tendsto_jtpWeight {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℤ) :
    Tendsto (fun N : ℕ => jtpWeight q N k) atTop (nhds 1) := by
  have hlow : Tendsto (fun N : ℕ => 1 - q ^ (N - k.natAbs + 1) / (1 - q)) atTop (nhds 1) := by
    have hqpow : Tendsto (fun N : ℕ => q ^ (N - k.natAbs + 1)) atTop (nhds 0) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
      exact ht.comp (tendsto_atTop_mono (fun N => Nat.le_succ _)
        (tendsto_sub_atTop_nat k.natAbs))
    simpa using tendsto_const_nhds.sub (hqpow.div_const (1 - q))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun N => (jtpWeight_bounds hq0 hq1 N k).2)
  filter_upwards [eventually_ge_atTop k.natAbs] with N hN
  have hk : |k| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  unfold jtpWeight; rw [if_pos hk]
  have hdisj : Disjoint (Finset.Ico (N - k.natAbs) N) (Finset.Ico (N + k.natAbs) (2 * N)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Finset.mem_Ico] at hx1 hx2; omega
  rw [← Finset.prod_union hdisj]
  have hge := prod_one_sub_ge_one_sub_sum
    (Finset.Ico (N - k.natAbs) N ∪ Finset.Ico (N + k.natAbs) (2 * N)) (fun j => q ^ (j + 1))
    (fun j _ => pow_nonneg hq0.le _) (fun j _ => pow_le_one₀ hq0.le hq1.le)
  have hsub : Finset.Ico (N - k.natAbs) N ∪ Finset.Ico (N + k.natAbs) (2 * N) ⊆
      Finset.Ico (N - k.natAbs) (2 * N) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_Ico] at hx ⊢; omega
  have hsum_le : ∑ j ∈ Finset.Ico (N - k.natAbs) N ∪ Finset.Ico (N + k.natAbs) (2 * N), q ^ (j + 1) ≤
      q ^ (N - k.natAbs + 1) / (1 - q) := by
    calc
      ∑ j ∈ Finset.Ico (N - k.natAbs) N ∪ Finset.Ico (N + k.natAbs) (2 * N), q ^ (j + 1)
        ≤ ∑ j ∈ Finset.Ico (N - k.natAbs) (2 * N), q ^ (j + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hq0.le _)
      _ = ∑ i ∈ Finset.range (2 * N - (N - k.natAbs)), q ^ (N - k.natAbs + 1) * q ^ i := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← pow_add]; congr 1; omega
      _ = q ^ (N - k.natAbs + 1) * ∑ i ∈ Finset.range (2 * N - (N - k.natAbs)), q ^ i := by
          rw [← Finset.mul_sum]
      _ ≤ q ^ (N - k.natAbs + 1) * (1 - q)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0.le _)
          rw [geom_sum_eq hq1.ne]
          have h1q : 0 < 1 - q := sub_pos.mpr hq1
          have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
          rw [show (q ^ (2 * N - (N - k.natAbs)) - 1) / (q - 1) =
            (1 - q ^ (2 * N - (N - k.natAbs))) / (1 - q) by field_simp [h1q.ne', hq1']; ring]
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le (2 * N - (N - k.natAbs))]) h1q.le
      _ = q ^ (N - k.natAbs + 1) / (1 - q) := by rw [div_eq_mul_inv]
  linarith

private noncomputable def prodQ (q : ℝ) (z : ℂ) (N : ℕ) : ℂ :=
  (1 + z⁻¹) * ∏ m ∈ Finset.range N,
    (1 - (q : ℂ) ^ (m + 1)) * (1 + (q : ℂ) ^ (m + 1) * z) * (1 + (q : ℂ) ^ (m + 1) * z⁻¹)

private lemma finite_jtp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    prodQ q z N = (1 + (q : ℂ) ^ N * z⁻¹) *
      ∑' k : ℤ, (jtpWeight q N k : ℂ) * (q : ℂ) ^ (triZ k) * z ^ k := by
  have hprod_eval : (polyR q N).eval z =
      z ^ N * ∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ (m + 1) * z) * (1 + (q : ℂ) ^ m * z⁻¹) := by
    unfold polyR polyP1 polyP2
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod, Finset.prod_mul_distrib]
    have h2 : ∏ m ∈ Finset.range N, (Polynomial.X + Polynomial.C ((q : ℂ) ^ m)).eval z =
        z ^ N * ∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ m * z⁻¹) := by
      have : ∀ m, (Polynomial.X + Polynomial.C ((q : ℂ) ^ m)).eval z =
          z * (1 + (q : ℂ) ^ m * z⁻¹) := by
        intro m; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hz]
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have h1 : ∏ m ∈ Finset.range N, (1 + Polynomial.C ((q : ℂ) ^ (m + 1)) * Polynomial.X).eval z =
        ∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ (m + 1) * z) := by
      refine Finset.prod_congr rfl fun m _ => by simp
    rw [h1, h2]; ring
  have hQ_eq : prodQ q z N =
      (1 + (q : ℂ) ^ N * z⁻¹) * (qPoch q N * (z ^ N)⁻¹ * (polyR q N).eval z) := by
    rw [hprod_eval]
    have hzN : z ^ N ≠ 0 := pow_ne_zero N hz
    have hshift : (1 + z⁻¹) * (∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ (m + 1) * z⁻¹)) =
        (1 + (q : ℂ) ^ N * z⁻¹) * (∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ m * z⁻¹)) := by
      have hL := Finset.prod_range_succ' (fun m => (1 : ℂ) + (q : ℂ) ^ m * z⁻¹) N
      have hR := Finset.prod_range_succ (fun m => (1 : ℂ) + (q : ℂ) ^ m * z⁻¹) N
      simp only [pow_zero, one_mul] at hL
      rw [mul_comm (1 + z⁻¹), ← hL, hR, mul_comm]
    unfold prodQ qPoch
    simp_rw [Finset.prod_mul_distrib]
    calc
      (1 + z⁻¹) * ((∏ m ∈ Finset.range N, (1 - (q : ℂ) ^ (m + 1))) *
          (∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ (m + 1) * z)) *
          (∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ (m + 1) * z⁻¹)))
        = (∏ m ∈ Finset.range N, (1 - (q : ℂ) ^ (m + 1))) *
          (∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ (m + 1) * z)) *
          ((1 + z⁻¹) * ∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ (m + 1) * z⁻¹)) := by ring
      _ = (∏ m ∈ Finset.range N, (1 - (q : ℂ) ^ (m + 1))) *
          (∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ (m + 1) * z)) *
          ((1 + (q : ℂ) ^ N * z⁻¹) * ∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ m * z⁻¹)) := by
          rw [hshift]
      _ = (1 + (q : ℂ) ^ N * z⁻¹) *
          ((∏ m ∈ Finset.range N, (1 - (q : ℂ) ^ (m + 1))) * (z ^ N)⁻¹ *
            (z ^ N * ((∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ (m + 1) * z)) *
              (∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ m * z⁻¹))))) := by
          have hc : (z ^ N)⁻¹ * z ^ N = 1 := inv_mul_cancel₀ hzN
          linear_combination -((1 + (q : ℂ) ^ N * z⁻¹) *
            (∏ m ∈ Finset.range N, (1 - (q : ℂ) ^ (m + 1))) *
            (∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ (m + 1) * z)) *
            (∏ m ∈ Finset.range N, (1 + (q : ℂ) ^ m * z⁻¹))) * hc
  rw [hQ_eq]
  congr 1
  have htsum_eq : (∑' k : ℤ, (jtpWeight q N k : ℂ) * (q : ℂ) ^ (triZ k) * z ^ k) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (jtpWeight q N k : ℂ) * (q : ℂ) ^ (triZ k) * z ^ k := by
    refine tsum_eq_sum fun k hk => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have : ¬ (|k| ≤ (N : ℤ)) := fun h => by have := abs_le.mp h; omega
    simp [jtpWeight, this]
  rw [htsum_eq]
  have hpoly_sum : (polyR q N).eval z =
      ∑ j ∈ Finset.range (2 * N + 1), (polyR q N).coeff j * z ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (polyR_deg_coeff hq0 N).1)]
  rw [hpoly_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => (j : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
  · intro j1 _ j2 _ h; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨((N : ℤ) + k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    simp only [Finset.mem_range] at hj
    set k : ℤ := (j : ℤ) - (N : ℤ)
    have hk : |k| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hcoeff := polyR_coeff_eq hq0 hq1 N (2 * N - j) (by omega)
    have hsub : 2 * N - (2 * N - j) = j := by omega
    rw [hsub] at hcoeff
    rw [hcoeff, jtpWeight_cast hq0 hq1 N hk]
    have hjk1 : ((N : ℤ) + k).toNat = j := by omega
    have hjk2 : ((N : ℤ) - k).toNat = 2 * N - j := by omega
    rw [hjk1, hjk2]
    have hzpow : (z ^ N)⁻¹ * z ^ j = z ^ k := by
      have : z ^ (j : ℤ) = z ^ j := zpow_natCast z j
      have hN : z ^ (N : ℤ) = z ^ N := zpow_natCast z N
      rw [← this, ← hN, ← zpow_neg, ← zpow_add₀ hz]
      congr 1; omega
    calc
      qPoch q N * (z ^ N)⁻¹ *
          ((q : ℂ) ^ triZ k * (qPoch q (2 * N) / (qPoch q j * qPoch q (2 * N - j))) * z ^ j)
        = (qPoch q N * qPoch q (2 * N) / (qPoch q j * qPoch q (2 * N - j))) *
            (q : ℂ) ^ triZ k * ((z ^ N)⁻¹ * z ^ j) := by ring
      _ = (qPoch q N * qPoch q (2 * N) / (qPoch q j * qPoch q (2 * N - j))) *
            (q : ℂ) ^ triZ k * z ^ k := by rw [hzpow]

private lemma tendsto_prodQ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (prodQ q z) atTop (nhds (partialTheta q z + tailG q z)) := by
  let g : ℤ → ℂ := fun k => (q : ℂ) ^ (triZ k) * z ^ k
  have hg_nat : ∀ n : ℕ, g (n : ℤ) = (q : ℂ) ^ (n * (n + 1) / 2) * z ^ n := by
    intro n; simp only [g, triZ_nat, zpow_natCast]
  have hg_neg : ∀ n : ℕ, g (-(n : ℤ) - 1) = (q : ℂ) ^ (n * (n + 1) / 2) * z⁻¹ ^ (n + 1) := by
    intro n
    have heq : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [g, heq, triZ_neg_succ, zpow_neg, zpow_natCast, inv_pow]
  have hg_neg2 : ∀ n : ℕ, g (-((n : ℤ) + 1)) = (q : ℂ) ^ (n * (n + 1) / 2) * z⁻¹ ^ (n + 1) := by
    intro n; rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring]; exact hg_neg n
  have hsum_g_norm : Summable (fun k : ℤ => ‖g k‖) := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · exact ((summable_partialTheta q hq0 hq1 z).norm).congr fun n => by rw [hg_nat]
    · exact ((summable_tailG q hq0 hq1 z).norm).congr fun n => by rw [hg_neg2]
  have htsum_g : ∑' k : ℤ, g k = partialTheta q z + tailG q z := by
    have hs1 : Summable (fun n : ℕ => g (n : ℤ)) :=
      (summable_partialTheta q hq0 hq1 z).congr fun n => (hg_nat n).symm
    have hs2 : Summable (fun n : ℕ => g (-((n : ℤ) + 1))) :=
      (summable_tailG q hq0 hq1 z).congr fun n => (hg_neg2 n).symm
    rw [tsum_of_nat_of_neg_add_one hs1 hs2]
    rw [show (∑' n : ℕ, g (n : ℤ)) = partialTheta q z from tsum_congr hg_nat,
      show (∑' n : ℕ, g (-((n : ℤ) + 1))) = tailG q z from tsum_congr hg_neg2]
  have ht_sum : Tendsto (fun N : ℕ => ∑' k : ℤ, (jtpWeight q N k : ℂ) * g k) atTop
      (nhds (∑' k : ℤ, g k)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_g_norm (fun k => ?_) ?_
    · have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_jtpWeight hq0 hq1 k)).mul_const (g k)
      simpa using ht
    · refine Eventually.of_forall fun N k => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jtpWeight_bounds hq0 hq1 N k).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (jtpWeight_bounds hq0 hq1 N k).2
  have ht_pref : Tendsto (fun N : ℕ => (1 : ℂ) + (q : ℂ) ^ N * z⁻¹) atTop (nhds 1) := by
    have hq : Tendsto (fun N : ℕ => (q : ℂ) ^ N) atTop (nhds 0) := by
      have := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
      simpa [Function.comp_def, Complex.ofReal_pow] using this
    simpa using tendsto_const_nhds.add (hq.mul_const z⁻¹)
  have ht_prod : Tendsto (fun N : ℕ =>
      (1 + (q : ℂ) ^ N * z⁻¹) * ∑' k : ℤ, (jtpWeight q N k : ℂ) * g k) atTop
      (nhds (1 * (partialTheta q z + tailG q z))) := by
    rw [← htsum_g]; exact ht_pref.mul ht_sum
  rw [one_mul] at ht_prod
  refine ht_prod.congr fun N => ?_
  rw [finite_jtp hq0 hq1 hz N]
  congr 1; congr 1; ext k; simp [g, mul_assoc]

/-! ### Part 3: Termwise norm lower bound on `prodQ` -/

private lemma norm_sq_one_add_ge {w : ℂ} (hw : 0 ≤ w.re) :
    1 + ‖w‖ ^ 2 ≤ ‖(1 : ℂ) + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  nlinarith

private lemma prodQ_norm_sq_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hre : 0 ≤ z.re) (hz : 5 ≤ ‖z‖) (N : ℕ) :
    ∏ m ∈ Finset.range N,
      (1 - q ^ (m + 1)) ^ 2 * (1 + 25 * q ^ (2 * (m + 1))) *
        (1 + (1 / 25 : ℝ) * q ^ (2 * (m + 1))) ≤ ‖prodQ q z N‖ ^ 2 := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hinv_re : 0 ≤ z⁻¹.re := by
    rw [Complex.inv_re]
    exact div_nonneg hre (Complex.normSq_nonneg z)
  have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) + z⁻¹‖ ^ 2 := by
    have := norm_sq_one_add_ge hinv_re
    nlinarith [sq_nonneg ‖z⁻¹‖]
  unfold prodQ
  rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  calc
    ∏ m ∈ Finset.range N,
        (1 - q ^ (m + 1)) ^ 2 * (1 + 25 * q ^ (2 * (m + 1))) *
          (1 + (1 / 25 : ℝ) * q ^ (2 * (m + 1)))
      = 1 * ∏ m ∈ Finset.range N,
          (1 - q ^ (m + 1)) ^ 2 * (1 + 25 * q ^ (2 * (m + 1))) *
            (1 + (1 / 25 : ℝ) * q ^ (2 * (m + 1))) := (one_mul _).symm
    _ ≤ ‖(1 : ℂ) + z⁻¹‖ ^ 2 * ∏ m ∈ Finset.range N,
          ‖(1 - (q : ℂ) ^ (m + 1)) * (1 + (q : ℂ) ^ (m + 1) * z) *
            (1 + (q : ℂ) ^ (m + 1) * z⁻¹)‖ ^ 2 := by
        refine mul_le_mul h1 (Finset.prod_le_prod (fun m _ => ?_) (fun m _ => ?_))
          (Finset.prod_nonneg fun m _ => ?_) (sq_nonneg _)
        · positivity
        · rw [norm_mul, norm_mul, mul_pow, mul_pow]
          have hqpow : 0 ≤ q ^ (m + 1) := pow_nonneg hq0.le _
          have hsub : ‖(1 : ℂ) - (q : ℂ) ^ (m + 1)‖ ^ 2 = (1 - q ^ (m + 1)) ^ 2 := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))]
          have ha : 1 + q ^ (2 * (m + 1)) * ‖z‖ ^ 2 ≤ ‖(1 : ℂ) + (q : ℂ) ^ (m + 1) * z‖ ^ 2 := by
            have h := norm_sq_one_add_ge (w := (q : ℂ) ^ (m + 1) * z) (by
              rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]; exact mul_nonneg hqpow hre)
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
              mul_pow, ← pow_mul, mul_comm (m + 1) 2] at h
            exact h
          have hb : 1 + q ^ (2 * (m + 1)) * ‖z‖⁻¹ ^ 2 ≤ ‖(1 : ℂ) + (q : ℂ) ^ (m + 1) * z⁻¹‖ ^ 2 := by
            have h := norm_sq_one_add_ge (w := (q : ℂ) ^ (m + 1) * z⁻¹) (by
              rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]; exact mul_nonneg hqpow hinv_re)
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
              norm_inv, mul_pow, ← pow_mul, mul_comm (m + 1) 2] at h
            exact h
          have hR : (25 : ℝ) + 1 / 25 ≤ ‖z‖ ^ 2 + ‖z‖⁻¹ ^ 2 := by
            have hR2 : 25 ≤ ‖z‖ ^ 2 := by nlinarith
            have h1R : 1 ≤ 25 * ‖z‖ ^ 2 := by nlinarith
            have hposR : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
            have : (‖z‖ ^ 2 + ‖z‖⁻¹ ^ 2) - (25 + 1 / 25) =
                (‖z‖ ^ 2 - 25) * (25 * ‖z‖ ^ 2 - 1) / (25 * ‖z‖ ^ 2) := by
              field_simp [hz_pos.ne']; ring
            have hnn : 0 ≤ (‖z‖ ^ 2 - 25) * (25 * ‖z‖ ^ 2 - 1) / (25 * ‖z‖ ^ 2) := by positivity
            linarith
          have hab : (1 + 25 * q ^ (2 * (m + 1))) * (1 + (1 / 25 : ℝ) * q ^ (2 * (m + 1))) ≤
              (1 + q ^ (2 * (m + 1)) * ‖z‖ ^ 2) * (1 + q ^ (2 * (m + 1)) * ‖z‖⁻¹ ^ 2) := by
            have hprod1 : ‖z‖ ^ 2 * ‖z‖⁻¹ ^ 2 = 1 := by field_simp [hz_pos.ne']
            have hq2 : 0 ≤ q ^ (2 * (m + 1)) := pow_nonneg hq0.le _
            calc
              (1 + 25 * q ^ (2 * (m + 1))) * (1 + (1 / 25 : ℝ) * q ^ (2 * (m + 1)))
                = 1 + (25 + 1 / 25) * q ^ (2 * (m + 1)) + (q ^ (2 * (m + 1))) ^ 2 := by ring
              _ ≤ 1 + (‖z‖ ^ 2 + ‖z‖⁻¹ ^ 2) * q ^ (2 * (m + 1)) + (q ^ (2 * (m + 1))) ^ 2 := by
                  nlinarith
              _ = (1 + q ^ (2 * (m + 1)) * ‖z‖ ^ 2) * (1 + q ^ (2 * (m + 1)) * ‖z‖⁻¹ ^ 2) := by
                  linear_combination -(q ^ (2 * (m + 1))) ^ 2 * hprod1
          rw [hsub, mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact le_trans hab (mul_le_mul ha hb (by positivity) (by positivity))
        · positivity

/-! ### Part 4: Elementary log-sum lower bound (uniform in `q ∈ (0, 1)`) -/

private lemma sum_neg_log_one_sub_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ m ∈ Finset.range N, (-Real.log (1 - Real.exp (-((m + 1 : ℕ) : ℝ) * a))) ≤
      Real.pi ^ 2 / (6 * a) := by
  have hhas : ∀ m ∈ Finset.range N,
      HasSum (fun k : ℕ => Real.exp (-((m + 1 : ℕ) : ℝ) * a) ^ (k + 1) / ((k : ℝ) + 1))
        (-Real.log (1 - Real.exp (-((m + 1 : ℕ) : ℝ) * a))) := by
    intro m _
    refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (by positivity))
  have hhas_sum : HasSum
      (fun k : ℕ => ∑ m ∈ Finset.range N,
        Real.exp (-((m + 1 : ℕ) : ℝ) * a) ^ (k + 1) / ((k : ℝ) + 1))
      (∑ m ∈ Finset.range N, (-Real.log (1 - Real.exp (-((m + 1 : ℕ) : ℝ) * a)))) :=
    hasSum_sum hhas
  have hterm_le : ∀ k : ℕ,
      (∑ m ∈ Finset.range N, Real.exp (-((m + 1 : ℕ) : ℝ) * a) ^ (k + 1) / ((k : ℝ) + 1)) ≤
        (1 / a) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let r : ℝ := Real.exp (-(((k : ℝ) + 1) * a))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hsum_eq : (∑ m ∈ Finset.range N, Real.exp (-((m + 1 : ℕ) : ℝ) * a) ^ (k + 1) / ((k : ℝ) + 1)) =
        (r / ((k : ℝ) + 1)) * ∑ m ∈ Finset.range N, r ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have : r / ((k : ℝ) + 1) * Real.exp ((m : ℝ) * -(((k : ℝ) + 1) * a)) =
          (r * Real.exp ((m : ℝ) * -(((k : ℝ) + 1) * a))) / ((k : ℝ) + 1) := by ring
      rw [this, ← Real.exp_add]
      congr 2; push_cast; ring
    rw [hsum_eq]
    have hgeom : ∑ m ∈ Finset.range N, r ^ m ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt1.ne]
      have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
      have hr1 : r - 1 ≠ 0 := by linarith
      rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by field_simp [h1r.ne', hr1]; ring,
        inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) h1r.le
    have hkey : r * (1 - r)⁻¹ ≤ 1 / (((k : ℝ) + 1) * a) := by
      have hexp : 1 + ((k : ℝ) + 1) * a ≤ Real.exp (((k : ℝ) + 1) * a) := by
        linarith [Real.add_one_le_exp (((k : ℝ) + 1) * a)]
      have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
      have hre : r * Real.exp (((k : ℝ) + 1) * a) = 1 := by
        dsimp only [r]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hinv : Real.exp (((k : ℝ) + 1) * a) - 1 = (1 - r) / r := by
        field_simp [hr_pos.ne']; linarith
      rw [← div_eq_mul_inv, div_le_div_iff₀ h1r (by positivity)]
      have : ((k : ℝ) + 1) * a ≤ (1 - r) / r := by linarith
      have := (le_div_iff₀ hr_pos).mp this
      linarith
    calc
      (r / ((k : ℝ) + 1)) * ∑ m ∈ Finset.range N, r ^ m
        ≤ (r / ((k : ℝ) + 1)) * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (r * (1 - r)⁻¹) / ((k : ℝ) + 1) := by ring
      _ ≤ (1 / (((k : ℝ) + 1) * a)) / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_right hkey hk_pos.le
      _ = (1 / a) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by push_cast; field_simp [ha.ne', hk_pos.ne']
  have hzeta : HasSum (fun k : ℕ => (1 / a) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) (Real.pi ^ 2 / (6 * a)) := by
    have h0 := hasSum_zeta_two
    have h1 : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
      rw [← hasSum_nat_add_iff' 1] at h0
      simpa using h0
    have h2 := h1.mul_left (1 / a)
    have heq : (1 / a) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / (6 * a) := by ring
    rwa [heq] at h2
  exact hasSum_le hterm_le hhas_sum hzeta

private lemma convex_log_one_add_exp {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (1 + A * Real.exp (-c * t))) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + A * Real.exp (-c * t))
  let f' : ℝ → ℝ := fun t => (-(c * A)) * Real.exp (-c * t) / (1 + A * Real.exp (-c * t))
  let f'' : ℝ → ℝ := fun t => c ^ 2 * A * Real.exp (-c * t) / (1 + A * Real.exp (-c * t)) ^ 2
  have hpos : ∀ t : ℝ, 0 < 1 + A * Real.exp (-c * t) := fun t => by positivity
  have hd1 : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun x => -c * x) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 : HasDerivAt (fun x => 1 + A * Real.exp (-c * x)) ((-(c * A)) * Real.exp (-c * t)) t :=
      (((h1.exp).const_mul A).const_add 1).congr_deriv (by ring)
    exact h2.log (hpos t).ne'
  have hd2 : ∀ t : ℝ, HasDerivAt f' (f'' t) t := by
    intro t
    have h1 : HasDerivAt (fun x => -c * x) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have hnum : HasDerivAt (fun x => (-(c * A)) * Real.exp (-c * x))
        (c ^ 2 * A * Real.exp (-c * t)) t :=
      ((h1.exp).const_mul (-(c * A))).congr_deriv (by ring)
    have hden : HasDerivAt (fun x => 1 + A * Real.exp (-c * x))
        ((-(c * A)) * Real.exp (-c * t)) t :=
      (((h1.exp).const_mul A).const_add 1).congr_deriv (by ring)
    exact (hnum.div hden (hpos t).ne').congr_deriv (by
      dsimp only [f'']; field_simp [(hpos t).ne']; ring)
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun t _ => (hd1 t).continuousAt.continuousWithinAt)
    (fun t _ => (hd1 t).hasDerivWithinAt)
    (fun t _ => (hd2 t).hasDerivWithinAt)
    (fun t _ => by dsimp only [f'']; positivity)

private lemma trapezoid_le_sum {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) (hnn : ∀ t, 0 ≤ f t) (N : ℕ) :
    ∫ t in (0 : ℝ)..(N : ℝ), f t ≤ f 0 / 2 + ∑ m ∈ Finset.range N, f (m + 1 : ℕ) := by
  have hstep : ∀ m : ℕ, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t ≤
      (f m + f (m + 1 : ℕ)) / 2 := by
    intro m
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmono : ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t ≤
        ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ),
          ((1 - (t - (m : ℝ))) * f m + (t - (m : ℝ)) * f (m + 1 : ℕ)) := by
      refine intervalIntegral.integral_mono_on hm_le
        (hcont.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
      intro t ⟨ht1, ht2⟩
      push_cast at ht2
      have h := hconv.2 (Set.mem_univ (m : ℝ)) (Set.mem_univ ((m + 1 : ℕ) : ℝ))
        (by linarith : 0 ≤ 1 - (t - (m : ℝ))) (by linarith : 0 ≤ t - (m : ℝ)) (by ring)
      simp only [smul_eq_mul] at h
      have heq : (1 - (t - (m : ℝ))) * (m : ℝ) + (t - (m : ℝ)) * ((m + 1 : ℕ) : ℝ) = t := by
        push_cast; ring
      rwa [heq] at h
    have heval : ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ),
        ((1 - (t - (m : ℝ))) * f m + (t - (m : ℝ)) * f (m + 1 : ℕ)) =
        (f m + f (m + 1 : ℕ)) / 2 := by
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right (fun u => 1 - u) (m : ℝ),
        intervalIntegral.integral_comp_sub_right (fun u => u) (m : ℝ)]
      have hsub1 : (m : ℝ) - (m : ℝ) = 0 := sub_self _
      have hsub2 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [hsub1, hsub2,
        intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      norm_num; ring
    linarith
  have hsum_int : ∫ t in (0 : ℝ)..(N : ℝ), f t =
      ∑ m ∈ Finset.range N, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsum_int]
  have hle : ∑ m ∈ Finset.range N, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t ≤
      ∑ m ∈ Finset.range N, (f m + f (m + 1 : ℕ)) / 2 :=
    Finset.sum_le_sum fun m _ => hstep m
  have htele : ∑ m ∈ Finset.range N, (f m + f (m + 1 : ℕ)) / 2 ≤
      f 0 / 2 + ∑ m ∈ Finset.range N, f (m + 1 : ℕ) := by
    induction N with
    | zero => simp; linarith [hnn 0]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      cases N with
      | zero => simp; linarith [hnn 1]
      | succ N' =>
        have hsum_eq : ∀ K : ℕ,
            ∑ m ∈ Finset.range (K + 1), (f m + f (m + 1 : ℕ)) / 2 =
              f 0 / 2 + (∑ m ∈ Finset.range K, f (m + 1 : ℕ)) + f (K + 1 : ℕ) / 2 := by
          intro K
          induction K with
          | zero => simp; ring
          | succ K ihK =>
            rw [Finset.sum_range_succ, ihK, Finset.sum_range_succ]
            ring
        have h1 := hsum_eq (N' + 1)
        rw [Finset.sum_range_succ] at h1
        have hnn_last := hnn (N' + 2 : ℕ)
        linarith
  linarith

private lemma log_one_add_ge_sub_sq {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let h : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have h0 : h 0 = 0 := by simp [h]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt h (t ^ 2 / (1 + t)) t := by
    intro t ht
    have h1t : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have hd1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1t.ne'
      simpa using this
    have hd2 : HasDerivAt (fun u => u - u ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
      exact (hasDerivAt_id t).sub hsq
    exact (hd1.sub hd2).congr_deriv (by field_simp [h1t.ne']; ring)
  have hmono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        positivity)
  have hge := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  rw [h0] at hge
  dsimp only [h] at hge
  linarith

private lemma integral_g_lower {L : ℝ} (hL : 2 * Real.log 25 ≤ L) :
    Real.log 25 ^ 2 / 2 + 2 * (3 / 4 - Real.exp (-(L - Real.log 25)) +
        (1 / 4) * Real.exp (-2 * (L - Real.log 25))) ≤
      ∫ u in (0 : ℝ)..L,
        (Real.log (1 + 25 * Real.exp (-u)) + Real.log (1 + (1 / 25 : ℝ) * Real.exp (-u))) := by
  set c := Real.log 25
  have hc_pos : 0 < c := Real.log_pos (by norm_num)
  have hexpc : Real.exp c = 25 := Real.exp_log (by norm_num)
  have hexpnc : Real.exp (-c) = 1 / 25 := by rw [Real.exp_neg, hexpc, one_div]
  have hcont1 : Continuous (fun u : ℝ => Real.log (1 + 25 * Real.exp (-u))) := by
    refine Continuous.log (by fun_prop) fun u => by positivity
  have hcont2 : Continuous (fun u : ℝ => Real.log (1 + (1 / 25 : ℝ) * Real.exp (-u))) := by
    refine Continuous.log (by fun_prop) fun u => by positivity
  have hcont0 : Continuous (fun v : ℝ => Real.log (1 + Real.exp (-v))) := by
    refine Continuous.log (by fun_prop) fun v => by positivity
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hsplit : ∫ u in (0 : ℝ)..L, Real.log (1 + 25 * Real.exp (-u)) =
      (∫ u in (0 : ℝ)..c, Real.log (1 + 25 * Real.exp (-u))) +
        ∫ u in c..L, Real.log (1 + 25 * Real.exp (-u)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont1.intervalIntegrable _ _) (hcont1.intervalIntegrable _ _)).symm
  have hpart1 : ∫ u in (0 : ℝ)..c, Real.log (1 + 25 * Real.exp (-u)) =
      c ^ 2 / 2 + ∫ v in (0 : ℝ)..c, Real.log (1 + Real.exp (-v)) := by
    have heq : ∀ u : ℝ, Real.log (1 + 25 * Real.exp (-u)) =
        (c - u) + Real.log (1 + Real.exp (-(c - u))) := by
      intro u
      have harg : 1 + 25 * Real.exp (-u) = Real.exp (c - u) * (1 + Real.exp (-(c - u))) := by
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Real.exp_sub, hexpc, Real.exp_neg, div_eq_mul_inv]
        ring
      rw [harg, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    simp_rw [heq]
    have hca : Continuous (fun u : ℝ => c - u) := by fun_prop
    have hcb : Continuous (fun u : ℝ => Real.log (1 + Real.exp (-(c - u)))) := hcont0.comp hca
    rw [intervalIntegral.integral_add (hca.intervalIntegrable _ _) (hcb.intervalIntegrable _ _),
      intervalIntegral.integral_sub (f := fun _ : ℝ => c) (g := fun x : ℝ => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id,
      intervalIntegral.integral_comp_sub_left (fun v => Real.log (1 + Real.exp (-v))) c]
    simp only [sub_self, sub_zero, smul_eq_mul]
    ring
  have hpart2 : ∫ u in c..L, Real.log (1 + 25 * Real.exp (-u)) =
      ∫ v in (0 : ℝ)..(L - c), Real.log (1 + Real.exp (-v)) := by
    have heq : ∀ u : ℝ, Real.log (1 + 25 * Real.exp (-u)) = Real.log (1 + Real.exp (-(u - c))) := by
      intro u; congr 2; rw [neg_sub, Real.exp_sub, hexpc, Real.exp_neg, div_eq_mul_inv]
    simp_rw [heq]
    rw [intervalIntegral.integral_comp_sub_right (fun v => Real.log (1 + Real.exp (-v))) c,
      sub_self]
  have hpart3 : ∫ u in (0 : ℝ)..L, Real.log (1 + (1 / 25 : ℝ) * Real.exp (-u)) =
      ∫ v in c..(L + c), Real.log (1 + Real.exp (-v)) := by
    have heq : ∀ u : ℝ, Real.log (1 + (1 / 25 : ℝ) * Real.exp (-u)) =
        Real.log (1 + Real.exp (-(u + c))) := by
      intro u; congr 2; rw [neg_add, Real.exp_add, hexpnc]; ring
    simp_rw [heq]
    rw [intervalIntegral.integral_comp_add_right (fun v => Real.log (1 + Real.exp (-v))) c,
      zero_add]
  have hcombine : (∫ v in (0 : ℝ)..c, Real.log (1 + Real.exp (-v))) +
      (∫ v in c..(L + c), Real.log (1 + Real.exp (-v))) =
      ∫ v in (0 : ℝ)..(L + c), Real.log (1 + Real.exp (-v)) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont0.intervalIntegrable _ _) (hcont0.intervalIntegrable _ _)
  have hmono_M : ∫ v in (0 : ℝ)..(L - c), Real.log (1 + Real.exp (-v)) ≤
      ∫ v in (0 : ℝ)..(L + c), Real.log (1 + Real.exp (-v)) := by
    have hsplit2 : ∫ v in (0 : ℝ)..(L + c), Real.log (1 + Real.exp (-v)) =
        (∫ v in (0 : ℝ)..(L - c), Real.log (1 + Real.exp (-v))) +
          ∫ v in (L - c)..(L + c), Real.log (1 + Real.exp (-v)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont0.intervalIntegrable _ _) (hcont0.intervalIntegrable _ _)).symm
    rw [hsplit2]
    have hnn : 0 ≤ ∫ v in (L - c)..(L + c), Real.log (1 + Real.exp (-v)) :=
      intervalIntegral.integral_nonneg (by linarith) fun v _ =>
        Real.log_nonneg (by linarith [Real.exp_pos (-v)])
    linarith
  have hlow_M : 3 / 4 - Real.exp (-(L - c)) + (1 / 4) * Real.exp (-2 * (L - c)) ≤
      ∫ v in (0 : ℝ)..(L - c), Real.log (1 + Real.exp (-v)) := by
    have hM0 : 0 ≤ L - c := by linarith
    have hce : Continuous (fun v : ℝ => Real.exp (-v) - Real.exp (-v) ^ 2 / 2) := by fun_prop
    have hle : ∫ v in (0 : ℝ)..(L - c), (Real.exp (-v) - Real.exp (-v) ^ 2 / 2) ≤
        ∫ v in (0 : ℝ)..(L - c), Real.log (1 + Real.exp (-v)) :=
      intervalIntegral.integral_mono_on hM0
        (hce.intervalIntegrable _ _)
        (hcont0.intervalIntegrable _ _)
        (fun v _ => log_one_add_ge_sub_sq (Real.exp_pos _).le)
    have heval : ∫ v in (0 : ℝ)..(L - c), (Real.exp (-v) - Real.exp (-v) ^ 2 / 2) =
        3 / 4 - Real.exp (-(L - c)) + (1 / 4) * Real.exp (-2 * (L - c)) := by
      have hFTC : ∀ b : ℝ, ∫ v in (0 : ℝ)..b, (Real.exp (-v) - Real.exp (-v) ^ 2 / 2) =
          (-Real.exp (-b) + Real.exp (-2 * b) / 4) - (-Real.exp (-0) + Real.exp (-2 * 0) / 4) := by
        intro b
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u => -Real.exp (-u) + Real.exp (-2 * u) / 4) (fun x _ => ?_)
          (hce.intervalIntegrable _ _)
        have hd1 : HasDerivAt (fun u => -Real.exp (-u)) (Real.exp (-x)) x :=
          (((hasDerivAt_id x).neg.exp).neg).congr_deriv (by dsimp only [Pi.neg_apply, id_eq]; ring)
        have hd2 : HasDerivAt (fun u => Real.exp (-2 * u) / 4) (-(Real.exp (-x) ^ 2 / 2)) x := by
          have hmul : HasDerivAt (fun u => -2 * u) (-2) x := by
            simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
          exact ((hmul.exp).div_const 4).congr_deriv (by rw [sq, ← Real.exp_add]; ring_nf)
        exact (hd1.add hd2).congr_deriv (by ring)
      rw [hFTC (L - c)]
      simp only [neg_zero, mul_zero, Real.exp_zero]
      ring
    linarith
  rw [hsplit, hpart1, hpart2, hpart3]
  linarith

private lemma log_five_sq_add_gt : Real.pi ^ 2 / 3 < Real.log 5 ^ 2 + 3 / 4 := by
  have he8 : Real.exp 8 < (5 : ℝ) ^ 5 := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc
      (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ < (5 : ℝ) ^ 5 := by norm_num
  have hlog5 : (8 / 5 : ℝ) < Real.log 5 := by
    have h := Real.log_lt_log (Real.exp_pos 8) he8
    rw [Real.log_exp, Real.log_pow] at h
    push_cast at h
    linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  nlinarith

private lemma norm_lt_five_of_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hre : 0 ≤ z.re) (hzero : partialTheta q z = 0) : ‖z‖ < 5 := by
  by_contra hge
  push Not at hge
  have hz_ne : z ≠ 0 := by intro h; subst h; norm_num at hge
  set a := -Real.log q
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hq_exp : q = Real.exp (-a) := by simp [a, Real.exp_log hq0]
  let g1 : ℝ → ℝ := fun t => Real.log (1 + 25 * Real.exp (-2 * a * t))
  let g2 : ℝ → ℝ := fun t => Real.log (1 + (1 / 25 : ℝ) * Real.exp (-2 * a * t))
  let g : ℝ → ℝ := fun t => g1 t + g2 t
  have hconv_g : ConvexOn ℝ Set.univ g := by
    have h1 := convex_log_one_add_exp (A := 25) (c := 2 * a) (by norm_num) (by positivity)
    have h2 := convex_log_one_add_exp (A := 1 / 25) (c := 2 * a) (by norm_num) (by positivity)
    have h1' : ConvexOn ℝ Set.univ g1 := by
      convert h1 using 1; ext t; dsimp only [g1]; ring_nf
    have h2' : ConvexOn ℝ Set.univ g2 := by
      convert h2 using 1; ext t; dsimp only [g2]; ring_nf
    exact h1'.add h2'
  have hcont_g : Continuous g := by
    refine Continuous.add (Continuous.log (by fun_prop) fun t => by positivity)
      (Continuous.log (by fun_prop) fun t => by positivity)
  have hnn_g : ∀ t, 0 ≤ g t := fun t =>
    add_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-2 * a * t)]))
      (Real.log_nonneg (by linarith [Real.exp_pos (-2 * a * t)]))
  have hg0 : g 0 / 2 = Real.log (26 / 5) := by
    dsimp only [g, g1, g2]
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [← Real.log_mul (by norm_num) (by norm_num),
      show (1 + 25 : ℝ) * (1 + 1 / 25) = (26 / 5 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hlog_Q_ge : ∀ N : ℕ, 2 * Real.log 25 ≤ 2 * a * (N : ℝ) →
      (Real.log 5 ^ 2 + 3 / 4 - Real.pi ^ 2 / 3 -
          Real.exp (-(2 * a * (N : ℝ) - Real.log 25)) +
          (1 / 4) * Real.exp (-2 * (2 * a * (N : ℝ) - Real.log 25))) / a - Real.log (26 / 5) ≤
        Real.log (‖prodQ q z N‖ ^ 2) := by
    intro N hLN
    have hprod_pos : 0 < ∏ m ∈ Finset.range N,
        (1 - q ^ (m + 1)) ^ 2 * (1 + 25 * q ^ (2 * (m + 1))) *
          (1 + (1 / 25 : ℝ) * q ^ (2 * (m + 1))) :=
      Finset.prod_pos fun m _ => by
        have hlt : q ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)
        positivity
    have hlog_le : Real.log (∏ m ∈ Finset.range N,
        (1 - q ^ (m + 1)) ^ 2 * (1 + 25 * q ^ (2 * (m + 1))) *
          (1 + (1 / 25 : ℝ) * q ^ (2 * (m + 1)))) ≤ Real.log (‖prodQ q z N‖ ^ 2) :=
      Real.log_le_log hprod_pos (prodQ_norm_sq_ge hq0 hq1 hre hge N)
    have hlog_sum : Real.log (∏ m ∈ Finset.range N,
        (1 - q ^ (m + 1)) ^ 2 * (1 + 25 * q ^ (2 * (m + 1))) *
          (1 + (1 / 25 : ℝ) * q ^ (2 * (m + 1)))) =
        -2 * (∑ m ∈ Finset.range N, (-Real.log (1 - Real.exp (-((m + 1 : ℕ) : ℝ) * a)))) +
          ∑ m ∈ Finset.range N, g (m + 1 : ℕ) := by
      rw [Real.log_prod fun m _ => by
        have hlt : q ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)
        positivity]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hlt : q ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hq1m : q ^ (m + 1) = Real.exp (-((m + 1 : ℕ) : ℝ) * a) := by
        rw [hq_exp, ← Real.exp_nat_mul]; congr 1; ring
      have hq2m : q ^ (2 * (m + 1)) = Real.exp (-2 * a * ((m + 1 : ℕ) : ℝ)) := by
        rw [hq_exp, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hq1m, hq2m]
      dsimp only [g, g1, g2]
      push_cast; ring
    have hneg := sum_neg_log_one_sub_le ha N
    have htrap := trapezoid_le_sum hconv_g hcont_g hnn_g N
    rw [hg0] at htrap
    have hsub : ∫ t in (0 : ℝ)..(N : ℝ), g t =
        (2 * a)⁻¹ * ∫ u in (0 : ℝ)..(2 * a * (N : ℝ)),
          (Real.log (1 + 25 * Real.exp (-u)) + Real.log (1 + (1 / 25 : ℝ) * Real.exp (-u))) := by
      have := intervalIntegral.integral_comp_mul_left
        (fun u => Real.log (1 + 25 * Real.exp (-u)) + Real.log (1 + (1 / 25 : ℝ) * Real.exp (-u)))
        (a := (0 : ℝ)) (b := (N : ℝ)) (c := 2 * a) (by positivity)
      simp only [mul_zero, smul_eq_mul] at this
      convert this using 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [g, g1, g2]; congr 3 <;> ring_nf
    have hint := integral_g_lower hLN
    have hlog25 : Real.log 25 = 2 * Real.log 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hcomb : (Real.log 5 ^ 2 + 3 / 4 - Real.exp (-(2 * a * (N : ℝ) - Real.log 25)) +
          (1 / 4) * Real.exp (-2 * (2 * a * (N : ℝ) - Real.log 25))) / a ≤
        ∫ t in (0 : ℝ)..(N : ℝ), g t := by
      rw [hsub]
      have h2a : 0 < 2 * a := by positivity
      have := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2a.le)
      refine le_trans (le_of_eq ?_) this
      rw [hlog25]
      field_simp [ha.ne']; ring
    have hneg2 : -(Real.pi ^ 2 / 3) / a ≤
        -2 * ∑ m ∈ Finset.range N, (-Real.log (1 - Real.exp (-((m + 1 : ℕ) : ℝ) * a))) := by
      have : -2 * (Real.pi ^ 2 / (6 * a)) = -(Real.pi ^ 2 / 3) / a := by field_simp [ha.ne']; ring
      linarith
    have hrhs_eq : (Real.log 5 ^ 2 + 3 / 4 - Real.pi ^ 2 / 3 -
          Real.exp (-(2 * a * (N : ℝ) - Real.log 25)) +
          (1 / 4) * Real.exp (-2 * (2 * a * (N : ℝ) - Real.log 25))) / a =
        -(Real.pi ^ 2 / 3) / a +
          (Real.log 5 ^ 2 + 3 / 4 - Real.exp (-(2 * a * (N : ℝ) - Real.log 25)) +
            (1 / 4) * Real.exp (-2 * (2 * a * (N : ℝ) - Real.log 25))) / a := by ring
    linarith
  have hQ_ge_exp : ∀ᶠ N : ℕ in atTop,
      Real.exp (-Real.log (26 / 5)) ≤ ‖prodQ q z N‖ ^ 2 := by
    have hC : 0 < Real.log 5 ^ 2 + 3 / 4 - Real.pi ^ 2 / 3 := sub_pos.mpr log_five_sq_add_gt
    have ht_lin : Tendsto (fun N : ℕ => 2 * a * (N : ℝ) - Real.log 25) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds
    have ht_exp1 : Tendsto (fun N : ℕ => Real.exp (-(2 * a * (N : ℝ) - Real.log 25))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht_lin)
    have hev1 : ∀ᶠ N : ℕ in atTop, 2 * Real.log 25 ≤ 2 * a * (N : ℝ) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).eventually
        (eventually_ge_atTop (2 * Real.log 25))
    have hev2 : ∀ᶠ N : ℕ in atTop,
        Real.exp (-(2 * a * (N : ℝ) - Real.log 25)) ≤ Real.log 5 ^ 2 + 3 / 4 - Real.pi ^ 2 / 3 :=
      (tendsto_order.mp ht_exp1).2 _ hC |>.mono fun _ h => h.le
    filter_upwards [hev1, hev2] with N h1 h2
    have hlog := hlog_Q_ge N h1
    have hfrac_nn : 0 ≤ (Real.log 5 ^ 2 + 3 / 4 - Real.pi ^ 2 / 3 -
        Real.exp (-(2 * a * (N : ℝ) - Real.log 25)) +
        (1 / 4) * Real.exp (-2 * (2 * a * (N : ℝ) - Real.log 25))) / a := by
      refine div_nonneg ?_ ha.le
      linarith [Real.exp_pos (-2 * (2 * a * (N : ℝ) - Real.log 25))]
    have hposQ : 0 < ‖prodQ q z N‖ ^ 2 := by
      have hprod_pos : 0 < ∏ m ∈ Finset.range N,
          (1 - q ^ (m + 1)) ^ 2 * (1 + 25 * q ^ (2 * (m + 1))) *
            (1 + (1 / 25 : ℝ) * q ^ (2 * (m + 1))) :=
        Finset.prod_pos fun m _ => by
          have hlt : q ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)
          positivity
      exact lt_of_lt_of_le hprod_pos (prodQ_norm_sq_ge hq0 hq1 hre hge N)
    calc
      Real.exp (-Real.log (26 / 5)) ≤ Real.exp (Real.log (‖prodQ q z N‖ ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = ‖prodQ q z N‖ ^ 2 := Real.exp_log hposQ
  have ht_norm_sq : Tendsto (fun N : ℕ => ‖prodQ q z N‖ ^ 2) atTop
      (nhds (‖partialTheta q z + tailG q z‖ ^ 2)) :=
    ((tendsto_prodQ hq0 hq1 hz_ne).norm).pow 2
  have hlim_ge : Real.exp (-Real.log (26 / 5)) ≤ ‖partialTheta q z + tailG q z‖ ^ 2 :=
    ge_of_tendsto ht_norm_sq hQ_ge_exp
  rw [Real.exp_neg, Real.exp_log (by norm_num), hzero, zero_add] at hlim_ge
  have hG : ‖tailG q z‖ ≤ 1 / 4 := norm_tailG_le hq0 hq1 hge
  have hG2 : ‖tailG q z‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg (tailG q z)]
  norm_num at hlim_ge hG2
  linarith

private theorem main_proof : type_of% @OMA.S_arxiv_2501_15866.main := by
  intro q hq0 hq1 z him hre hzero
  exact ⟨one_lt_norm_of_zero hq0 hq1 him hzero, norm_lt_five_of_zero hq0 hq1 hre hzero⟩

end OMA.P_arxiv_2501_15866

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15866.main :=
  OMA.P_arxiv_2501_15866.main_proof
