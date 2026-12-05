import OMAStatements.S_mo_455929

/-!
# Proof for MathOverflow 455929

Constructs an explicit zero-diffusion ODE counterexample on `[0, 1]` where globally
Lipschitz drifts `bN n` converge uniformly on compact sets to `b`, yet the exact
solutions `Y n t = (1 - (1 - (n + 2)⁻¹) * t)⁻¹ - 1` satisfy `Y n 1 = n + 1 → ∞`.
-/

open Filter Topology
open scoped NNReal

private noncomputable def cexA (n : ℕ) : ℝ :=
  1 - 1 / ((n : ℝ) + 2)

private noncomputable def cexB (y : ℝ) : ℝ :=
  (max y 0 + 1) ^ 2

private noncomputable def cexBN (n : ℕ) (y : ℝ) : ℝ :=
  cexA n * (min (max y 0) ((n : ℝ) + 1) + 1) ^ 2

private noncomputable def cexY (n : ℕ) (t : ℝ) : ℝ :=
  (1 - cexA n * t)⁻¹ - 1

private lemma cexA_pos (n : ℕ) : 0 < cexA n := by
  unfold cexA
  have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

private lemma cexA_lt_one (n : ℕ) : cexA n < 1 := by
  unfold cexA
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
    calc y ≤ y - x := by linarith
      _ ≤ |y - x| := le_abs_self _
      _ = |x - y| := abs_sub_comm _ _
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
    calc x ≤ x - y := by linarith
      _ ≤ |x - y| := le_abs_self _
  · simp [max_eq_left hx, max_eq_left hy]

private lemma abs_min_const_sub_le (u v M : ℝ) : |min u M - min v M| ≤ |u - v| := by
  rcases le_total u M with hu | hu <;> rcases le_total v M with hv | hv
  · simp [min_eq_left hu, min_eq_left hv]
  · rw [min_eq_left hu, min_eq_right hv]
    have hnonpos : u - M ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    calc -(u - M) = M - u := by ring
      _ ≤ v - u := by linarith
      _ ≤ |v - u| := le_abs_self _
      _ = |u - v| := abs_sub_comm _ _
  · rw [min_eq_right hu, min_eq_left hv]
    have hnonneg : 0 ≤ M - v := by linarith
    rw [abs_of_nonneg hnonneg]
    calc M - v ≤ u - v := by linarith
      _ ≤ |u - v| := le_abs_self _
  · simp [min_eq_right hu, min_eq_right hv]

private noncomputable def cexK (n : ℕ) : ℝ≥0 :=
  ⟨2 * ((n : ℝ) + 2), by positivity⟩

private lemma cexBN_lipschitz (n : ℕ) :
    LipschitzWith (cexK n) (cexBN n) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  let u := min (max x 0) ((n : ℝ) + 1) + 1
  let v := min (max y 0) ((n : ℝ) + 1) + 1
  have hu_nonneg : 0 ≤ u := by
    have : 0 ≤ min (max x 0) ((n : ℝ) + 1) := le_min (le_max_right _ _) (by positivity)
    dsimp [u]
    linarith
  have hv_nonneg : 0 ≤ v := by
    have : 0 ≤ min (max y 0) ((n : ℝ) + 1) := le_min (le_max_right _ _) (by positivity)
    dsimp [v]
    linarith
  have hu_le : u ≤ (n : ℝ) + 2 := by
    have : min (max x 0) ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := min_le_right _ _
    dsimp [u]
    linarith
  have hv_le : v ≤ (n : ℝ) + 2 := by
    have : min (max y 0) ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := min_le_right _ _
    dsimp [v]
    linarith
  have huv_sub : |u - v| ≤ |x - y| := by
    calc |u - v| = |min (max x 0) ((n : ℝ) + 1) - min (max y 0) ((n : ℝ) + 1)| := by
          dsimp [u, v]; ring_nf
      _ ≤ |max x 0 - max y 0| := abs_min_const_sub_le _ _ _
      _ ≤ |x - y| := abs_max_zero_sub_le _ _
  have ha_le : |cexA n| ≤ 1 := by
    rw [abs_of_pos (cexA_pos n)]
    exact (cexA_lt_one n).le
  have huv_sum : |u + v| ≤ 2 * ((n : ℝ) + 2) := by
    rw [abs_of_nonneg (add_nonneg hu_nonneg hv_nonneg)]
    linarith
  calc |cexBN n x - cexBN n y|
      = |cexA n * u ^ 2 - cexA n * v ^ 2| := rfl
    _ = |cexA n * ((u + v) * (u - v))| := by congr 1; ring
    _ = |cexA n| * |u + v| * |u - v| := by simp [abs_mul, mul_assoc]
    _ ≤ 1 * (2 * ((n : ℝ) + 2)) * |x - y| := by
        refine mul_le_mul (mul_le_mul ha_le huv_sum (abs_nonneg _) (by positivity))
          huv_sub (abs_nonneg _) (by positivity)
    _ = (cexK n : ℝ) * |x - y| := by rw [one_mul]; rfl

private lemma cexBN_tendstoUniformlyOn (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn cexBN cexB atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max r 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hK_le : ∀ y ∈ K, |y| ≤ R := fun y hy => by
    have hmem := hr hy
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem.trans (le_max_left _ _)
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (show 0 < ε / ((R + 1) ^ 2 + 1) by positivity)
  let N : ℕ := max N0 (Nat.ceil R)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn y hy => ?_⟩
  have hn_R : R ≤ (n : ℝ) := by
    have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have hnat : (Nat.ceil R : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    exact hceil.trans hnat
  have hmax_le : max y 0 ≤ (n : ℝ) + 1 := by
    have hyR : y ≤ R := (le_abs_self y).trans (hK_le y hy)
    exact max_le (by linarith) (by positivity)
  have hmin_eq : min (max y 0) ((n : ℝ) + 1) = max y 0 := min_eq_left hmax_le
  have hdiff : dist (cexB y) (cexBN n y) = (1 / ((n : ℝ) + 2)) * (max y 0 + 1) ^ 2 := by
    rw [Real.dist_eq]
    unfold cexB cexBN cexA
    rw [hmin_eq]
    have hfac : (max y 0 + 1) ^ 2 - (1 - 1 / ((n : ℝ) + 2)) * (max y 0 + 1) ^ 2 =
        (1 / ((n : ℝ) + 2)) * (max y 0 + 1) ^ 2 := by ring
    rw [hfac, abs_of_nonneg (by positivity)]
  rw [hdiff]
  have hinv_lt : 1 / ((n : ℝ) + 2) < ε / ((R + 1) ^ 2 + 1) := by
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((N0 : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hnat : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
      linarith
    exact h1.trans_lt hN0
  have hsq_le : (max y 0 + 1) ^ 2 ≤ (R + 1) ^ 2 := by
    have h1 : 0 ≤ max y 0 + 1 := by positivity
    have h2 : max y 0 + 1 ≤ R + 1 := by
      have hyR : y ≤ R := (le_abs_self y).trans (hK_le y hy)
      linarith [max_le hyR hR_nonneg]
    exact pow_le_pow_left₀ h1 h2 2
  calc (1 / ((n : ℝ) + 2)) * (max y 0 + 1) ^ 2
      ≤ (1 / ((n : ℝ) + 2)) * ((R + 1) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ < (ε / ((R + 1) ^ 2 + 1)) * ((R + 1) ^ 2 + 1) :=
        mul_lt_mul_of_pos_right hinv_lt (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma cexY_solves (n : ℕ) :
    cexY n 0 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (cexY n) (cexBN n (cexY n t)) (Set.Icc 0 1) t := by
  refine ⟨by simp [cexY], fun t ht => ?_⟩
  have hden_ge : 1 / ((n : ℝ) + 2) ≤ 1 - cexA n * t := by
    have h1 : cexA n * t ≤ cexA n := mul_le_of_le_one_right (cexA_pos n).le ht.2
    unfold cexA at h1 ⊢
    linarith
  have hden_pos : 0 < 1 - cexA n * t := lt_of_lt_of_le (by positivity) hden_ge
  have hden_le : 1 - cexA n * t ≤ 1 := by
    have h1 : 0 ≤ cexA n * t := mul_nonneg (cexA_pos n).le ht.1
    linarith
  have hY_nonneg : 0 ≤ cexY n t := by
    unfold cexY
    have hinv : 1 ≤ (1 - cexA n * t)⁻¹ := one_le_inv₀ hden_pos |>.mpr hden_le
    linarith
  have hY_le : cexY n t ≤ (n : ℝ) + 1 := by
    unfold cexY
    have hinv : (1 - cexA n * t)⁻¹ ≤ (n : ℝ) + 2 := by
      have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)) hden_ge
      simpa using this
    linarith
  have hmin : min (max (cexY n t) 0) ((n : ℝ) + 1) = cexY n t := by
    rw [max_eq_left hY_nonneg, min_eq_left hY_le]
  have hBN : cexBN n (cexY n t) = cexA n / (1 - cexA n * t) ^ 2 := by
    unfold cexBN
    rw [hmin]
    unfold cexY
    rw [sub_add_cancel, inv_pow, div_eq_mul_inv]
  rw [hBN]
  have hlin : HasDerivAt (fun s : ℝ => 1 - cexA n * s) (-cexA n) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul (cexA n))
  have hinv := hlin.inv hden_pos.ne'
  have hsub := hinv.sub_const 1
  have hderiv_eq : -(-cexA n) / (1 - cexA n * t) ^ 2 = cexA n / (1 - cexA n * t) ^ 2 := by
    ring
  rw [hderiv_eq] at hsub
  exact hsub.hasDerivWithinAt

/-- Concrete counterexample showing local uniform convergence of Lipschitz drifts does not imply
convergence of ODE solutions on `[0, 1]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_455929.main := by
  refine ⟨cexB, cexBN, cexY, ?_, cexBN_tendstoUniformlyOn, cexY_solves, ?_⟩
  · exact fun n => ⟨cexK n, cexBN_lipschitz n⟩
  · rintro ⟨y, hy⟩
    rw [Metric.tendsto_atTop] at hy
    obtain ⟨N, hN⟩ := hy 1 (by norm_num)
    let n : ℕ := max N (Nat.ceil y + 1)
    have h1 := hN n (le_max_left _ _)
    rw [Real.dist_eq] at h1
    have hYn : cexY n 1 = (n : ℝ) + 1 := by
      unfold cexY cexA
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [hYn] at h1
    have hy_le : y ≤ (n : ℝ) := by
      have hc : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
      have hn : (Nat.ceil y : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_max_right N (Nat.ceil y + 1))
      linarith
    linarith [le_abs_self ((n : ℝ) + 1 - y)]
