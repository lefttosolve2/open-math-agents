import OMAStatements.S_mo_180419

-- Credit: @Oceanswave
/-! Disproof of `mo-180419`: on separable `ℓ²(ℕ, ℂ)`, diagonal Hilbert-Schmidt `C = diag((1/2)^n)` and rank-1 positive `A = ⟨v, ·⟩ v` (`v_n = (2/3)^n`) violate `‖C A e_n‖ ≤ M ‖C e_n‖`. -/

open scoped InnerProductSpace

private noncomputable abbrev l2C := lp (fun _ : ℕ => ℂ) 2

private lemma two_toReal_pos : (0 : ℝ) < (2 : ENNReal).toReal := by
  norm_num

private lemma two_ne_top : (2 : ENNReal) ≠ ⊤ := by
  norm_num

private lemma two_pos_enn : (0 : ENNReal) < 2 := by
  norm_num

private lemma pow_four_thirds_ge (n : ℕ) : 1 + (n : ℝ) / 3 ≤ (4 / 3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma l2C_separable : TopologicalSpace.SeparableSpace l2C := by
  let mkC : ℚ × ℚ → ℂ := fun ab => ((ab.1 : ℝ) : ℂ) + ((ab.2 : ℝ) : ℂ) * Complex.I
  let emb : (ℕ →₀ ℚ × ℚ) → l2C := fun q => q.sum fun n ab => lp.single 2 n (mkC ab)
  refine ⟨⟨Set.range emb, Set.countable_range emb, ?_⟩⟩
  rw [Metric.dense_iff]
  intro f ε hε
  have hsum : HasSum (fun n : ℕ => lp.single 2 n (f n)) f := lp.hasSum_single two_ne_top f
  have htend := Metric.tendsto_atTop.mp hsum.tendsto_sum_nat (ε / 2) (half_pos hε)
  rcases htend with ⟨N, hN⟩
  have hdist1 : ‖(∑ n ∈ Finset.range N, lp.single 2 n (f n)) - f‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hN N le_rfl
  have hδ : 0 < ε / (4 * ((N : ℝ) + 1)) := by positivity
  have hrat : ∀ n : ℕ, ∃ ab : ℚ × ℚ,
      |(ab.1 : ℝ) - (f n).re| < ε / (4 * ((N : ℝ) + 1)) ∧
      |(ab.2 : ℝ) - (f n).im| < ε / (4 * ((N : ℝ) + 1)) := by
    intro n
    rcases exists_rat_btwn (sub_lt_self (f n).re hδ) with ⟨a, ha1, ha2⟩
    rcases exists_rat_btwn (sub_lt_self (f n).im hδ) with ⟨b, hb1, hb2⟩
    refine ⟨(a, b), abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose g hg using hrat
  let q : ℕ →₀ ℚ × ℚ :=
    Finset.sum (Finset.range N) fun n => Finsupp.single n (g n)
  have hq_emb : emb q = ∑ n ∈ Finset.range N, lp.single 2 n (mkC (g n)) := by
    dsimp only [emb, q]
    rw [← Finsupp.sum_finsetSum_index (fun _ => by simp [mkC]) (fun _ _ _ => by
      rw [← lp.single_add]
      congr 1
      simp only [mkC, Prod.fst_add, Prod.snd_add, Rat.cast_add, Complex.ofReal_add]
      ring)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.sum_single_index (by simp [mkC])]
  have hdist2 : ‖emb q - ∑ n ∈ Finset.range N, lp.single 2 n (f n)‖ < ε / 2 := by
    rw [hq_emb, ← Finset.sum_sub_distrib]
    have hstep : ‖∑ n ∈ Finset.range N,
        ((lp.single 2 n (mkC (g n)) : l2C) - (lp.single 2 n (f n) : l2C))‖ ≤
        ∑ n ∈ Finset.range N, ‖(lp.single 2 n (mkC (g n) - f n) : l2C)‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
      rw [← lp.single_sub]
    have hterm : ∀ n ∈ Finset.range N,
        ‖(lp.single 2 n (mkC (g n) - f n) : l2C)‖ < ε / (2 * ((N : ℝ) + 1)) := by
      intro n _
      rw [lp.norm_single two_pos_enn]
      let z : ℂ := mkC (g n) - f n
      have hre : z.re = ((g n).1 : ℝ) - (f n).re := by simp [z, mkC]
      have him : z.im = ((g n).2 : ℝ) - (f n).im := by simp [z, mkC]
      have hz : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      rw [hre, him] at hz
      have h24 : ε / (4 * ((N : ℝ) + 1)) + ε / (4 * ((N : ℝ) + 1)) = ε / (2 * ((N : ℝ) + 1)) := by
        have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hN1]
        ring
      change ‖z‖ < ε / (2 * ((N : ℝ) + 1))
      linarith [(hg n).1, (hg n).2, h24]
    have hsum_le : ∑ n ∈ Finset.range N, ‖(lp.single 2 n (mkC (g n) - f n) : l2C)‖ ≤
        (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by
      calc ∑ n ∈ Finset.range N, ‖(lp.single 2 n (mkC (g n) - f n) : l2C)‖
          ≤ ∑ _n ∈ Finset.range N, (ε / (2 * ((N : ℝ) + 1))) :=
            Finset.sum_le_sum fun n hn => (hterm n hn).le
        _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
    have hlt_half : (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) < ε / 2 := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  refine ⟨emb q, ?_, ⟨q, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖emb q - f‖ = ‖(emb q - ∑ n ∈ Finset.range N, lp.single 2 n (f n)) +
          ((∑ n ∈ Finset.range N, lp.single 2 n (f n)) - f)‖ := by abel_nf
    _ ≤ ‖emb q - ∑ n ∈ Finset.range N, lp.single 2 n (f n)‖ +
          ‖(∑ n ∈ Finset.range N, lp.single 2 n (f n)) - f‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist2 hdist1
    _ = ε := add_halves ε

private lemma diag_memℓp (x : l2C) :
    Memℓp (fun n : ℕ => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have hx := (memℓp_gen_iff two_toReal_pos).mp x.2
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hx
  have h1 : ‖(((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n‖ ≤ ‖x n‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [norm_nonneg (x n)]
  exact Real.rpow_le_rpow (norm_nonneg _) h1 two_toReal_pos.le

private noncomputable def diagOp : l2C →L[ℂ] l2C :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n, diag_memℓp x⟩
      map_add' := fun x y => by
        ext n
        change (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * (x n + y n) =
          (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n + (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * y n
        ring
      map_smul' := fun c x => by
        ext n
        change (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * (c * x n) =
          c * ((((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n)
        ring }
    1
    (fun x => by
      rw [one_mul]
      change ‖(⟨fun n => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n, diag_memℓp x⟩ : l2C)‖ ≤ ‖x‖
      have hle : ‖(⟨fun n => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n, diag_memℓp x⟩ : l2C)‖ ^
          (2 : ENNReal).toReal ≤ ‖x‖ ^ (2 : ENNReal).toReal := by
        rw [lp.norm_rpow_eq_tsum two_toReal_pos, lp.norm_rpow_eq_tsum two_toReal_pos]
        refine ((memℓp_gen_iff two_toReal_pos).mp (diag_memℓp x)).tsum_le_tsum (fun n => ?_)
          ((memℓp_gen_iff two_toReal_pos).mp x.2)
        have h1 : ‖(((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n‖ ≤ ‖x n‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [norm_nonneg (x n)]
        exact Real.rpow_le_rpow (norm_nonneg _) h1 two_toReal_pos.le
      simp only [ENNReal.toReal_ofNat] at hle
      have hsq : ‖(⟨fun n => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n, diag_memℓp x⟩ : l2C)‖ ^ 2 ≤
          ‖x‖ ^ 2 := by
        simpa only [Real.rpow_two] using hle
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

private noncomputable def vecV : l2C :=
  ⟨fun n => (((2 / 3 : ℝ) ^ n : ℝ) : ℂ), by
    change Memℓp (fun n : ℕ => (((2 / 3 : ℝ) ^ n : ℝ) : ℂ)) 2
    rw [memℓp_gen_iff two_toReal_pos]
    have hgeom : Summable fun n : ℕ => (4 / 9 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.congr fun n => ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 / 3 : ℝ) ^ n)]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180419.main) := by
  intro hmain
  let C : l2C →L[ℂ] l2C := diagOp
  let A : l2C →L[ℂ] l2C := (InnerProductSpace.toDual ℂ l2C vecV).smulRight vecV
  have hC_single : ∀ n : ℕ,
      C (lp.single 2 n (1 : ℂ)) = lp.single 2 n (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
    intro n
    ext m
    change (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) * (lp.single 2 n (1 : ℂ) : l2C) m = _
    by_cases hm : m = n
    · subst hm
      rw [lp.single_apply_self, lp.single_apply_self, mul_one]
    · rw [lp.single_apply_ne 2 n _ hm, lp.single_apply_ne 2 n _ hm, mul_zero]
  have hC_sa : IsSelfAdjoint C := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪C x, y⟫_ℂ = ⟪x, C y⟫_ℂ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    ext n
    change ⟪(((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n, y n⟫_ℂ =
      ⟪x n, (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * y n⟫_ℂ
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have hC_pos : ∀ x : l2C, x ≠ 0 → 0 < RCLike.re ⟪C x, x⟫_ℂ := by
    intro x hx
    have hex : ∃ k : ℕ, x k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (by ext n; exact hall n)
    rcases hex with ⟨k, hk⟩
    change (⟪C x, x⟫_ℂ).re > 0
    rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner (C x) x)]
    have hre_term : ∀ n : ℕ, (⟪(C x) n, x n⟫_ℂ).re = (1 / 2 : ℝ) ^ n * ‖x n‖ ^ 2 := by
      intro n
      change (⟪(((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * x n, x n⟫_ℂ).re = (1 / 2 : ℝ) ^ n * ‖x n‖ ^ 2
      rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      have hmul : (starRingEnd ℂ) (x n) * x n = ((‖x n‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have heq : x n * ((((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * (starRingEnd ℂ) (x n)) =
          (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * ((starRingEnd ℂ) (x n) * x n) := by ring
      rw [heq, hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsum_re : Summable fun n : ℕ => (⟪(C x) n, x n⟫_ℂ).re :=
      Complex.reCLM.summable (lp.summable_inner (C x) x)
    have hle := hsum_re.le_tsum k fun n _ => by rw [hre_term n]; positivity
    have hk_pos : 0 < (⟪(C x) k, x k⟫_ℂ).re := by
      rw [hre_term k]
      exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hk))
    exact lt_of_lt_of_le hk_pos hle
  have hC_hs : OMA.S_mo_180419.IsHilbertSchmidt C := by
    refine ⟨ℕ, HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ l2C), ?_⟩
    have hgeom : Summable fun n : ℕ => (1 / 4 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.congr fun n => ?_
    have hb : (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ l2C)) n = lp.single 2 n (1 : ℂ) := by
      exact ((HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ l2C)).repr_symm_single n).symm
    rw [hb, hC_single n, lp.norm_single two_pos_enn, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hA_sa : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪⟪vecV, x⟫_ℂ • vecV, y⟫_ℂ = ⟪x, ⟪vecV, y⟫_ℂ • vecV⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  have hA_pos : ∀ x : l2C, 0 ≤ RCLike.re ⟪A x, x⟫_ℂ := by
    intro x
    change 0 ≤ (⟪⟪vecV, x⟫_ℂ • vecV, x⟫_ℂ).re
    rw [inner_smul_left]
    have hmul : (starRingEnd ℂ) ⟪vecV, x⟫_ℂ * ⟪vecV, x⟫_ℂ = ((‖⟪vecV, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, Complex.ofReal_re]
    positivity
  obtain ⟨M, hM⟩ := @hmain l2C _ _ _ l2C_separable C A hC_sa hC_pos hC_hs hA_sa hA_pos
  have hCv : 1 ≤ ‖C vecV‖ := by
    have h0 := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (C vecV) 0
    have hval : (C vecV) 0 = 1 := by
      change (((1 / 2 : ℝ) ^ 0 : ℝ) : ℂ) * (((2 / 3 : ℝ) ^ 0 : ℝ) : ℂ) = 1
      simp
    rw [hval, norm_one] at h0
    exact h0
  have hbound : ∀ n : ℕ, (4 / 3 : ℝ) ^ n ≤ M := by
    intro n
    have hMn := hM (lp.single 2 n (1 : ℂ))
    have hCe : ‖C (lp.single 2 n (1 : ℂ))‖ = (1 / 2 : ℝ) ^ n := by
      rw [hC_single n, lp.norm_single two_pos_enn, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)]
    have hAe : A (lp.single 2 n (1 : ℂ)) = (((2 / 3 : ℝ) ^ n : ℝ) : ℂ) • vecV := by
      change ⟪vecV, lp.single 2 n (1 : ℂ)⟫_ℂ • vecV = _
      rw [lp.inner_single_right]
      congr 1
      rw [RCLike.inner_apply, one_mul]
      exact Complex.conj_ofReal ((2 / 3 : ℝ) ^ n)
    rw [hAe, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 / 3 : ℝ) ^ n), hCe] at hMn
    have h23 : (2 / 3 : ℝ) ^ n ≤ M * (1 / 2 : ℝ) ^ n := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) n]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    rw [show (4 / 3 : ℝ) ^ n = (2 / 3 : ℝ) ^ n / (1 / 2 : ℝ) ^ n by
      rw [← div_pow]; norm_num]
    exact (div_le_iff₀ hpos).mpr h23
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * M)
  linarith [pow_four_thirds_ge n, hbound n]
