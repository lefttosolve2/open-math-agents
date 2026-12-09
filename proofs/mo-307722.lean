import OMAStatements.S_mo_307722
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Disproof of a relative Kuiper theorem (MO 307722)

Take `H₀ = ℓ²(ℕ, ℝ)` and `H₁ = ℓ²(ℕ, ℝ)` with the dense compact diagonal inclusion
`ι : H₁ →L[ℝ] H₀`, `(ι y)_k = 2^(-k²) y_k` (isometrically isomorphic to the inclusion of the
weighted Hilbert space `ℓ²_w = {x : ∑ 4^(k²) x_k² < ∞}` into `ℓ²`).

For any `(A₀, A₁) ∈ O(H₀) × L(H₁)` with `A₀ ∘ ι = ι ∘ A₁`, setting `a_{ij} = (A₀ e_j)_i`, the
intertwining condition gives `|a_{ij}| 2^(-j²) ≤ ‖A₁‖ 2^(-i²)`. Hence the strictly lower-left
Hilbert-Schmidt block `d_N = ∑_{j < N} ∑_{i ≥ N} a_{ij}²` satisfies
`d_N ≤ 2 ‖A₁‖² 4^(-(2N - 1))`. Since `A₀` is orthogonal, comparing the trace of the top-left
`N × N` block via row and column `ℓ²`-norms gives `c_N = d_N` where
`c_N = ∑_{i < N} ∑_{j ≥ N} a_{ij}²`. Therefore, for every `n ≥ 1`,
`a_{nn}² = 1 - ∑_{i < n} a_{in}² - ∑_{i > n} a_{in}² ≥ 1 - d_n - d_{n+1} ≥ 1 - 16 ‖A₁‖² 16^(-n)`.

Along any continuous path `γ : [0, 1] → O(H₀) ∩ GL(H₁)` from `id` to `-id`, `‖(γ t).2‖` is bounded
by some `C ≥ 0` on compact `[0, 1]`. Choosing `n ≥ 1` with `16 C² < 16^n` yields
`((γ t).1 e_n)_n ≠ 0` for all `t ∈ [0, 1]`, contradicting the intermediate value theorem between
`1` and `-1`. Thus `O(H₀) ∩ GL(H₁)` is not path-connected (hence not contractible). Note that
the proof never uses invertibility of `A₁`, so the same obstruction separates `id` and `-id`
even in the larger space of orthogonal operators restricting to continuous maps `H₁ → H₁`.
-/

namespace Mo307722Proof

private abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

private noncomputable def basisVec (k : ℕ) : L2 := lp.single 2 k (1 : ℝ)

private noncomputable def wt (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k * k)

private lemma wt_pos (k : ℕ) : 0 < wt k := by
  unfold wt
  positivity

private lemma wt_le_one (k : ℕ) : wt k ≤ 1 := by
  unfold wt
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma wt_anti {m n : ℕ} (h : m ≤ n) : wt n ≤ wt m := by
  unfold wt
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul h h)

private lemma wt_tendsto : Filter.Tendsto wt Filter.atTop (nhds 0) := by
  unfold wt
  have h1 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Filter.Tendsto (fun k : ℕ => k * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => Nat.le_mul_self k) Filter.tendsto_id
  exact h1.comp h2

private lemma summable_sq_l2 (x : L2) : Summable (fun k : ℕ => (x k) ^ 2) := by
  have hx : Memℓp (fun k => x k) 2 := x.2
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hx
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using hx

private lemma norm_sq_eq_tsum_l2 (x : L2) : ‖x‖ ^ 2 = ∑' k : ℕ, (x k) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact h

private lemma coord_abs_le_norm_l2 (x : L2) (k : ℕ) : |x k| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x k

private lemma norm_le_mul_of_coord {x y : L2} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k : ℕ, |x k| ≤ c * |y k|) : ‖x‖ ≤ c * ‖y‖ := by
  have hsq : ‖x‖ ^ 2 ≤ (c * ‖y‖) ^ 2 := by
    rw [norm_sq_eq_tsum_l2 x, mul_pow, norm_sq_eq_tsum_l2 y, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_) (summable_sq_l2 x) ((summable_sq_l2 y).mul_left _)
    have hk := h k
    rw [← sq_abs (x k), ← sq_abs (y k)]
    nlinarith [abs_nonneg (x k), abs_nonneg (y k)]
  nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg hc (norm_nonneg y)]

private lemma memLp_of_coord_le {f : ℕ → ℝ} {y : L2} {c : ℝ}
    (h : ∀ k : ℕ, |f k| ≤ c * |y k|) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
    ((summable_sq_l2 y).mul_left (c ^ 2))
  have hk := h k
  rw [← sq_abs (f k), ← sq_abs (y k)]
  nlinarith [abs_nonneg (f k), abs_nonneg (y k)]

private lemma lp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → L2) (i : ℕ) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, (f k) i := by
  rw [congrFun (lp.coeFn_sum f s) i, Finset.sum_apply]

private lemma exists_tail_lt (x : L2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∑' k : ℕ, (x (k + N)) ^ 2 < δ := by
  have hsum : Summable (fun k : ℕ => (x k) ^ 2) := summable_sq_l2 x
  have h0 : Filter.Tendsto (fun N : ℕ => ∑' k : ℕ, (x (k + N)) ^ 2) Filter.atTop (nhds 0) := by
    have hsub : ∀ N : ℕ, ∑' k : ℕ, (x (k + N)) ^ 2 =
        (∑' k : ℕ, (x k) ^ 2) - ∑ k ∈ Finset.range N, (x k) ^ 2 := fun N => by
      linarith [hsum.sum_add_tsum_nat_add N]
    simp_rw [hsub]
    have ht := hsum.tendsto_sum_tsum_nat.const_sub (∑' k : ℕ, (x k) ^ 2)
    rw [sub_self] at ht
    exact ht
  rcases Metric.tendsto_atTop.mp h0 δ hδ with ⟨N, hN⟩
  have hNN := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at hNN
  exact ⟨N, hNN⟩

private lemma separableSpace_L2 : TopologicalSpace.SeparableSpace L2 := by
  let g : (Σ N : ℕ, Fin N → ℚ) → L2 := fun ⟨N, q⟩ =>
    ∑ k : Fin N, lp.single 2 k.val (q k : ℝ)
  refine ⟨⟨Set.range g, Set.countable_range g, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  rcases exists_tail_lt x (by positivity : 0 < (ε / 2) ^ 2) with ⟨N, hN⟩
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hq_ex : ∀ k : Fin N, ∃ q : ℚ, |(q : ℝ) - x k.val| < δ := by
    intro k
    rcases exists_rat_btwn (show x k.val - δ < x k.val + δ by linarith) with ⟨q, h1, h2⟩
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq_ex
  refine ⟨g ⟨N, q⟩, ?_, ⟨⟨N, q⟩, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hg_app : ∀ i : ℕ, (g ⟨N, q⟩) i =
      if hi : i < N then (q ⟨i, hi⟩ : ℝ) else 0 := by
    intro i
    dsimp only [g]
    rw [lp_sum_apply]
    by_cases hi : i < N
    · rw [dif_pos hi, Finset.sum_eq_single ⟨i, hi⟩]
      · simp [lp.single_apply]
      · intro k _ hki
        have hne : i ≠ k.val := fun h => hki (Fin.ext h.symm)
        simp [lp.single_apply, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [dif_neg hi, Finset.sum_eq_zero]
      intro k _
      have hne : i ≠ k.val := by omega
      simp [lp.single_apply, hne]
  have hhead : ∑ i ∈ Finset.range N, ((g ⟨N, q⟩ - x) i) ^ 2 ≤ (ε / 2) ^ 2 := by
    have hterm : ∀ i ∈ Finset.range N, ((g ⟨N, q⟩ - x) i) ^ 2 ≤ δ ^ 2 := by
      intro i hi
      have hlt : i < N := Finset.mem_range.mp hi
      change ((g ⟨N, q⟩) i - x i) ^ 2 ≤ δ ^ 2
      rw [hg_app i, dif_pos hlt, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt (hq ⟨i, hlt⟩)) 2
    calc
      ∑ i ∈ Finset.range N, ((g ⟨N, q⟩ - x) i) ^ 2
        ≤ ∑ _i ∈ Finset.range N, δ ^ 2 := Finset.sum_le_sum hterm
      _ = (N : ℝ) * δ ^ 2 := by simp
      _ ≤ ((N : ℝ) + 1) ^ 2 * δ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
          nlinarith
      _ = (ε / 2) ^ 2 := by
          dsimp only [δ]
          have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpos]
  have hdiff_sq : ‖g ⟨N, q⟩ - x‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_tsum_l2, ← (summable_sq_l2 (g ⟨N, q⟩ - x)).sum_add_tsum_nat_add N]
    have htail : (fun k : ℕ => ((g ⟨N, q⟩ - x) (k + N)) ^ 2) =
        fun k : ℕ => (x (k + N)) ^ 2 := by
      ext k
      change ((g ⟨N, q⟩) (k + N) - x (k + N)) ^ 2 = (x (k + N)) ^ 2
      rw [hg_app (k + N), dif_neg (by omega), zero_sub, neg_sq]
    rw [htail]
    have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε
    linarith
  nlinarith [norm_nonneg (g ⟨N, q⟩ - x)]

private noncomputable def diagCLM : L2 →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun k => wt k * x k, memLp_of_coord_le (c := 1) (fun k => by
        rw [abs_mul, abs_of_pos (wt_pos k), one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one k))⟩
      map_add' := fun x y => by ext k; exact mul_add (wt k) (x k) (y k)
      map_smul' := fun c x => by ext k; dsimp; ring }
    1
    (fun x => by
      refine norm_le_mul_of_coord zero_le_one (fun k => ?_)
      change |wt k * x k| ≤ 1 * |x k|
      rw [abs_mul, abs_of_pos (wt_pos k), one_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one k))

private lemma diagCLM_apply (x : L2) (k : ℕ) : (diagCLM x) k = wt k * x k := rfl

private lemma diagCLM_injective : Function.Injective diagCLM := by
  intro x y hxy
  ext k
  exact mul_left_cancel₀ (ne_of_gt (wt_pos k)) (congrArg (fun z : L2 => z k) hxy)

private lemma basisVec_apply (k i : ℕ) : (basisVec k) i = if i = k then 1 else 0 := by
  unfold basisVec
  by_cases h : i = k
  · subst h; simp [lp.single_apply]
  · simp [lp.single_apply, h]

private lemma basisVec_norm (k : ℕ) : ‖basisVec k‖ = 1 := by
  unfold basisVec
  simp [lp.norm_single]

private lemma diagCLM_basisVec (k : ℕ) : diagCLM (basisVec k) = wt k • basisVec k := by
  ext i
  rw [diagCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h]

private lemma inner_basisVec (x : L2) (k : ℕ) : inner ℝ x (basisVec k) = x k := by
  rw [lp.inner_eq_tsum x (basisVec k), tsum_eq_single k]
  · simp [basisVec_apply]
  · intro i hi; simp [basisVec_apply, hi]

private lemma diagCLM_denseRange : DenseRange diagCLM := by
  rw [DenseRange, Metric.dense_iff]
  intro x ε hε
  rcases exists_tail_lt x (sq_pos_of_pos hε) with ⟨N, hN⟩
  let y : L2 := ∑ k ∈ Finset.range N, lp.single 2 k (x k / wt k)
  refine ⟨diagCLM y, ?_, ⟨y, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hy_apply : ∀ i : ℕ, (diagCLM y) i = if i < N then x i else 0 := by
    intro i
    rw [diagCLM_apply, lp_sum_apply, Finset.mul_sum]
    by_cases hi : i < N
    · rw [if_pos hi, Finset.sum_eq_single i]
      · simp [lp.single_apply, mul_div_cancel₀ _ (ne_of_gt (wt_pos i))]
      · intro k _ hki; simp [lp.single_apply, hki.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
    · rw [if_neg hi, Finset.sum_eq_zero]
      intro k hk
      have hki : i ≠ k := by have := Finset.mem_range.mp hk; omega
      simp [lp.single_apply, hki]
  have hdiff_sq : ‖diagCLM y - x‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_tsum_l2, ← (summable_sq_l2 (diagCLM y - x)).sum_add_tsum_nat_add N]
    have hzero : ∑ i ∈ Finset.range N, ((diagCLM y - x) i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      change ((diagCLM y) i - x i) ^ 2 = 0
      rw [hy_apply i, if_pos (Finset.mem_range.mp hi), sub_self, zero_pow two_ne_zero]
    rw [hzero, zero_add]
    have htail : (fun k : ℕ => ((diagCLM y - x) (k + N)) ^ 2) =
        fun k : ℕ => (x (k + N)) ^ 2 := by
      ext k
      change ((diagCLM y) (k + N) - x (k + N)) ^ 2 = (x (k + N)) ^ 2
      rw [hy_apply (k + N), if_neg (by omega), zero_sub, neg_sq]
    rw [htail]
    exact hN
  nlinarith [norm_nonneg (diagCLM y - x)]

private noncomputable def truncCLM (N : ℕ) : L2 →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun k => if k < N then wt k * x k else 0,
        memLp_of_coord_le (c := 1) (fun k => by
          by_cases hk : k < N
          · rw [if_pos hk, abs_mul, abs_of_pos (wt_pos k), one_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one k)
          · rw [if_neg hk, abs_zero, one_mul]; exact abs_nonneg _)⟩
      map_add' := fun x y => by
        ext k
        change (if k < N then wt k * (x k + y k) else 0) =
          (if k < N then wt k * x k else 0) + (if k < N then wt k * y k else 0)
        by_cases hk : k < N <;> simp [hk, mul_add]
      map_smul' := fun c x => by
        ext k
        change (if k < N then wt k * (c * x k) else 0) =
          c * (if k < N then wt k * x k else 0)
        by_cases hk : k < N <;> simp [hk]; ring }
    1
    (fun x => by
      refine norm_le_mul_of_coord zero_le_one (fun k => ?_)
      change |if k < N then wt k * x k else 0| ≤ 1 * |x k|
      by_cases hk : k < N
      · rw [if_pos hk, abs_mul, abs_of_pos (wt_pos k), one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one k)
      · rw [if_neg hk, abs_zero, one_mul]; exact abs_nonneg _)

private lemma truncCLM_eq_sum (N : ℕ) (x : L2) :
    truncCLM N x = ∑ k ∈ Finset.range N, (wt k * x k) • basisVec k := by
  ext i
  change (if i < N then wt i * x i else 0) = _
  rw [lp_sum_apply]
  by_cases hi : i < N
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp [lp.coeFn_smul, basisVec_apply]
    · intro k _ hki
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply, if_neg hki.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro k hk
    have hki : i ≠ k := by have := Finset.mem_range.mp hk; omega
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply, if_neg hki, mul_zero]

private lemma truncCLM_compact (N : ℕ) : IsCompactOperator (truncCLM N) := by
  have hnorm_le : ‖truncCLM N‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      refine norm_le_mul_of_coord zero_le_one fun k => ?_
      change |if k < N then wt k * x k else 0| ≤ 1 * |x k|
      by_cases hk : k < N
      · rw [if_pos hk, abs_mul, abs_of_pos (wt_pos k), one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one k)
      · rw [if_neg hk, abs_zero, one_mul]; exact abs_nonneg _
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (truncCLM N).toLinearMap one_pos).mpr ?_
  let S : Submodule ℝ L2 := Submodule.span ℝ (Set.range fun k : Fin N => basisVec k.val)
  have _hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hcompS : IsCompact ((Subtype.val : S → L2) '' Metric.closedBall (0 : S) 1) :=
    (isCompact_closedBall (0 : S) 1).image continuous_subtype_val
  have hsub : truncCLM N '' Metric.closedBall (0 : L2) 1 ⊆
      (Subtype.val : S → L2) '' Metric.closedBall (0 : S) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hmemS : truncCLM N x ∈ S := by
      rw [truncCLM_eq_sum]
      refine Submodule.sum_mem S fun k hk =>
        Submodule.smul_mem S _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩)
    refine ⟨⟨truncCLM N x, hmemS⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    change ‖truncCLM N x‖ ≤ 1
    calc ‖truncCLM N x‖ ≤ ‖truncCLM N‖ * ‖x‖ := (truncCLM N).le_opNorm x
      _ ≤ 1 * 1 := mul_le_mul hnorm_le hx (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact hcompS.of_isClosed_subset isClosed_closure (hcompS.isClosed.closure_subset_iff.mpr hsub)

private lemma norm_diag_sub_trunc_le (N : ℕ) : ‖diagCLM - truncCLM N‖ ≤ wt N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt (wt_pos N)) fun x => ?_
  refine norm_le_mul_of_coord (le_of_lt (wt_pos N)) fun k => ?_
  change |wt k * x k - (if k < N then wt k * x k else 0)| ≤ wt N * |x k|
  by_cases hk : k < N
  · rw [if_pos hk, sub_self, abs_zero]
    exact mul_nonneg (le_of_lt (wt_pos N)) (abs_nonneg _)
  · rw [if_neg hk, sub_zero, abs_mul, abs_of_pos (wt_pos k)]
    exact mul_le_mul_of_nonneg_right (wt_anti (Nat.le_of_not_lt hk)) (abs_nonneg _)

private lemma diagCLM_compact : IsCompactOperator diagCLM := by
  have ht : Filter.Tendsto (fun N : ℕ => truncCLM N) Filter.atTop (nhds diagCLM) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) wt_tendsto
    rw [norm_sub_rev]
    exact norm_diag_sub_trunc_le N
  exact isCompactOperator_of_tendsto ht (Filter.Eventually.of_forall truncCLM_compact)

private lemma not_finiteDimensional_L2 : ¬ FiniteDimensional ℝ L2 := by
  intro _hfin
  have hli : LinearIndependent ℝ basisVec :=
    linearIndependent_iff'.mpr fun s g hsg i hi => by
      have h := congrArg (fun z : L2 => z i) hsg
      rw [lp_sum_apply] at h
      change (∑ k ∈ s, g k * (basisVec k) i) = 0 at h
      rw [Finset.sum_eq_single i] at h
      · simpa [basisVec_apply] using h
      · intro k _ hki; rw [basisVec_apply, if_neg hki.symm, mul_zero]
      · intro hnot; exact absurd hi hnot
  let d : ℕ := Module.finrank ℝ L2
  have hli' : LinearIndependent ℝ (fun k : Fin (d + 1) => basisVec k.val) :=
    hli.comp Fin.val Fin.val_injective
  have hle := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma sq_sub_sq_bound {N j k : ℕ} (hN : 1 ≤ N) (hj : j < N) :
    2 * N - 1 + (N - 1 - j) + k + j * j ≤ (k + N) * (k + N) := by
  have h1 : N * N + k ≤ (k + N) * (k + N) := by nlinarith
  have h2 : j * j + (N - 1 - j) ≤ (N - 1) * (N - 1) := by
    by_cases hN1 : N = 1
    · subst hN1
      have : j = 0 := by omega
      subst this
      omega
    · have hN2 : (2 : ℤ) ≤ (N : ℤ) := by omega
      have hj1 : (j : ℤ) ≤ (N : ℤ) - 1 := by omega
      have hj0 : (0 : ℤ) ≤ (j : ℤ) := by omega
      zify [Nat.le_sub_one_of_lt hj, show 1 ≤ N by omega]
      nlinarith
  have h3 : (N - 1) * (N - 1) + (2 * N - 1) = N * N := by
    zify [show 1 ≤ N by omega, show 1 ≤ 2 * N by omega]
    ring
  omega

private lemma tsum_geom_inv_four : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma sum_geom_inv_four_le (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ (N - 1 - j)) ≤ 4 / 3 := by
  calc
    ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ (N - 1 - j)
      = ∑ a ∈ Finset.range N, (1 / 4 : ℝ) ^ a := by
          refine Finset.sum_bij (fun j _ => N - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
          · intro a ha; rw [Finset.mem_range] at ha
            exact ⟨N - 1 - a, by rw [Finset.mem_range]; omega, by omega⟩
          · intro _ _; rfl
    _ ≤ ∑' a : ℕ, (1 / 4 : ℝ) ^ a :=
        Summable.sum_le_tsum _ (fun _ _ => by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    _ = 4 / 3 := tsum_geom_inv_four

private lemma diag_sq_lower_bound {A₀ : L2 ≃ₗᵢ[ℝ] L2} {A₁ : L2 →L[ℝ] L2}
    (hcomm : ∀ x : L2, A₀ (diagCLM x) = diagCLM (A₁ x))
    {n : ℕ} (hn : 1 ≤ n) :
    1 - 16 * ‖A₁‖ ^ 2 * (1 / 16 : ℝ) ^ n ≤ ((A₀ (basisVec n)) n) ^ 2 := by
  let a : ℕ → ℕ → ℝ := fun i j => (A₀ (basisVec j)) i
  have ha_symm : ∀ i j : ℕ, (A₀.symm (basisVec i)) j = a i j := by
    intro i j
    dsimp [a]
    rw [← inner_basisVec (A₀.symm (basisVec i)) j, ← inner_basisVec (A₀ (basisVec j)) i]
    rw [LinearIsometryEquiv.inner_map_eq_flip, real_inner_comm]
    simp only [LinearIsometryEquiv.symm_symm]
  have hcol_sum : ∀ j : ℕ, (∑' i : ℕ, (a i j) ^ 2) = 1 := by
    intro j
    have h := norm_sq_eq_tsum_l2 (A₀ (basisVec j))
    rw [A₀.norm_map, basisVec_norm, one_pow] at h
    exact h.symm
  have hrow_sum : ∀ i : ℕ, (∑' j : ℕ, (a i j) ^ 2) = 1 := by
    intro i
    have h := norm_sq_eq_tsum_l2 (A₀.symm (basisVec i))
    rw [A₀.symm.norm_map, basisVec_norm, one_pow] at h
    simpa only [ha_symm i] using h.symm
  have hcol_summable : ∀ j : ℕ, Summable (fun i : ℕ => (a i j) ^ 2) := fun j =>
    summable_sq_l2 (A₀ (basisVec j))
  have hrow_summable : ∀ i : ℕ, Summable (fun j : ℕ => (a i j) ^ 2) := fun i => by
    simpa only [ha_symm i] using summable_sq_l2 (A₀.symm (basisVec i))
  have hcd_eq : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, ∑' k : ℕ, (a i (k + N)) ^ 2) =
      (∑ j ∈ Finset.range N, ∑' k : ℕ, (a (k + N) j) ^ 2) := by
    intro N
    have h1 : (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, (a i j) ^ 2) +
        (∑ j ∈ Finset.range N, ∑' k : ℕ, (a (k + N) j) ^ 2) = N := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : ℕ, (∑ i ∈ Finset.range N, (a i j) ^ 2) +
          (∑' k : ℕ, (a (k + N) j) ^ 2) = 1 := fun j => by
        rw [(hcol_summable j).sum_add_tsum_nat_add N, hcol_sum j]
      simp [hterm]
    have h2 : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (a i j) ^ 2) +
        (∑ i ∈ Finset.range N, ∑' k : ℕ, (a i (k + N)) ^ 2) = N := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i : ℕ, (∑ j ∈ Finset.range N, (a i j) ^ 2) +
          (∑' k : ℕ, (a i (k + N)) ^ 2) = 1 := fun i => by
        rw [(hrow_summable i).sum_add_tsum_nat_add N, hrow_sum i]
      simp [hterm]
    rw [Finset.sum_comm] at h1
    linarith
  have hentry : ∀ i j : ℕ, |a i j| * wt j ≤ ‖A₁‖ * wt i := by
    intro i j
    have hc := congrArg (fun z : L2 => z i) (hcomm (basisVec j))
    rw [diagCLM_basisVec, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      diagCLM_apply] at hc
    have h1 : |wt j * a i j| = |wt i * (A₁ (basisVec j)) i| := congrArg abs hc
    rw [abs_mul, abs_mul, abs_of_pos (wt_pos j), abs_of_pos (wt_pos i), mul_comm] at h1
    rw [h1]
    have h2 : |(A₁ (basisVec j)) i| ≤ ‖A₁‖ := by
      calc |(A₁ (basisVec j)) i| ≤ ‖A₁ (basisVec j)‖ := coord_abs_le_norm_l2 _ i
        _ ≤ ‖A₁‖ * ‖basisVec j‖ := A₁.le_opNorm _
        _ = ‖A₁‖ := by rw [basisVec_norm, mul_one]
    rw [mul_comm (wt i)]
    exact mul_le_mul_of_nonneg_right h2 (le_of_lt (wt_pos i))
  have hd_bound : ∀ N : ℕ, 1 ≤ N →
      (∑ j ∈ Finset.range N, ∑' k : ℕ, (a (k + N) j) ^ 2) ≤
      2 * ‖A₁‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * N - 1) := by
    intro N hN
    have hterm : ∀ j ∈ Finset.range N, ∀ k : ℕ,
        (a (k + N) j) ^ 2 ≤
        ‖A₁‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * N - 1) * (1 / 4 : ℝ) ^ (N - 1 - j) * (1 / 4 : ℝ) ^ k := by
      intro j hj k
      have hjlt : j < N := Finset.mem_range.mp hj
      have he := hentry (k + N) j
      have hratio : wt (k + N) / wt j ≤
          (1 / 2 : ℝ) ^ (2 * N - 1) * (1 / 2 : ℝ) ^ (N - 1 - j) * (1 / 2 : ℝ) ^ k := by
        rw [div_le_iff₀ (wt_pos j)]
        unfold wt
        rw [← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (sq_sub_sq_bound hN hjlt)
      have habs : |a (k + N) j| ≤
          ‖A₁‖ * ((1 / 2 : ℝ) ^ (2 * N - 1) * (1 / 2 : ℝ) ^ (N - 1 - j) * (1 / 2 : ℝ) ^ k) := by
        calc |a (k + N) j| = (|a (k + N) j| * wt j) / wt j :=
              (mul_div_cancel_right₀ _ (ne_of_gt (wt_pos j))).symm
          _ ≤ (‖A₁‖ * wt (k + N)) / wt j :=
              div_le_div_of_nonneg_right he (le_of_lt (wt_pos j))
          _ = ‖A₁‖ * (wt (k + N) / wt j) := mul_div_assoc _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
      have hsq : (a (k + N) j) ^ 2 ≤
          (‖A₁‖ * ((1 / 2 : ℝ) ^ (2 * N - 1) * (1 / 2 : ℝ) ^ (N - 1 - j) *
            (1 / 2 : ℝ) ^ k)) ^ 2 := by
        rw [← sq_abs (a (k + N) j)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hq : ∀ m : ℕ, ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := fun m => by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc (a (k + N) j) ^ 2 ≤ _ := hsq
        _ = ‖A₁‖ ^ 2 * ((1 / 2 : ℝ) ^ (2 * N - 1)) ^ 2 * ((1 / 2 : ℝ) ^ (N - 1 - j)) ^ 2 *
            ((1 / 2 : ℝ) ^ k) ^ 2 := by ring
        _ = _ := by rw [hq, hq, hq]
    calc
      ∑ j ∈ Finset.range N, ∑' k : ℕ, (a (k + N) j) ^ 2
        ≤ ∑ j ∈ Finset.range N,
            ∑' k : ℕ, (‖A₁‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * N - 1) *
              (1 / 4 : ℝ) ^ (N - 1 - j)) * (1 / 4 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun j hj => ?_
            refine Summable.tsum_le_tsum (fun k => hterm j hj k)
              ((hcol_summable j).comp_injective (add_left_injective N))
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      _ = ∑ j ∈ Finset.range N,
            (‖A₁‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * N - 1) * (1 / 4 : ℝ) ^ (N - 1 - j)) * (4 / 3) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [tsum_mul_left, tsum_geom_inv_four]
      _ = ‖A₁‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * N - 1) * (4 / 3) *
            (∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ (N - 1 - j)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ‖A₁‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * N - 1) * (4 / 3) * (4 / 3) := by
            refine mul_le_mul_of_nonneg_left (sum_geom_inv_four_le N) (by positivity)
      _ ≤ 2 * ‖A₁‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * N - 1) := by
            have : 0 ≤ ‖A₁‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * N - 1) := by positivity
            linarith
  have hleft : (∑ i ∈ Finset.range n, (a i n) ^ 2) ≤
      ∑ j ∈ Finset.range n, ∑' k : ℕ, (a (k + n) j) ^ 2 := by
    rw [← hcd_eq n]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Summable.le_tsum ((hrow_summable i).comp_injective (add_left_injective n)) 0
      (fun _ _ => sq_nonneg _)
    simpa only [Function.comp_apply, zero_add] using h
  have hright : (∑' k : ℕ, (a (k + (n + 1)) n) ^ 2) ≤
      ∑ j ∈ Finset.range (n + 1), ∑' k : ℕ, (a (k + (n + 1)) j) ^ 2 :=
    Finset.single_le_sum (f := fun j => ∑' k : ℕ, (a (k + (n + 1)) j) ^ 2)
      (fun _ _ => tsum_nonneg fun _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hsplit : (∑ i ∈ Finset.range n, (a i n) ^ 2) + (a n n) ^ 2 +
      (∑' k : ℕ, (a (k + (n + 1)) n) ^ 2) = 1 := by
    rw [← Finset.sum_range_succ, (hcol_summable n).sum_add_tsum_nat_add (n + 1), hcol_sum n]
  have hpow1 : (1 / 4 : ℝ) ^ (2 * n - 1) = 4 * (1 / 16 : ℝ) ^ n := by
    have h16 : (1 / 16 : ℝ) ^ n = (1 / 4 : ℝ) ^ (2 * n) := by
      rw [pow_mul]; norm_num
    rw [h16]
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    conv_rhs => rw [h2n, pow_succ]
    ring
  have hpow2 : (1 / 4 : ℝ) ^ (2 * (n + 1) - 1) ≤ (1 / 4 : ℝ) ^ (2 * n - 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hd1 := hd_bound n hn
  have hd2 := hd_bound (n + 1) (by omega)
  rw [hpow1] at hd1
  have hd2' : (∑ j ∈ Finset.range (n + 1), ∑' k : ℕ, (a (k + (n + 1)) j) ^ 2) ≤
      8 * ‖A₁‖ ^ 2 * (1 / 16 : ℝ) ^ n := by
    calc _ ≤ 2 * ‖A₁‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * (n + 1) - 1) := hd2
      _ ≤ 2 * ‖A₁‖ ^ 2 * (1 / 4 : ℝ) ^ (2 * n - 1) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = 8 * ‖A₁‖ ^ 2 * (1 / 16 : ℝ) ^ n := by rw [hpow1]; ring
  linarith

private lemma not_isPathConnected_relOrthSet :
    ¬ IsPathConnected (OMA.S_mo_307722.relOrthSet diagCLM) := by
  intro hpc
  let pId : (L2 →L[ℝ] L2) × (L2 →L[ℝ] L2) :=
    (ContinuousLinearMap.id ℝ L2, ContinuousLinearMap.id ℝ L2)
  let pNeg : (L2 →L[ℝ] L2) × (L2 →L[ℝ] L2) :=
    (-ContinuousLinearMap.id ℝ L2, -ContinuousLinearMap.id ℝ L2)
  have hpId : pId ∈ OMA.S_mo_307722.relOrthSet diagCLM :=
    ⟨⟨LinearIsometryEquiv.refl ℝ L2, rfl⟩, ⟨ContinuousLinearEquiv.refl ℝ L2, rfl⟩,
      fun _ => rfl⟩
  have hpNeg : pNeg ∈ OMA.S_mo_307722.relOrthSet diagCLM :=
    ⟨⟨LinearIsometryEquiv.neg ℝ, by ext x; rfl⟩,
      ⟨ContinuousLinearEquiv.neg ℝ, by ext x; rfl⟩,
      fun x => by simp [pNeg]⟩
  rcases hpc.joinedIn pId hpId pNeg hpNeg with ⟨γ, hγ⟩
  have hcont_norm : Continuous (fun t : unitInterval => ‖(γ t).2‖) :=
    continuous_norm.comp (continuous_snd.comp γ.continuous)
  rcases isCompact_univ.exists_bound_of_continuousOn hcont_norm.continuousOn with ⟨M, hM⟩
  have hM_le : ∀ t : unitInterval, ‖(γ t).2‖ ≤ max M 0 := fun t => by
    have ht := hM t (Set.mem_univ t)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at ht
    exact le_trans ht (le_max_left _ _)
  let C : ℝ := max M 0
  have hgt : ∃ n : ℕ, 16 * C ^ 2 < (16 : ℝ) ^ n :=
    pow_unbounded_of_one_lt (16 * C ^ 2) (by norm_num : (1 : ℝ) < 16)
  rcases hgt with ⟨m, hm⟩
  let n : ℕ := m + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
  have h16n : 16 * C ^ 2 < (16 : ℝ) ^ n := by
    calc 16 * C ^ 2 < (16 : ℝ) ^ m := hm
      _ ≤ (16 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) m]
  have hne : ∀ t : unitInterval, ((γ t).1 (basisVec n)) n ≠ 0 := by
    intro t hzero
    rcases hγ t with ⟨⟨A₀, hA₀⟩, _, hcomm⟩
    have hcomm' : ∀ x : L2, A₀ (diagCLM x) = diagCLM ((γ t).2 x) := fun x => by
      have := hcomm x; rw [hA₀] at this; exact this
    have hlb := diag_sq_lower_bound hcomm' hn
    have h0' : (A₀ (basisVec n)) n = 0 := by
      have := congrArg (fun f : L2 →L[ℝ] L2 => (f (basisVec n)) n) hA₀
      rw [← hzero, this]
      rfl
    rw [h0', zero_pow two_ne_zero] at hlb
    have hleC : ‖(γ t).2‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM_le t) 2
    have hmul : 16 * ‖(γ t).2‖ ^ 2 * (1 / 16 : ℝ) ^ n ≤ 16 * C ^ 2 * (1 / 16 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleC (by norm_num)) (by positivity)
    have hlt1 : 16 * C ^ 2 * (1 / 16 : ℝ) ^ n < 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
      exact h16n
    linarith
  let f : ℝ → ℝ := fun x => ((γ (Set.projIcc 0 1 zero_le_one x)).1 (basisVec n)) n
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun x : ℝ => (γ (Set.projIcc 0 1 zero_le_one x)).1) :=
      continuous_fst.comp (γ.continuous.comp continuous_projIcc)
    have h2 : Continuous (fun x : ℝ => (γ (Set.projIcc 0 1 zero_le_one x)).1 (basisVec n)) :=
      (ContinuousLinearMap.apply ℝ L2 (basisVec n)).continuous.comp h1
    exact (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).continuous.comp h2
  have hf0 : f 0 = 1 := by
    dsimp [f]
    have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp
    rw [hp0, γ.source]
    change (basisVec n) n = 1
    simp [basisVec_apply]
  have hf1 : f 1 = -1 := by
    dsimp [f]
    have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by ext; simp
    rw [hp1, γ.target]
    change -(basisVec n) n = -1
    simp [basisVec_apply]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [hf0, hf1]; norm_num
  rcases intermediate_value_Icc' zero_le_one hf_cont.continuousOn hmem with ⟨x, _, hfx⟩
  exact hne (Set.projIcc 0 1 zero_le_one x) hfx

end Mo307722Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307722.main) := by
  intro hmain
  exact Mo307722Proof.not_isPathConnected_relOrthSet
    (@hmain Mo307722Proof.L2 _ _ _ Mo307722Proof.separableSpace_L2
      Mo307722Proof.L2 _ _ _ Mo307722Proof.separableSpace_L2
      Mo307722Proof.diagCLM Mo307722Proof.not_finiteDimensional_L2
      Mo307722Proof.diagCLM_injective Mo307722Proof.diagCLM_denseRange
      Mo307722Proof.diagCLM_compact)
