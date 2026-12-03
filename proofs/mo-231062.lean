import OMAStatements.S_mo_231062

/-!
# Disproof of OMA.S_mo_231062.main

We refute the conjectured lower bound `maxWidth K / √2 ≤ minWidth K` for planar unimodal convex
curves using the Vesica Piscis lens `K = closedBall (0, -1/2) 1 ∩ closedBall (0, 1/2) 1`.

* `K` is compact, convex, with `0 ∈ interior K`.
* Its boundary is parametrized with period `T = 4π/3` by two circular arcs of radius `1` and
  angular span `2π/3`, satisfying `γ (t + 2π/3) = -γ t` and horizontal reflection symmetry
  `γ (2π/3 - t) = reflX (γ t)`.
* By these two symmetries, unimodality of `s ↦ dist (γ t₀) (γ (t₀ + s))` on `[0, 4π/3]` reduces to
  `t₀ ∈ [0, π/3]`, where it follows from elementary cosine monotonicity on `[0, π]` with peak at
  `m = 2π/3 - t₀`.
* Finally, `minWidth K ≤ width K (0, 1) ≤ 1` and `maxWidth K ≥ width K (1, 0) ≥ √3`, giving
  `√3 / √2 ≤ 1`, contradiction.
-/

namespace MO231062Disproof

open Set Metric
open scoped RealInnerProductSpace
open OMA.S_mo_231062

abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def mkE (a b : ℝ) : E2 :=
  WithLp.toLp 2 ![a, b]

@[simp]
private lemma mkE_zero (a b : ℝ) : mkE a b 0 = a := rfl

@[simp]
private lemma mkE_one (a b : ℝ) : mkE a b 1 = b := rfl

private lemma mkE_ext {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma neg_mkE (a b : ℝ) : -mkE a b = mkE (-a) (-b) := by
  apply mkE_ext <;> simp

private lemma norm_sq_E2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_E2 (x y : E2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_E2]
  rfl

private lemma inner_E2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma continuous_mkE {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => mkE (f t) (g t)) := by
  have heq : (fun t => mkE (f t) (g t)) = fun t => f t • mkE 1 0 + g t • mkE 0 1 := by
    funext t
    apply mkE_ext <;> simp
  rw [heq]
  exact (hf.smul continuous_const).add (hg.smul continuous_const)

-- ============================================================
-- Section 1: The Vesica Piscis lens K and its frontier
-- ============================================================

private noncomputable def c₁ : E2 := mkE 0 (-(1 / 2))
private noncomputable def c₂ : E2 := mkE 0 (1 / 2)

private def K : Set E2 := closedBall c₁ 1 ∩ closedBall c₂ 1

private lemma mem_K_iff (x : E2) :
    x ∈ K ↔ x 0 ^ 2 + (x 1 + 1 / 2) ^ 2 ≤ 1 ∧ x 0 ^ 2 + (x 1 - 1 / 2) ^ 2 ≤ 1 := by
  simp only [K, mem_inter_iff, mem_closedBall]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : dist x c₁ ^ 2 ≤ 1 ^ 2 := by nlinarith [dist_nonneg (x := x) (y := c₁)]
    have h2' : dist x c₂ ^ 2 ≤ 1 ^ 2 := by nlinarith [dist_nonneg (x := x) (y := c₂)]
    rw [dist_sq_E2] at h1' h2'
    simp only [c₁, c₂, mkE_zero, mkE_one] at h1' h2'
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h1' : dist x c₁ ^ 2 ≤ 1 ^ 2 := by
      rw [dist_sq_E2]; simp only [c₁, mkE_zero, mkE_one]; linarith
    have h2' : dist x c₂ ^ 2 ≤ 1 ^ 2 := by
      rw [dist_sq_E2]; simp only [c₂, mkE_zero, mkE_one]; linarith
    constructor <;> nlinarith [dist_nonneg (x := x) (y := c₁), dist_nonneg (x := x) (y := c₂)]

private lemma isCompact_K : IsCompact K :=
  (isCompact_closedBall c₁ 1).inter_right isClosed_closedBall

private lemma isClosed_K : IsClosed K :=
  isClosed_closedBall.inter isClosed_closedBall

private lemma convex_K : Convex ℝ K :=
  (convex_closedBall c₁ 1).inter (convex_closedBall c₂ 1)

private lemma neg_mem_K {x : E2} (hx : x ∈ K) : -x ∈ K := by
  rw [mem_K_iff] at hx ⊢
  change (-x 0) ^ 2 + (-x 1 + 1 / 2) ^ 2 ≤ 1 ∧ (-x 0) ^ 2 + (-x 1 - 1 / 2) ^ 2 ≤ 1
  constructor <;> nlinarith

private lemma interior_K_eq : interior K = ball c₁ 1 ∩ ball c₂ 1 := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_interior] at hx
    rcases hx with ⟨U, hUK, hUopen, hxU⟩
    rw [Metric.isOpen_iff] at hUopen
    rcases hUopen x hxU with ⟨ε, hε, hball⟩
    have hxK : x ∈ K := hUK hxU
    have hx1 : dist x c₁ ≤ 1 := hxK.1
    have hx2 : dist x c₂ ≤ 1 := hxK.2
    refine ⟨?_, ?_⟩
    · rw [mem_ball]
      by_contra hge
      push Not at hge
      have hdist : dist x c₁ = 1 := le_antisymm hx1 hge
      set y : E2 := c₁ + (1 + ε / 2) • (x - c₁)
      have hy_ball : y ∈ ball x ε := by
        rw [mem_ball, dist_eq_norm]
        have hsub : y - x = (ε / 2) • (x - c₁) := by
          simp only [y]
          module
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hdist, mul_one]
        linarith
      have hyK : dist y c₁ ≤ 1 := (hUK (hball hy_ball)).1
      have hy_dist : dist y c₁ = 1 + ε / 2 := by
        rw [dist_eq_norm]
        have hsub : y - c₁ = (1 + ε / 2) • (x - c₁) := by
          simp only [y]
          module
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hdist, mul_one]
      linarith
    · rw [mem_ball]
      by_contra hge
      push Not at hge
      have hdist : dist x c₂ = 1 := le_antisymm hx2 hge
      set y : E2 := c₂ + (1 + ε / 2) • (x - c₂)
      have hy_ball : y ∈ ball x ε := by
        rw [mem_ball, dist_eq_norm]
        have hsub : y - x = (ε / 2) • (x - c₂) := by
          simp only [y]
          module
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hdist, mul_one]
        linarith
      have hyK : dist y c₂ ≤ 1 := (hUK (hball hy_ball)).2
      have hy_dist : dist y c₂ = 1 + ε / 2 := by
        rw [dist_eq_norm]
        have hsub : y - c₂ = (1 + ε / 2) • (x - c₂) := by
          simp only [y]
          module
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hdist, mul_one]
      linarith
  · exact interior_maximal (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
      (isOpen_ball.inter isOpen_ball)

private lemma zero_mem_interior_K : (0 : E2) ∈ interior K := by
  rw [interior_K_eq, mem_inter_iff, mem_ball, mem_ball]
  have h1 : dist (0 : E2) c₁ ^ 2 < 1 ^ 2 := by
    rw [dist_sq_E2]; simp [c₁]; norm_num
  have h2 : dist (0 : E2) c₂ ^ 2 < 1 ^ 2 := by
    rw [dist_sq_E2]; simp [c₂]; norm_num
  constructor <;> nlinarith [dist_nonneg (x := (0 : E2)) (y := c₁),
    dist_nonneg (x := (0 : E2)) (y := c₂)]

private lemma interior_K_nonempty : (interior K).Nonempty :=
  ⟨0, zero_mem_interior_K⟩

private lemma mem_frontier_K_iff (x : E2) :
    x ∈ frontier K ↔
      (x 0 ^ 2 + (x 1 + 1 / 2) ^ 2 ≤ 1 ∧ x 0 ^ 2 + (x 1 - 1 / 2) ^ 2 ≤ 1) ∧
      (x 0 ^ 2 + (x 1 + 1 / 2) ^ 2 = 1 ∨ x 0 ^ 2 + (x 1 - 1 / 2) ^ 2 = 1) := by
  rw [frontier, isClosed_K.closure_eq, mem_sdiff, mem_K_iff, interior_K_eq,
    mem_inter_iff, mem_ball, mem_ball]
  have hd1 : dist x c₁ < 1 ↔ x 0 ^ 2 + (x 1 + 1 / 2) ^ 2 < 1 := by
    constructor
    · intro h
      have hsq : dist x c₁ ^ 2 < 1 ^ 2 := by nlinarith [dist_nonneg (x := x) (y := c₁)]
      rw [dist_sq_E2] at hsq; simp only [c₁, mkE_zero, mkE_one] at hsq; linarith
    · intro h
      have hsq : dist x c₁ ^ 2 < 1 ^ 2 := by
        rw [dist_sq_E2]; simp only [c₁, mkE_zero, mkE_one]; linarith
      nlinarith [dist_nonneg (x := x) (y := c₁)]
  have hd2 : dist x c₂ < 1 ↔ x 0 ^ 2 + (x 1 - 1 / 2) ^ 2 < 1 := by
    constructor
    · intro h
      have hsq : dist x c₂ ^ 2 < 1 ^ 2 := by nlinarith [dist_nonneg (x := x) (y := c₂)]
      rw [dist_sq_E2] at hsq; simp only [c₂, mkE_zero, mkE_one] at hsq; linarith
    · intro h
      have hsq : dist x c₂ ^ 2 < 1 ^ 2 := by
        rw [dist_sq_E2]; simp only [c₂, mkE_zero, mkE_one]; linarith
      nlinarith [dist_nonneg (x := x) (y := c₂)]
  rw [hd1, hd2]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    by_contra hne
    push Not at hne
    exact hnot ⟨lt_of_le_of_ne h1 hne.1, lt_of_le_of_ne h2 hne.2⟩
  · rintro ⟨⟨h1, h2⟩, heq⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro ⟨hl1, hl2⟩
    rcases heq with h | h <;> linarith

private lemma neg_mem_frontier_K {x : E2} (hx : x ∈ frontier K) : -x ∈ frontier K := by
  rw [mem_frontier_K_iff] at hx ⊢
  change ((-x 0) ^ 2 + (-x 1 + 1 / 2) ^ 2 ≤ 1 ∧ (-x 0) ^ 2 + (-x 1 - 1 / 2) ^ 2 ≤ 1) ∧
    ((-x 0) ^ 2 + (-x 1 + 1 / 2) ^ 2 = 1 ∨ (-x 0) ^ 2 + (-x 1 - 1 / 2) ^ 2 = 1)
  refine ⟨⟨by nlinarith [hx.1.2], by nlinarith [hx.1.1]⟩, ?_⟩
  rcases hx.2 with h | h
  · right; nlinarith
  · left; nlinarith

-- ============================================================
-- Section 2: Periodic boundary parametrization γ
-- ============================================================

private noncomputable def L : ℝ := 2 * Real.pi / 3
private noncomputable def T : ℝ := 4 * Real.pi / 3

private lemma L_pos : 0 < L := by unfold L; positivity
private lemma T_pos : 0 < T := by unfold T; positivity
private lemma T_eq_two_L : T = 2 * L := by unfold T L; ring

private noncomputable def arcTop (t : ℝ) : E2 :=
  mkE (Real.cos (Real.pi / 6 + t)) (Real.sin (Real.pi / 6 + t) - 1 / 2)

private lemma continuous_arcTop : Continuous arcTop := by
  unfold arcTop
  exact continuous_mkE
    (Real.continuous_cos.comp (continuous_const.add continuous_id))
    ((Real.continuous_sin.comp (continuous_const.add continuous_id)).sub continuous_const)

private lemma arcTop_zero : arcTop 0 = mkE (Real.sqrt 3 / 2) 0 := by
  unfold arcTop
  apply mkE_ext
  · simp [Real.cos_pi_div_six]
  · simp [Real.sin_pi_div_six]

private lemma arcTop_L : arcTop L = mkE (-(Real.sqrt 3 / 2)) 0 := by
  unfold arcTop L
  apply mkE_ext
  · have h : Real.pi / 6 + 2 * Real.pi / 3 = Real.pi - Real.pi / 6 := by ring
    simp [h, Real.cos_pi_sub, Real.cos_pi_div_six]
  · have h : Real.pi / 6 + 2 * Real.pi / 3 = Real.pi - Real.pi / 6 := by ring
    simp [h, Real.sin_pi_sub, Real.sin_pi_div_six]

private lemma neg_arcTop_zero : -arcTop 0 = arcTop L := by
  rw [arcTop_zero, arcTop_L, neg_mkE]
  simp

private lemma neg_arcTop_L : -arcTop L = arcTop 0 := by
  rw [← neg_arcTop_zero, neg_neg]

private noncomputable def reflX (p : E2) : E2 := mkE (-p 0) (p 1)

private lemma dist_reflX (p q : E2) : dist (reflX p) (reflX q) = dist p q := by
  have hsq : dist (reflX p) (reflX q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_E2, dist_sq_E2]
    simp only [reflX, mkE_zero, mkE_one]
    ring
  nlinarith [dist_nonneg (x := reflX p) (y := reflX q), dist_nonneg (x := p) (y := q)]

private lemma reflX_neg (p : E2) : reflX (-p) = -reflX p := by
  apply mkE_ext <;> simp [reflX]

private lemma arcTop_L_sub (u : ℝ) : arcTop (L - u) = reflX (arcTop u) := by
  unfold arcTop L reflX
  apply mkE_ext
  · have h : Real.pi / 6 + (2 * Real.pi / 3 - u) = Real.pi - (Real.pi / 6 + u) := by ring
    simp [h, Real.cos_pi_sub]
  · have h : Real.pi / 6 + (2 * Real.pi / 3 - u) = Real.pi - (Real.pi / 6 + u) := by ring
    simp [h, Real.sin_pi_sub]

private noncomputable def γ₀ (r : ℝ) : E2 :=
  if r ≤ L then arcTop r else -arcTop (r - L)

private lemma continuous_γ₀ : Continuous γ₀ := by
  unfold γ₀
  refine Continuous.if_le continuous_arcTop
    (continuous_arcTop.comp (continuous_id.sub continuous_const)).neg
    continuous_id continuous_const ?_
  intro x hx
  simp [hx, neg_arcTop_zero]

private noncomputable def remT (t : ℝ) : ℝ := Int.fract (t / T) * T

private lemma remT_nonneg (t : ℝ) : 0 ≤ remT t :=
  mul_nonneg (Int.fract_nonneg _) T_pos.le

private lemma remT_lt (t : ℝ) : remT t < T := by
  unfold remT
  have h := Int.fract_lt_one (t / T)
  nlinarith [T_pos]

private lemma remT_eq_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t < T) : remT t = t := by
  unfold remT
  have hdiv0 : 0 ≤ t / T := div_nonneg h0 T_pos.le
  have hdiv1 : t / T < 1 := (div_lt_one T_pos).mpr h1
  rw [Int.fract_eq_self.mpr ⟨hdiv0, hdiv1⟩, div_mul_cancel₀ _ T_pos.ne']

private lemma remT_add_T (t : ℝ) : remT (t + T) = remT t := by
  unfold remT
  have h : (t + T) / T = t / T + 1 := by field_simp [T_pos.ne']
  rw [h, Int.fract_add_one]

private lemma remT_eq_sub_floor (t : ℝ) : remT t = t - (⌊t / T⌋ : ℝ) * T := by
  unfold remT Int.fract
  field_simp [T_pos.ne']

private noncomputable def γ (t : ℝ) : E2 := γ₀ (remT t)

private lemma γ_periodic : Function.Periodic γ T := by
  intro t
  simp [γ, remT_add_T]

private lemma γ_eq_arcTop {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ L) : γ t = arcTop t := by
  have htT : t < T := by linarith [T_eq_two_L, L_pos]
  simp [γ, γ₀, remT_eq_self h0 htT, h1]

private lemma γ_eq_neg_arcTop {t : ℝ} (h0 : L ≤ t) (h1 : t < T) :
    γ t = -arcTop (t - L) := by
  have ht0 : 0 ≤ t := le_trans L_pos.le h0
  rw [γ, remT_eq_self ht0 h1, γ₀]
  split_ifs with hle
  · have heq : t = L := le_antisymm hle h0
    subst heq
    simp [neg_arcTop_zero]
  · rfl

private lemma γ_add_L (t : ℝ) : γ (t + L) = -γ t := by
  have hred : ∀ r : ℝ, 0 ≤ r → r < T → γ (r + L) = -γ r := by
    intro r hr0 hrT
    by_cases h : r < L
    · have h1 : L ≤ r + L := by linarith
      have h2 : r + L < T := by linarith [T_eq_two_L]
      rw [γ_eq_neg_arcTop h1 h2, γ_eq_arcTop hr0 h.le]
      simp
    · push Not at h
      have h1 : 0 ≤ r - L := by linarith
      have h2 : r - L ≤ L := by linarith [T_eq_two_L]
      have hper : γ (r + L) = γ (r - L) := by
        have heq : r + L = (r - L) + T := by linarith [T_eq_two_L]
        rw [heq, γ_periodic]
      rw [hper, γ_eq_arcTop h1 h2, γ_eq_neg_arcTop h hrT, neg_neg]
  have hshift : γ t = γ (remT t) := by
    rw [γ, γ, remT_eq_self (remT_nonneg t) (remT_lt t)]
  have hshiftL : γ (t + L) = γ (remT t + L) := by
    have hk : ∃ k : ℤ, t = remT t + k * T := ⟨⌊t / T⌋, by linarith [remT_eq_sub_floor t]⟩
    rcases hk with ⟨k, hk⟩
    have h1 : t + L = (remT t + L) + k * T := by linarith
    rw [h1, γ_periodic.int_mul k]
  rw [hshiftL, hshift]
  exact hred (remT t) (remT_nonneg t) (remT_lt t)

private lemma γ_L_sub (t : ℝ) : γ (L - t) = reflX (γ t) := by
  have hbase : ∀ r : ℝ, 0 ≤ r → r < L → γ (L - r) = reflX (γ r) := by
    intro r hr0 hrL
    rw [γ_eq_arcTop (by linarith) (by linarith), γ_eq_arcTop hr0 hrL.le, arcTop_L_sub]
  have hred : ∀ r : ℝ, 0 ≤ r → r < T → γ (L - r) = reflX (γ r) := by
    intro r hr0 hrT
    by_cases h : r < L
    · exact hbase r hr0 h
    · push Not at h
      have h1 : 0 ≤ r - L := by linarith
      have h2 : r - L < L := by linarith [T_eq_two_L]
      have hsub : L - r = (L - (r - L)) - L := by ring
      have hstep : γ (L - r) = -γ (L - (r - L)) := by
        have h' := γ_add_L (L - r)
        have heq : L - r + L = L - (r - L) := by ring
        rw [heq] at h'
        exact neg_eq_iff_eq_neg.mp h'.symm
      have hr : γ r = -γ (r - L) := by
        have heq : r = (r - L) + L := by ring
        conv_lhs => rw [heq]
        exact γ_add_L (r - L)
      rw [hstep, hr, reflX_neg, hbase (r - L) h1 h2]
  have hk : ∃ k : ℤ, t = remT t + k * T := ⟨⌊t / T⌋, by linarith [remT_eq_sub_floor t]⟩
  rcases hk with ⟨k, hk⟩
  have h1 : γ t = γ (remT t) := by
    conv_lhs => rw [hk]
    exact γ_periodic.int_mul k (remT t)
  have h2 : γ (L - t) = γ (L - remT t) := by
    have heq : L - t = (L - remT t) + (-k : ℤ) * T := by push_cast; linarith
    conv_lhs => rw [heq]
    exact γ_periodic.int_mul (-k) (L - remT t)
  rw [h1, h2]
  exact hred (remT t) (remT_nonneg t) (remT_lt t)

private lemma continuous_γ : Continuous γ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set k : ℤ := ⌊t₀ / T⌋
  have hk_le : (k : ℝ) * T ≤ t₀ := by
    have h := Int.floor_le (t₀ / T)
    have := mul_le_mul_of_nonneg_right h T_pos.le
    rwa [div_mul_cancel₀ _ T_pos.ne'] at this
  have hk_lt : t₀ < ((k : ℝ) + 1) * T := by
    have h := Int.lt_floor_add_one (t₀ / T)
    have := mul_lt_mul_of_pos_right h T_pos
    rwa [div_mul_cancel₀ _ T_pos.ne'] at this
  by_cases heq : t₀ = (k : ℝ) * T
  · -- At period boundary k * T, match with a piecewise continuous function on (k*T - L, k*T + L)
    set g : ℝ → E2 := fun t =>
      if t ≤ (k : ℝ) * T then -arcTop (t - (k : ℝ) * T + L) else arcTop (t - (k : ℝ) * T)
    have hg_cont : Continuous g := by
      refine Continuous.if_le
        (continuous_arcTop.comp ((continuous_id.sub continuous_const).add continuous_const)).neg
        (continuous_arcTop.comp (continuous_id.sub continuous_const))
        continuous_id continuous_const ?_
      intro x hx
      simp [hx, neg_arcTop_L]
    have hEv : γ =ᶠ[nhds t₀] g := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Ioo ((k : ℝ) * T - L) ((k : ℝ) * T + L),
        IsOpen.mem_nhds isOpen_Ioo ⟨by linarith [L_pos], by linarith [L_pos]⟩, ?_⟩
      intro t ht
      have hper : γ t = γ (t - (k : ℝ) * T) := by
        have heq' : t = (t - (k : ℝ) * T) + k * T := by ring
        conv_lhs => rw [heq']
        exact γ_periodic.int_mul k (t - (k : ℝ) * T)
      rw [hper]
      simp only [g]
      by_cases hle : t ≤ (k : ℝ) * T
      · rw [if_pos hle]
        by_cases hlt : t < (k : ℝ) * T
        · have heq2 : t - (k : ℝ) * T = (t - (k : ℝ) * T + L) - L := by ring
          have h1 : 0 < t - (k : ℝ) * T + L := by linarith [ht.1]
          have h2 : t - (k : ℝ) * T + L < L := by linarith
          have hstep := γ_add_L (t - (k : ℝ) * T)
          have heq3 : t - (k : ℝ) * T + L = t - (k : ℝ) * T + L := rfl
          rw [γ_eq_arcTop h1.le h2.le] at hstep
          exact neg_eq_iff_eq_neg.mp hstep.symm
        · have ht_eq : t = (k : ℝ) * T := le_antisymm hle (not_lt.mp hlt)
          rw [ht_eq, sub_self, zero_add, γ_eq_arcTop le_rfl L_pos.le, neg_arcTop_L]
      · rw [if_neg hle]
        push Not at hle
        exact γ_eq_arcTop (by linarith) (by linarith [ht.2])
    exact hg_cont.continuousAt.congr hEv.symm
  · -- Strictly inside (k * T, (k + 1) * T), γ t = γ₀ (t - k * T)
    have hlt_left : (k : ℝ) * T < t₀ := lt_of_le_of_ne hk_le (Ne.symm heq)
    set g : ℝ → E2 := fun t => γ₀ (t - (k : ℝ) * T)
    have hg_cont : Continuous g := continuous_γ₀.comp (continuous_id.sub continuous_const)
    have hEv : γ =ᶠ[nhds t₀] g := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T),
        IsOpen.mem_nhds isOpen_Ioo ⟨hlt_left, hk_lt⟩, ?_⟩
      intro t ht
      have hper : γ t = γ (t - (k : ℝ) * T) := by
        have heq' : t = (t - (k : ℝ) * T) + k * T := by ring
        conv_lhs => rw [heq']
        exact γ_periodic.int_mul k (t - (k : ℝ) * T)
      rw [hper, γ, remT_eq_self (by linarith [ht.1]) (by linarith [ht.2])]
    exact hg_cont.continuousAt.congr hEv.symm

private lemma sin_gt_half_of_Ioo {θ : ℝ} (h1 : Real.pi / 6 < θ) (h2 : θ < 5 * Real.pi / 6) :
    1 / 2 < Real.sin θ := by
  by_cases hmid : θ ≤ Real.pi / 2
  · rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hmid⟩ h1
  · push Not at hmid
    rw [← Real.sin_pi_div_six, ← Real.sin_pi_sub θ]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith)

private lemma sin_ge_half_of_Icc {θ : ℝ} (h1 : Real.pi / 6 ≤ θ) (h2 : θ ≤ 5 * Real.pi / 6) :
    1 / 2 ≤ Real.sin θ := by
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · simp [Real.sin_pi_div_six]
  · rcases eq_or_lt_of_le h2 with rfl | h2'
    · have h : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
      rw [h, Real.sin_pi_sub, Real.sin_pi_div_six]
    · exact (sin_gt_half_of_Ioo h1' h2').le

private lemma γ_injOn : InjOn γ (Ico 0 T) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hL : L = 2 * Real.pi / 3 := rfl
  have hT : T = 4 * Real.pi / 3 := rfl
  by_cases h1 : t₁ < L <;> by_cases h2 : t₂ < L
  · rw [γ_eq_arcTop ht₁.1 h1.le, γ_eq_arcTop ht₂.1 h2.le] at heq
    have hx := congrArg (fun p : E2 => p 0) heq
    simp only [arcTop, mkE_zero] at hx
    have hinj := Real.strictAntiOn_cos.injOn
      ⟨by linarith [ht₁.1, Real.pi_pos], by linarith [h1, hL, Real.pi_pos]⟩
      ⟨by linarith [ht₂.1, Real.pi_pos], by linarith [h2, hL, Real.pi_pos]⟩
      hx
    linarith
  · push Not at h2
    exfalso
    rw [γ_eq_arcTop ht₁.1 h1.le, γ_eq_neg_arcTop h2 ht₂.2] at heq
    have hx := congrArg (fun p : E2 => p 0) heq
    have hy := congrArg (fun p : E2 => p 1) heq
    simp only [arcTop, neg_mkE, mkE_zero, mkE_one] at hx hy
    have hs1 : 1 / 2 ≤ Real.sin (Real.pi / 6 + t₁) :=
      sin_ge_half_of_Icc (by linarith [ht₁.1]) (by linarith [h1, hL])
    have hs2 : 1 / 2 ≤ Real.sin (Real.pi / 6 + (t₂ - L)) :=
      sin_ge_half_of_Icc (by linarith) (by linarith [ht₂.2, hL, hT])
    have hy1 : Real.sin (Real.pi / 6 + t₁) = 1 / 2 := by linarith
    have hy2 : Real.sin (Real.pi / 6 + (t₂ - L)) = 1 / 2 := by linarith
    have ht1_zero : t₁ = 0 := by
      by_contra hne
      have hpos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm hne)
      have hgt := sin_gt_half_of_Ioo (θ := Real.pi / 6 + t₁)
        (by linarith) (by linarith [h1, hL])
      linarith
    have ht2_L : t₂ = L := by
      by_contra hne
      have hpos : L < t₂ := lt_of_le_of_ne h2 (Ne.symm hne)
      have hgt := sin_gt_half_of_Ioo (θ := Real.pi / 6 + (t₂ - L))
        (by linarith) (by linarith [ht₂.2, hL, hT])
      linarith
    rw [ht1_zero, ht2_L] at hx
    simp [Real.cos_pi_div_six] at hx
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · push Not at h1
    exfalso
    rw [γ_eq_neg_arcTop h1 ht₁.2, γ_eq_arcTop ht₂.1 h2.le] at heq
    have hx := congrArg (fun p : E2 => p 0) heq
    have hy := congrArg (fun p : E2 => p 1) heq
    simp only [arcTop, neg_mkE, mkE_zero, mkE_one] at hx hy
    have hs1 : 1 / 2 ≤ Real.sin (Real.pi / 6 + (t₁ - L)) :=
      sin_ge_half_of_Icc (by linarith) (by linarith [ht₁.2, hL, hT])
    have hs2 : 1 / 2 ≤ Real.sin (Real.pi / 6 + t₂) :=
      sin_ge_half_of_Icc (by linarith [ht₂.1]) (by linarith [h2, hL])
    have hy1 : Real.sin (Real.pi / 6 + (t₁ - L)) = 1 / 2 := by linarith
    have hy2 : Real.sin (Real.pi / 6 + t₂) = 1 / 2 := by linarith
    have ht1_L : t₁ = L := by
      by_contra hne
      have hpos : L < t₁ := lt_of_le_of_ne h1 (Ne.symm hne)
      have hgt := sin_gt_half_of_Ioo (θ := Real.pi / 6 + (t₁ - L))
        (by linarith) (by linarith [ht₁.2, hL, hT])
      linarith
    have ht2_zero : t₂ = 0 := by
      by_contra hne
      have hpos : 0 < t₂ := lt_of_le_of_ne ht₂.1 (Ne.symm hne)
      have hgt := sin_gt_half_of_Ioo (θ := Real.pi / 6 + t₂)
        (by linarith) (by linarith [h2, hL])
      linarith
    rw [ht1_L, ht2_zero] at hx
    simp [Real.cos_pi_div_six] at hx
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · push Not at h1 h2
    rw [γ_eq_neg_arcTop h1 ht₁.2, γ_eq_neg_arcTop h2 ht₂.2] at heq
    have heq' : arcTop (t₁ - L) = arcTop (t₂ - L) := neg_inj.mp heq
    have hx := congrArg (fun p : E2 => p 0) heq'
    simp only [arcTop, mkE_zero] at hx
    have hinj := Real.strictAntiOn_cos.injOn
      ⟨by linarith [Real.pi_pos], by linarith [ht₁.2, hL, hT, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [ht₂.2, hL, hT, Real.pi_pos]⟩
      hx
    linarith

private lemma arcTop_mem_frontier {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ L) :
    arcTop t ∈ frontier K := by
  rw [mem_frontier_K_iff]
  simp only [arcTop, mkE_zero, mkE_one]
  have hsc : Real.cos (Real.pi / 6 + t) ^ 2 + Real.sin (Real.pi / 6 + t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hs : 1 / 2 ≤ Real.sin (Real.pi / 6 + t) :=
    sin_ge_half_of_Icc (by linarith) (by unfold L at h1; linarith)
  refine ⟨⟨by linarith, by nlinarith⟩, Or.inl (by linarith)⟩

private lemma γ_image_eq_frontier : γ '' Ico 0 T = frontier K := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    by_cases h : t ≤ L
    · rw [γ_eq_arcTop ht.1 h]
      exact arcTop_mem_frontier ht.1 h
    · push Not at h
      rw [γ_eq_neg_arcTop h.le ht.2]
      exact neg_mem_frontier_K (arcTop_mem_frontier (by linarith) (by linarith [ht.2, T_eq_two_L]))
  · -- Every x ∈ frontier K lies in γ '' Ico 0 T
    have hupper : ∀ x : E2, x ∈ frontier K → 0 ≤ x 1 → ∃ t ∈ Icc 0 L, arcTop t = x := by
      intro x hx hy
      rw [mem_frontier_K_iff] at hx
      have h1 : x 0 ^ 2 + (x 1 + 1 / 2) ^ 2 = 1 := by
        rcases hx.2 with h | h
        · exact h
        · nlinarith [hx.1.1, hy]
      have hx0_le : x 0 ≤ Real.sqrt 3 / 2 := by
        have hsq : x 0 ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
        nlinarith [Real.sqrt_nonneg 3]
      have hx0_ge : -(Real.sqrt 3 / 2) ≤ x 0 := by
        have hsq : x 0 ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
        nlinarith [Real.sqrt_nonneg 3]
      have hx0_abs : -1 ≤ x 0 ∧ x 0 ≤ 1 := by
        constructor <;> nlinarith [h1]
      set θ : ℝ := Real.arccos (x 0)
      have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
      have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
      have hcosθ : Real.cos θ = x 0 := Real.cos_arccos hx0_abs.1 hx0_abs.2
      have hsinθ : Real.sin θ = x 1 + 1 / 2 := by
        rw [Real.sin_arccos]
        have hpos : 0 ≤ x 1 + 1 / 2 := by linarith
        have hsq : (x 1 + 1 / 2) ^ 2 = 1 - x 0 ^ 2 := by linarith
        rw [← hsq, Real.sqrt_sq hpos]
      have hθ_ge : Real.pi / 6 ≤ θ := by
        by_contra hlt
        push Not at hlt
        have hgt := Real.strictAntiOn_cos ⟨hθ0, hθpi⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
        rw [hcosθ, Real.cos_pi_div_six] at hgt
        linarith
      have hθ_le : θ ≤ 5 * Real.pi / 6 := by
        by_contra hgt
        push Not at hgt
        have hlt := Real.strictAntiOn_cos
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨hθ0, hθpi⟩ hgt
        have h5 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
          have h' : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
          rw [h', Real.cos_pi_sub, Real.cos_pi_div_six]
        rw [hcosθ, h5] at hlt
        linarith
      refine ⟨θ - Real.pi / 6, ⟨by linarith, by unfold L; linarith⟩, ?_⟩
      apply mkE_ext
      · simp [arcTop, hcosθ]
      · simp [arcTop, hsinθ]
    intro x hx
    by_cases hy : 0 ≤ x 1
    · rcases hupper x hx hy with ⟨t, ⟨ht0, htL⟩, htx⟩
      refine ⟨t, ⟨ht0, by linarith [T_eq_two_L, L_pos]⟩, ?_⟩
      rw [γ_eq_arcTop ht0 htL, htx]
    · push Not at hy
      have hneg : -x ∈ frontier K := neg_mem_frontier_K hx
      have hnegy : 0 ≤ (-x) 1 := by change 0 ≤ -x 1; linarith
      rcases hupper (-x) hneg hnegy with ⟨t, ⟨ht0, htL⟩, htx⟩
      have ht_lt_L : t < L := by
        by_contra hge
        have heq : t = L := le_antisymm htL (not_lt.mp hge)
        rw [heq, arcTop_L] at htx
        have h1 := congrArg (fun p : E2 => p 1) htx
        simp only [mkE_one] at h1
        change (0 : ℝ) = -x 1 at h1
        linarith
      refine ⟨t + L, ⟨by linarith [L_pos], by linarith [T_eq_two_L]⟩, ?_⟩
      rw [γ_add_L, γ_eq_arcTop ht0 htL, htx, neg_neg]

private lemma isBoundaryParam_K : IsBoundaryParam K γ T :=
  ⟨T_pos, continuous_γ, γ_periodic, γ_injOn, γ_image_eq_frontier⟩

-- ============================================================
-- Section 3: Unimodality of s ↦ dist (γ t₀) (γ (t₀ + s))
-- ============================================================

private lemma dist_arcTop_sq (u v : ℝ) :
    dist (arcTop u) (arcTop v) ^ 2 = 2 - 2 * Real.cos (v - u) := by
  rw [dist_sq_E2]
  simp only [arcTop, mkE_zero, mkE_one]
  have hdiff : (Real.pi / 6 + v) - (Real.pi / 6 + u) = v - u := by ring
  have hcos := Real.cos_sub (Real.pi / 6 + v) (Real.pi / 6 + u)
  rw [hdiff] at hcos
  have h1 := Real.cos_sq_add_sin_sq (Real.pi / 6 + u)
  have h2 := Real.cos_sq_add_sin_sq (Real.pi / 6 + v)
  nlinarith

/-- Key half-angle identity for distance squared from `arcTop t₀` to `-arcTop u` (bottom arc). -/
private lemma dist_arcTop_neg_arcTop_sq (t₀ u : ℝ) :
    dist (arcTop t₀) (-arcTop u) ^ 2 =
      4 * Real.sin ((Real.pi / 3 - t₀) / 2) ^ 2 + 1 -
        4 * Real.sin ((Real.pi / 3 - t₀) / 2) *
          Real.cos ((-5 * Real.pi / 6 + u) + (Real.pi / 3 - t₀) / 2) := by
  set α : ℝ := Real.pi / 3 - t₀
  set ψ : ℝ := -5 * Real.pi / 6 + u
  have hθ0 : Real.pi / 6 + t₀ = Real.pi / 2 - α := by simp only [α]; ring
  have hu : Real.pi / 6 + u = ψ + Real.pi := by simp only [ψ]; ring
  rw [dist_sq_E2]
  simp only [arcTop, neg_mkE, mkE_zero, mkE_one, hθ0, hu,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_add_pi, Real.sin_add_pi]
  have hsin_dbl : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have h := Real.sin_two_mul (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rwa [h2] at h
  have hcos_dbl : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul' (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at h
    have hsq := Real.cos_sq_add_sin_sq (α / 2)
    linarith
  have hcos_alpha : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by linarith
  have hcos_add : Real.cos (ψ + α / 2) =
      Real.cos ψ * Real.cos (α / 2) - Real.sin ψ * Real.sin (α / 2) :=
    Real.cos_add ψ (α / 2)
  have hψ : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  have hα2 : Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α / 2)
  rw [hsin_dbl, hcos_alpha, hcos_add]
  nlinarith [hψ, hα2]

private lemma dist_le_iff_sq_le (x y z w : E2) :
    dist x y ≤ dist z w ↔ dist x y ^ 2 ≤ dist z w ^ 2 := by
  constructor
  · intro h; nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := z) (y := w)]
  · intro h; nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := z) (y := w)]

private lemma cos_monoOn_Icc_neg_pi_zero : MonotoneOn Real.cos (Icc (-Real.pi) 0) := by
  intro a ha b hb hab
  have h := Real.antitoneOn_cos (a := -b) (b := -a)
    ⟨by linarith [hb.2], by linarith [hb.1]⟩
    ⟨by linarith [ha.2], by linarith [ha.1]⟩
    (by linarith)
  simpa [Real.cos_neg] using h

/-- Unimodality for starting points `t₀ ∈ [0, π/3]` (right half of top arc), peak at `m = L - t₀`. -/
private lemma unimodal_right_top {t₀ : ℝ} (ht0 : 0 ≤ t₀) (ht1 : t₀ ≤ Real.pi / 3) :
    UnimodalOn (fun s => dist (γ t₀) (γ (t₀ + s))) 0 T := by
  have htL : t₀ ≤ L := by unfold L; linarith [Real.pi_pos]
  have hγt0 : γ t₀ = arcTop t₀ := γ_eq_arcTop ht0 htL
  refine ⟨L - t₀, ⟨by linarith, by linarith [T_eq_two_L, L_pos]⟩, ?_, ?_⟩
  · -- Monotone on [0, L - t₀]: both points lie on top arc, dist² = 2 - 2 cos s
    intro s₁ hs₁ s₂ hs₂ hle
    rw [dist_le_iff_sq_le, hγt0,
      γ_eq_arcTop (by linarith [hs₁.1]) (by linarith [hs₁.2]),
      γ_eq_arcTop (by linarith [hs₂.1]) (by linarith [hs₂.2]),
      dist_arcTop_sq, dist_arcTop_sq]
    have hc := Real.antitoneOn_cos
      ⟨hs₁.1, by unfold L at hs₁; linarith [hs₁.2, Real.pi_pos]⟩
      ⟨hs₂.1, by unfold L at hs₂; linarith [hs₂.2, Real.pi_pos]⟩ hle
    have hsub1 : t₀ + s₁ - t₀ = s₁ := by ring
    have hsub2 : t₀ + s₂ - t₀ = s₂ := by ring
    rw [hsub1, hsub2]
    linarith
  · -- Antitone on [L - t₀, T]: split at T - t₀ into bottom arc [L - t₀, T - t₀] and top arc [T - t₀, T]
    have hbot : AntitoneOn (fun s => dist (γ t₀) (γ (t₀ + s))) (Icc (L - t₀) (T - t₀)) := by
      intro s₁ hs₁ s₂ hs₂ hle
      have hpt : ∀ s ∈ Icc (L - t₀) (T - t₀),
          γ (t₀ + s) = -arcTop (t₀ + s - L) := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with heq | hlt
        · have hsum : t₀ + s = T := by linarith
          have hper : γ T = γ 0 := by
            have := γ_periodic 0
            simpa using this
          rw [hsum, hper, γ_eq_arcTop le_rfl L_pos.le]
          have hsub : T - L = L := by linarith [T_eq_two_L]
          rw [hsub, neg_arcTop_L]
        · exact γ_eq_neg_arcTop (by linarith [hs.1]) (by linarith)
      rw [dist_le_iff_sq_le, hγt0, hpt s₁ hs₁, hpt s₂ hs₂,
        dist_arcTop_neg_arcTop_sq, dist_arcTop_neg_arcTop_sq]
      set α : ℝ := Real.pi / 3 - t₀
      have hα0 : 0 ≤ α := by simp only [α]; linarith
      have hα1 : α ≤ Real.pi / 3 := by simp only [α]; linarith
      have hsin_nn : 0 ≤ Real.sin (α / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have hL : L = 2 * Real.pi / 3 := rfl
      have hT : T = 4 * Real.pi / 3 := rfl
      have hc := cos_monoOn_Icc_neg_pi_zero
        (a := -5 * Real.pi / 6 + (t₀ + s₁ - L) + α / 2)
        (b := -5 * Real.pi / 6 + (t₀ + s₂ - L) + α / 2)
        ⟨by linarith [hs₁.1, hα0], by linarith [hs₁.2, hα1, hL, hT]⟩
        ⟨by linarith [hs₂.1, hα0], by linarith [hs₂.2, hα1, hL, hT]⟩
        (by linarith)
      nlinarith
    have htop : AntitoneOn (fun s => dist (γ t₀) (γ (t₀ + s))) (Icc (T - t₀) T) := by
      intro s₁ hs₁ s₂ hs₂ hle
      have hpt : ∀ s ∈ Icc (T - t₀) T,
          γ (t₀ + s) = arcTop (t₀ + s - T) := by
        intro s hs
        have hper : γ (t₀ + s) = γ (t₀ + s - T) := by
          have heq : t₀ + s = (t₀ + s - T) + T := by ring
          conv_lhs => rw [heq]
          exact γ_periodic _
        rw [hper]
        exact γ_eq_arcTop (by linarith [hs.1]) (by linarith [hs.2, htL])
      rw [dist_le_iff_sq_le, hγt0, hpt s₁ hs₁, hpt s₂ hs₂, dist_arcTop_sq, dist_arcTop_sq]
      have hsub1 : t₀ + s₁ - T - t₀ = -(T - s₁) := by ring
      have hsub2 : t₀ + s₂ - T - t₀ = -(T - s₂) := by ring
      rw [hsub1, hsub2, Real.cos_neg, Real.cos_neg]
      have hc := Real.antitoneOn_cos (a := T - s₂) (b := T - s₁)
        ⟨by linarith [hs₂.2], by linarith [hs₂.1, ht1, Real.pi_pos]⟩
        ⟨by linarith [hs₁.2], by linarith [hs₁.1, ht1, Real.pi_pos]⟩
        (by linarith)
      linarith
    -- Glue the two antitone pieces at T - t₀
    intro s₁ hs₁ s₂ hs₂ hle
    by_cases h1 : s₁ ≤ T - t₀
    · by_cases h2 : s₂ ≤ T - t₀
      · exact hbot ⟨hs₁.1, h1⟩ ⟨hs₂.1, h2⟩ hle
      · push Not at h2
        have hmid_mem1 : T - t₀ ∈ Icc (L - t₀) (T - t₀) :=
          ⟨by linarith [T_eq_two_L, L_pos], le_rfl⟩
        have hmid_mem2 : T - t₀ ∈ Icc (T - t₀) T := ⟨le_rfl, by linarith⟩
        exact le_trans (htop hmid_mem2 ⟨h2.le, hs₂.2⟩ h2.le) (hbot ⟨hs₁.1, h1⟩ hmid_mem1 h1)
    · push Not at h1
      exact htop ⟨h1.le, hs₁.2⟩ ⟨by linarith, hs₂.2⟩ hle

private lemma unimodal_all (t₀ : ℝ) :
    UnimodalOn (fun s => dist (γ t₀) (γ (t₀ + s))) 0 T := by
  -- First reduce t₀ modulo L via γ (t + L) = -γ t
  have hshift : ∀ a : ℝ,
      UnimodalOn (fun s => dist (γ a) (γ (a + s))) 0 T →
      UnimodalOn (fun s => dist (γ (a + L)) (γ (a + L + s))) 0 T := by
    intro a ha
    have heq : (fun s => dist (γ (a + L)) (γ (a + L + s))) =
        (fun s => dist (γ a) (γ (a + s))) := by
      ext s
      have hsum : a + L + s = (a + s) + L := by ring
      rw [hsum, γ_add_L, γ_add_L, dist_neg_neg]
    rwa [heq]
  have hred_L : ∀ r : ℝ, 0 ≤ r → r ≤ L →
      UnimodalOn (fun s => dist (γ r) (γ (r + s))) 0 T := by
    intro r hr0 hrL
    by_cases hhalf : r ≤ Real.pi / 3
    · exact unimodal_right_top hr0 hhalf
    · push Not at hhalf
      set r' : ℝ := L - r
      have hr'0 : 0 ≤ r' := by simp only [r']; linarith
      have hr'1 : r' ≤ Real.pi / 3 := by simp only [r', L]; linarith
      rcases unimodal_right_top hr'0 hr'1 with ⟨m', ⟨hm'0, hm'T⟩, hmono', hanti'⟩
      have hsym : ∀ s : ℝ, dist (γ r) (γ (r + s)) = dist (γ r') (γ (r' + (T - s))) := by
        intro s
        have hr_g : γ r = reflX (γ r') := by
          rw [← γ_L_sub]
          congr 1
          simp only [r']
          ring
        have hrs_g : γ (r + s) = reflX (γ (r' - s)) := by
          rw [← γ_L_sub]
          congr 1
          simp only [r']
          ring
        rw [hr_g, hrs_g, dist_reflX]
        have hper : γ (r' + (T - s)) = γ (r' - s) := by
          have heq : r' + (T - s) = (r' - s) + T := by ring
          rw [heq, γ_periodic]
        rw [hper]
      refine ⟨T - m', ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · intro s₁ hs₁ s₂ hs₂ hle
        dsimp only
        rw [hsym s₁, hsym s₂]
        exact hanti' ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
          ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩ (by linarith)
      · intro s₁ hs₁ s₂ hs₂ hle
        dsimp only
        rw [hsym s₁, hsym s₂]
        exact hmono' ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
          ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩ (by linarith)
  -- Reduce arbitrary t₀ into [0, T), then [0, L]
  have hk : ∃ k : ℤ, t₀ = remT t₀ + k * T := ⟨⌊t₀ / T⌋, by linarith [remT_eq_sub_floor t₀]⟩
  rcases hk with ⟨k, hk⟩
  have heq : (fun s => dist (γ t₀) (γ (t₀ + s))) =
      (fun s => dist (γ (remT t₀)) (γ (remT t₀ + s))) := by
    ext s
    have hγ1 : γ t₀ = γ (remT t₀) := by
      conv_lhs => rw [hk]
      exact γ_periodic.int_mul k (remT t₀)
    have hγ2 : γ (t₀ + s) = γ (remT t₀ + s) := by
      have h2 : t₀ + s = (remT t₀ + s) + k * T := by linarith
      conv_lhs => rw [h2]
      exact γ_periodic.int_mul k (remT t₀ + s)
    rw [hγ1, hγ2]
  rw [heq]
  set r := remT t₀
  have hr0 : 0 ≤ r := remT_nonneg t₀
  have hrT : r < T := remT_lt t₀
  by_cases h : r ≤ L
  · exact hred_L r hr0 h
  · push Not at h
    have heq2 : r = (r - L) + L := by ring
    rw [heq2]
    exact hshift (r - L) (hred_L (r - L) (by linarith) (by linarith [T_eq_two_L]))

private lemma isUnimodalCurve_K : IsUnimodalCurve K :=
  ⟨γ, T, isBoundaryParam_K, unimodal_all⟩

-- ============================================================
-- Section 4: Width bounds (minWidth K ≤ 1, maxWidth K ≥ √3)
-- ============================================================

private lemma zero_mem_K : (0 : E2) ∈ K := by
  rw [mem_K_iff]
  simp
  norm_num

private lemma width_nonneg (u : E2) : 0 ≤ width K u := by
  unfold width
  have hne : ((fun x => ⟪x, u⟫) '' K).Nonempty := ⟨0, ⟨0, zero_mem_K, by simp⟩⟩
  have hcomp : IsCompact ((fun x => ⟪x, u⟫) '' K) :=
    isCompact_K.image (continuous_id.inner continuous_const)
  have h1 : sInf ((fun x => ⟪x, u⟫) '' K) ≤ (0 : ℝ) :=
    csInf_le hcomp.bddBelow ⟨0, zero_mem_K, by simp⟩
  have h2 : (0 : ℝ) ≤ sSup ((fun x => ⟪x, u⟫) '' K) :=
    le_csSup hcomp.bddAbove ⟨0, zero_mem_K, by simp⟩
  linarith

private lemma width_le_two {u : E2} (hu : u ∈ sphere (0 : E2) 1) : width K u ≤ 2 := by
  unfold width
  have hu_norm : ‖u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hu
  have hne : ((fun x => ⟪x, u⟫) '' K).Nonempty := ⟨0, ⟨0, zero_mem_K, by simp⟩⟩
  have hbd : ∀ x ∈ K, |⟪x, u⟫| ≤ 1 := by
    intro x hx
    rw [mem_K_iff] at hx
    have hnorm : ‖x‖ ≤ 1 := by
      have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
        rw [norm_sq_E2]
        nlinarith [hx.1, hx.2]
      nlinarith [norm_nonneg x]
    calc |⟪x, u⟫| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
      _ = ‖x‖ := by rw [hu_norm, mul_one]
      _ ≤ 1 := hnorm
  have hsup : sSup ((fun x => ⟪x, u⟫) '' K) ≤ 1 := by
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hbd x hx)).2
  have hinf : -1 ≤ sInf ((fun x => ⟪x, u⟫) '' K) := by
    refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hbd x hx)).1
  linarith

private lemma minWidth_K_le_one : minWidth K ≤ 1 := by
  set u₁ : E2 := mkE 0 1
  have hu₁ : u₁ ∈ sphere (0 : E2) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖u₁‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_E2]; simp [u₁]
    nlinarith [norm_nonneg u₁]
  have hbdd : BddBelow (range fun u : sphere (0 : E2) 1 => width K u) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact width_nonneg u⟩
  have hle : minWidth K ≤ width K u₁ := ciInf_le hbdd ⟨u₁, hu₁⟩
  have hw : width K u₁ ≤ 1 := by
    unfold width
    have hne : ((fun x => ⟪x, u₁⟫) '' K).Nonempty := ⟨0, ⟨0, zero_mem_K, by simp⟩⟩
    have hsup : sSup ((fun x => ⟪x, u₁⟫) '' K) ≤ 1 / 2 := by
      refine csSup_le hne ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [mem_K_iff] at hx
      rw [inner_E2]; simp only [u₁, mkE_zero, mkE_one]
      nlinarith [hx.1]
    have hinf : -(1 / 2) ≤ sInf ((fun x => ⟪x, u₁⟫) '' K) := by
      refine le_csInf hne ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [mem_K_iff] at hx
      rw [inner_E2]; simp only [u₁, mkE_zero, mkE_one]
      nlinarith [hx.2]
    linarith
  linarith

private lemma sqrt_three_le_maxWidth_K : Real.sqrt 3 ≤ maxWidth K := by
  set u₀ : E2 := mkE 1 0
  have hu₀ : u₀ ∈ sphere (0 : E2) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖u₀‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_E2]; simp [u₀]
    nlinarith [norm_nonneg u₀]
  have hbdd : BddAbove (range fun u : sphere (0 : E2) 1 => width K u) :=
    ⟨2, by rintro _ ⟨u, rfl⟩; exact width_le_two u.2⟩
  have hge : width K u₀ ≤ maxWidth K := le_ciSup hbdd ⟨u₀, hu₀⟩
  have hw : Real.sqrt 3 ≤ width K u₀ := by
    unfold width
    have hcomp : IsCompact ((fun x => ⟪x, u₀⟫) '' K) :=
      isCompact_K.image (continuous_id.inner continuous_const)
    set pR : E2 := mkE (Real.sqrt 3 / 2) 0
    set pL : E2 := mkE (-(Real.sqrt 3 / 2)) 0
    have hpR : pR ∈ K := by
      rw [mem_K_iff]; simp only [pR, mkE_zero, mkE_one]
      have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      constructor <;> linarith
    have hpL : pL ∈ K := by
      rw [mem_K_iff]; simp only [pL, mkE_zero, mkE_one]
      have hsq : (-(Real.sqrt 3 / 2)) ^ 2 = 3 / 4 := by
        rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      constructor <;> linarith
    have hsup : Real.sqrt 3 / 2 ≤ sSup ((fun x => ⟪x, u₀⟫) '' K) := by
      refine le_csSup hcomp.bddAbove ⟨pR, hpR, ?_⟩
      dsimp only
      rw [inner_E2]; simp [pR, u₀]
    have hinf : sInf ((fun x => ⟪x, u₀⟫) '' K) ≤ -(Real.sqrt 3 / 2) := by
      refine csInf_le hcomp.bddBelow ⟨pL, hpL, ?_⟩
      dsimp only
      rw [inner_E2]; simp [pL, u₀]
    linarith
  linarith

end MO231062Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231062.main) := by
  intro hmain
  have hbound := hmain MO231062Disproof.K
    MO231062Disproof.isCompact_K
    MO231062Disproof.convex_K
    MO231062Disproof.interior_K_nonempty
    MO231062Disproof.isUnimodalCurve_K
  have hmin : OMA.S_mo_231062.minWidth MO231062Disproof.K ≤ 1 :=
    MO231062Disproof.minWidth_K_le_one
  have hmax : Real.sqrt 3 ≤ OMA.S_mo_231062.maxWidth MO231062Disproof.K :=
    MO231062Disproof.sqrt_three_le_maxWidth_K
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt 3 / Real.sqrt 2 ≤ 1 := by
    calc Real.sqrt 3 / Real.sqrt 2
        ≤ OMA.S_mo_231062.maxWidth MO231062Disproof.K / Real.sqrt 2 :=
          div_le_div_of_nonneg_right hmax hsq2_pos.le
      _ ≤ OMA.S_mo_231062.minWidth MO231062Disproof.K := hbound
      _ ≤ 1 := hmin
  have h2 : Real.sqrt 3 ≤ Real.sqrt 2 := (div_le_one hsq2_pos).mp h1
  have h3 : (3 : ℝ) ≤ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg 3) h2
    rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)] at hsq
    exact hsq
  linarith
