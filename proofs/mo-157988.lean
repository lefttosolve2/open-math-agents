import OMAStatements.S_mo_157988
import Mathlib

open Filter Finset Set
open scoped Topology

private noncomputable def gridMidpoint (n i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) / n

private noncomputable def error (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ range n, f (gridMidpoint n i)) - n * ∫ x in (0 : ℝ)..1, f x

private theorem scaled_error (n : ℕ) (f : ℝ → ℝ) :
    (n : ℝ) * ((∑ i ∈ range n, f (gridMidpoint n i)) / n - ∫ x in (0 : ℝ)..1, f x) =
      error n f := by
  by_cases h : n = 0
  · simp [h, error]
  · rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]
    rfl

private noncomputable def lower (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
private noncomputable def upper (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem upper_tendsto : Tendsto upper atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem bands_disjoint {j k : ℕ} (h : j ≠ k) :
    Disjoint (Ioo (lower j) (upper j)) (Ioo (lower k) (upper k)) := by
  have sep (a b : ℕ) (h : a < b) : upper b ≤ lower a := by
    have h' : (a : ℝ) + 2 ≤ (b : ℝ) + 1 := by
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h
      linarith
    exact one_div_le_one_div_of_le (by positivity) h'
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne h with hlt | hgt
  · linarith [sep j k hlt, hx.1, hy.2]
  · linarith [sep k j hgt, hx.2, hy.1]

-- Put a smooth bump of radius one quarter of a cell at each midpoint in the band.
-- The bumps attain one at the samples, while their total integral costs at most half
-- of the corresponding sample sum after scaling.
private theorem exists_spikes (k : ℕ) (C : ℝ) :
    ∃ (f : ℝ → ℝ) (n : ℕ), Differentiable ℝ f ∧
      Function.support f ⊆ Ioo (lower k) (upper k) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ lower k ^ 2) ∧ C < error n f := by
  let a := lower k
  have ha : 0 < a := by dsimp [a, lower]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (2 * C / a ^ 2))
  have hm0 : 0 < m := by exact_mod_cast (le_max_left _ _).trans_lt hm
  have hmC : C < a ^ 2 * (m : ℝ) / 2 := by
    have hm' := (div_lt_iff₀ (sq_pos_of_pos ha)).mp ((le_max_right _ _).trans_lt hm)
    nlinarith
  let n := ((k + 1) * (k + 2)) * m
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by dsimp [n]; positivity)
  let lo := (k + 1) * m
  let hi := (k + 2) * m
  let s := Finset.Ico lo hi
  have hlo : (lo : ℝ) / n = lower k := by
    dsimp [lo, n, lower]
    push_cast
    field_simp
  have hhi : (hi : ℝ) / n = upper k := by
    dsimp [hi, n, upper]
    push_cast
    field_simp
  have hhin : hi ≤ n := by
    dsimp [hi, n]
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hsub : s ⊆ range n := by
    intro i hi'
    exact mem_range.mpr ((Finset.mem_Ico.mp hi').2.trans_le hhin)
  let r : ℝ := 1 / (4 * n)
  have hr : 0 < r := by dsimp [r]; positivity
  let b (i : ℕ) : ContDiffBump (gridMidpoint n i) := ⟨r / 2, r, by positivity, by linarith⟩
  have hb0 (i : ℕ) (x : ℝ) : 0 ≤ b i x := (b i).nonneg
  have hb1 (i : ℕ) (x : ℝ) : b i x ≤ 1 := (b i).le_one
  have hbc (i : ℕ) : b i (gridMidpoint n i) = 1 :=
    (b i).one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; positivity))
  have hdiff (i : ℕ) : Differentiable ℝ (b i : ℝ → ℝ) :=
    ((b i).contDiff (n := 1)).differentiable (by decide)
  have hb_support (i : ℕ) {x : ℝ} (hx : b i x ≠ 0) :
      (i : ℝ) / n < x ∧ x < ((i : ℝ) + 1) / n := by
    have hmem : x ∈ Function.support (b i : ℝ → ℝ) := hx
    rw [(b i).support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    change -r < x - gridMidpoint n i ∧ x - gridMidpoint n i < r at hmem
    have hh : r < (1 / 2 : ℝ) / n := by
      dsimp [r]
      apply (div_lt_div_iff₀ (by positivity) hn).2
      nlinarith
    have hmid : gridMidpoint n i = (i : ℝ) / n + (1 / 2 : ℝ) / n := by
      simp only [gridMidpoint, add_div]
    have hhalf : (1 / 2 : ℝ) / n + (1 / 2 : ℝ) / n = 1 / n := by
      rw [← add_div]
      norm_num
    constructor
    · linarith [hmem.1]
    · rw [add_div]
      linarith [hmem.2]
  have hsep (i j : ℕ) (hij : i ≠ j) (x : ℝ) (hx : b i x ≠ 0) : b j x = 0 := by
    by_contra hxj
    obtain ⟨hil, hir⟩ := hb_support i hx
    obtain ⟨hjl, hjr⟩ := hb_support j hxj
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij'
      exact (not_lt_of_ge ((div_le_div_iff_of_pos_right hn).mpr hle)) (hjl.trans hir)
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hji'
      exact (not_lt_of_ge ((div_le_div_iff_of_pos_right hn).mpr hle)) (hil.trans hjr)
  let F : ℝ → ℝ := fun x => ∑ i ∈ s, b i x
  have hFbound (x : ℝ) : 0 ≤ F x ∧ F x ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun i _ => hb0 i x), ?_⟩
    by_cases hex : ∃ i ∈ s, b i x ≠ 0
    · obtain ⟨i, hi', hx⟩ := hex
      change (∑ j ∈ s, b j x) ≤ 1
      rw [Finset.sum_eq_single_of_mem i hi' (fun j _ hji => hsep i j hji.symm x hx)]
      exact hb1 i x
    · push Not at hex
      change (∑ j ∈ s, b j x) ≤ 1
      simp [Finset.sum_eq_zero hex]
  have hbands (i : ℕ) (hi' : i ∈ s) :
      Function.support (b i : ℝ → ℝ) ⊆ Ioo (lower k) (upper k) := by
    intro x hx
    obtain ⟨hil, hir⟩ := hb_support i hx
    rw [← hlo, ← hhi]
    obtain ⟨hlo', hhi'⟩ := Finset.mem_Ico.mp hi'
    refine ⟨lt_of_le_of_lt ((div_le_div_iff_of_pos_right hn).mpr ?_) hil,
      lt_of_lt_of_le hir ((div_le_div_iff_of_pos_right hn).mpr ?_)⟩
    · exact_mod_cast hlo'
    · exact_mod_cast hhi'
  have hbi (i : ℕ) (hi' : i ∈ s) : (∫ x in (0 : ℝ)..1, b i x) ≤ 2 * r := by
    have hsmall : Function.support (b i : ℝ → ℝ) ⊆
        Ioc (gridMidpoint n i - r) (gridMidpoint n i + r) := by
      rw [(b i).support_eq]
      intro x hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      change -r < x - gridMidpoint n i ∧ x - gridMidpoint n i < r at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hbig : Function.support (b i : ℝ → ℝ) ⊆ Ioc (0 : ℝ) 1 := by
      intro x hx
      obtain ⟨hl, hu⟩ := hbands i hi' hx
      refine ⟨lt_trans ha hl, hu.le.trans ?_⟩
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
    rw [intervalIntegral.integral_eq_integral_of_support_subset hbig,
      ← intervalIntegral.integral_eq_integral_of_support_subset hsmall]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := (b i : ℝ → ℝ)) (a := gridMidpoint n i - r) (b := gridMidpoint n i + r) (C := 1)
      (fun x _ => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb0 i x)] using hb1 i x)
    rw [one_mul, abs_of_nonneg (by linarith : 0 ≤ gridMidpoint n i + r - (gridMidpoint n i - r))] at hh
    have hle := (le_abs_self (∫ x in gridMidpoint n i - r..gridMidpoint n i + r, b i x)).trans
      (by simpa only [Real.norm_eq_abs] using hh)
    linarith
  have hcard : s.card = m := by
    dsimp [s, hi, lo]
    rw [Nat.card_Ico, show (k + 2) * m = (k + 1) * m + m by ring, Nat.add_sub_cancel_left]
  have hsum : (m : ℝ) ≤ ∑ i ∈ range n, F (gridMidpoint n i) := by
    calc
      (m : ℝ) = ∑ i ∈ s, (1 : ℝ) := by simp [hcard]
      _ ≤ ∑ i ∈ s, F (gridMidpoint n i) := by
        apply Finset.sum_le_sum
        intro i hi'
        rw [← hbc i]
        exact Finset.single_le_sum (f := fun j => b j (gridMidpoint n i))
          (fun j _ => hb0 j _) hi'
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hFbound _).1)
  have hInt : (∫ x in (0 : ℝ)..1, F x) ≤ (m : ℝ) * (2 * r) := by
    unfold F
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hdiff i).continuous.intervalIntegrable _ _)]
    calc
      _ ≤ ∑ i ∈ s, (2 * r) := Finset.sum_le_sum hbi
      _ = _ := by simp [hcard, nsmul_eq_mul]
  let f : ℝ → ℝ := fun x => a ^ 2 * F x
  refine ⟨f, n, (differentiable_const (c := a ^ 2)).mul (Differentiable.fun_sum (fun i _ => hdiff i)),
    ?_, ?_, ?_⟩
  · intro x hx
    by_contra hnot
    apply hx
    change a ^ 2 * (∑ i ∈ s, b i x) = 0
    rw [Finset.sum_eq_zero (fun i hi' => not_not.mp (fun h => hnot (hbands i hi' h))), mul_zero]
  · intro x
    exact ⟨mul_nonneg (sq_nonneg _) (hFbound x).1,
      mul_le_of_le_one_right (sq_nonneg _) (hFbound x).2⟩
  · have hrn : (n : ℝ) * (2 * r) = 1 / 2 := by dsimp [r]; field_simp; ring
    have hbound := mul_le_mul_of_nonneg_left hInt hn.le
    rw [show (n : ℝ) * ((m : ℝ) * (2 * r)) = (m : ℝ) * (n * (2 * r)) by ring, hrn] at hbound
    unfold error f
    rw [← Finset.mul_sum, intervalIntegral.integral_const_mul]
    have hscale := mul_le_mul_of_nonneg_left (sub_le_sub hsum hbound) (sq_nonneg a)
    calc
      C < a ^ 2 * (m : ℝ) / 2 := hmC
      _ = a ^ 2 * ((m : ℝ) - m * (1 / 2)) := by ring
      _ ≤ _ := by linarith only [hscale]

private abbrev Coefficients := BoundedContinuousFunction ℕ ℝ

private noncomputable def active (f : ℕ → ℝ → ℝ) (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ k, f k x ≠ 0 then Classical.choose h else 0

private noncomputable def mix (f : ℕ → ℝ → ℝ) (w : Coefficients) (x : ℝ) : ℝ :=
  w (active f x) * f (active f x) x

private theorem active_eq {f : ℕ → ℝ → ℝ}
    (hs : ∀ k, Function.support (f k) ⊆ Ioo (lower k) (upper k))
    {k : ℕ} {x : ℝ} (hx : f k x ≠ 0) : active f x = k := by
  classical
  unfold active
  let h : ∃ i, f i x ≠ 0 := ⟨k, hx⟩
  rw [dif_pos h]
  by_contra hne
  exact Set.disjoint_left.mp (bands_disjoint hne) (hs _ (Classical.choose_spec h)) (hs k hx)

private theorem mix_bound {f : ℕ → ℝ → ℝ}
    (hs : ∀ k, Function.support (f k) ⊆ Ioo (lower k) (upper k))
    (hb : ∀ k x, 0 ≤ f k x ∧ f k x ≤ lower k ^ 2)
    (w : Coefficients) (x : ℝ) :
    ‖mix f w x‖ ≤ ‖w‖ * x ^ 2 ∧ ‖mix f w x‖ ≤ ‖w‖ := by
  let k := active f x
  change ‖w k * f k x‖ ≤ ‖w‖ * x ^ 2 ∧ ‖w k * f k x‖ ≤ ‖w‖
  by_cases h : f k x = 0
  · simp [h, mul_nonneg, sq_nonneg]
  have hx := hs k (show x ∈ Function.support (f k) from h)
  have hlow : 0 < lower k := by unfold lower; positivity
  have hupp : upper k ≤ 1 := by
    unfold upper
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hnonneg := (hb k x).1
  have hle : ‖w k * f k x‖ ≤ ‖w‖ * lower k ^ 2 := by
    rw [norm_mul, Real.norm_of_nonneg hnonneg]
    exact mul_le_mul (w.norm_coe_le_norm k) (hb k x).2 hnonneg (norm_nonneg w)
  constructor
  · exact hle.trans (mul_le_mul_of_nonneg_left (by nlinarith [hx.1]) (norm_nonneg w))
  · calc
      _ ≤ ‖w‖ * lower k ^ 2 := hle
      _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (by nlinarith [hx.1, hx.2]) (norm_nonneg w)
      _ = _ := mul_one _

-- Only finitely many bands meet a neighborhood of a positive point.
-- The quadratic bound at zero makes every bounded mixture differentiable there.
private theorem mix_differentiable {f : ℕ → ℝ → ℝ}
    (hs : ∀ k, Function.support (f k) ⊆ Ioo (lower k) (upper k))
    (hb : ∀ k x, 0 ≤ f k x ∧ f k x ≤ lower k ^ 2)
    (hd : ∀ k, Differentiable ℝ (f k)) (w : Coefficients) :
    Differentiable ℝ (mix f w) := by
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply (differentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    have hz : f (active f y) y = 0 := by
      by_contra h
      have hlow : 0 < lower (active f y) := by unfold lower; positivity
      exact (not_lt_of_ge hy.le) (hlow.trans (hs _ h).1)
    simp [mix, hz]
  · have h0 : mix f w 0 = 0 := by simpa using (mix_bound hs hb w 0).1
    refine ((hasDerivAt_iff_isLittleO (f' := (0 : ℝ))).mpr ?_).differentiableAt
    simp only [h0, sub_zero, smul_zero]
    have hquad : (fun y : ℝ => y ^ 2) =o[𝓝 0] (fun y : ℝ => y) := by
      exact Asymptotics.isLittleO_pow_id (by decide)
    have hbig : mix f w =O[𝓝 0] (fun y : ℝ => y ^ 2) := by
      refine Asymptotics.IsBigO.of_bound ‖w‖ (Eventually.of_forall fun y => ?_)
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)] using (mix_bound hs hb w y).1
    exact hbig.trans_isLittleO hquad
  · have htail : ∀ᶠ k in atTop, upper k < x / 2 := upper_tendsto.eventually_lt_const (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp htail
    have heq : mix f w =ᶠ[𝓝 x] (fun y => ∑ k ∈ range N, w k * f k y) := by
      filter_upwards [Ioi_mem_nhds (show x / 2 < x by linarith)] with y hy
      have hzero (k : ℕ) (hk : N ≤ k) : f k y = 0 := by
        by_contra h
        exact (not_lt_of_ge (hy.le.trans' (hN k hk).le)) (hs k h).2
      by_cases h : f (active f y) y = 0
      · have hz (k : ℕ) : f k y = 0 := by
          by_contra hn
          exact hn ((active_eq hs hn) ▸ h)
        simp [mix, hz]
      · have hlt : active f y ∈ range N := mem_range.mpr (lt_of_not_ge (fun hk => h (hzero _ hk)))
        unfold mix
        rw [Finset.sum_eq_single_of_mem _ hlt]
        intro k _ hne
        have hz : f k y = 0 := by
          by_contra hn
          exact hne (active_eq hs hn).symm
        rw [hz, mul_zero]
    exact (DifferentiableAt.fun_sum (fun k _ =>
      (differentiableAt_const (c := w k)).mul (hd k x))).congr_of_eventuallyEq heq

private noncomputable def errorOperator {f : ℕ → ℝ → ℝ}
    (hs : ∀ k, Function.support (f k) ⊆ Ioo (lower k) (upper k))
    (hb : ∀ k x, 0 ≤ f k x ∧ f k x ≤ lower k ^ 2)
    (hd : ∀ k, Differentiable ℝ (f k)) (n : ℕ) : Coefficients →L[ℝ] ℝ := by
  let L : Coefficients →ₗ[ℝ] ℝ :=
    { toFun := fun w => error n (mix f w)
      map_add' := by
        intro u v
        have h : mix f (u + v) = fun x => mix f u x + mix f v x := by
          funext x
          exact add_mul _ _ _
        rw [h, error, error, error, Finset.sum_add_distrib, intervalIntegral.integral_add]
        · ring
        · exact (mix_differentiable hs hb hd u).continuous.intervalIntegrable _ _
        · exact (mix_differentiable hs hb hd v).continuous.intervalIntegrable _ _
      map_smul' := by
        intro c w
        have h : mix f (c • w) = fun x => c * mix f w x := by
          funext x
          exact mul_assoc _ _ _
        rw [h, error, error, ← Finset.mul_sum, intervalIntegral.integral_const_mul]
        simp only [RingHom.id_apply, smul_eq_mul]
        ring }
  refine L.mkContinuous (2 * (n : ℝ)) fun w => ?_
  change ‖error n (mix f w)‖ ≤ _
  have hsamp : ‖∑ i ∈ range n, mix f w (gridMidpoint n i)‖ ≤ (n : ℝ) * ‖w‖ := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum
      (s := range n) (g := fun _ => ‖w‖) (fun i _ => (mix_bound hs hb w (gridMidpoint n i)).2)
  have hint : ‖∫ x in (0 : ℝ)..1, mix f w x‖ ≤ ‖w‖ := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (fun x _ => (mix_bound hs hb w x).2)
  unfold error
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_natCast]
  linarith [mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg n)]

private noncomputable def unitCoefficient (k : ℕ) : Coefficients :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => if i = k then (1 : ℝ) else 0) 1
    (fun i => by split <;> simp)

private theorem unitCoefficient_norm (k : ℕ) : ‖unitCoefficient k‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 (fun i => by
    change ‖(if i = k then (1 : ℝ) else 0)‖ ≤ 1
    split <;> simp)

private theorem mix_unit {f : ℕ → ℝ → ℝ}
    (hs : ∀ k, Function.support (f k) ⊆ Ioo (lower k) (upper k)) (k : ℕ) :
    mix f (unitCoefficient k) = f k := by
  funext x
  change (if active f x = k then (1 : ℝ) else 0) * f (active f x) x = f k x
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hz : f k x = 0 := by
      by_contra hn
      exact h (active_eq hs hn)
    simp [hz]

-- Convergence for every bounded mixture would force uniformly bounded operator norms.
-- Testing a single band at its chosen mesh gives arbitrarily large norms.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157988.main) := by
  intro h
  choose f n hf hs hb he using fun k : ℕ => exists_spikes k (k : ℝ)
  let T : ℕ → Coefficients →L[ℝ] ℝ := errorOperator hs hb hf
  have hpoint (w : Coefficients) : ∃ C, ∀ j, ‖T j w‖ ≤ C := by
    have ht : Tendsto (fun j => T j w) atTop (𝓝 0) := by
      change Tendsto (fun j => error j (mix f w)) atTop (𝓝 0)
      exact (h (mix f w) (mix_differentiable hs hb hf w).differentiableOn).congr
        (fun j => scaled_error j (mix f w))
    have hbound := ht.norm.bddAbove_range
    exact ⟨hbound.choose, fun j => hbound.choose_spec ⟨j, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpoint
  have hC0 : 0 ≤ C := (norm_nonneg (T 0)).trans (hC 0)
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hle := (T (n k)).le_of_opNorm_le_of_le (hC (n k)) (unitCoefficient_norm k)
  change ‖error (n k) (mix f (unitCoefficient k))‖ ≤ C * 1 at hle
  rw [mix_unit hs, mul_one, Real.norm_eq_abs] at hle
  linarith [he k, le_abs_self (error (n k) (f k))]
