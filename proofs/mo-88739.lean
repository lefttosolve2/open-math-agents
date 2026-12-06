import OMAStatements.S_mo_88739

/-!
# The Kaufman counterexample

The construction is based on R. Kaufman, *A singular map of a cube onto a square*,
J. Differential Geom. 14 (1979), 593–594, doi:10.4310/jdg/1214435238.
Each stage uses 64 disjoint source cubes of scale 1/5 and 64 target squares
of scale 1/8. Smooth cutoffs make the derivative rank one in the transition
regions. The successive derivative corrections shrink by a factor at most 5/8.
-/

-- Credit: @deepqntm

open Filter Set Metric
open scoped Topology

namespace KaufmanRank

private abbrev Src := Fin 3 → ℝ
private abbrev Dst := Fin 2 → ℝ
private abbrev Index := Fin 3 → Fin 4
private abbrev Deriv := Src →L[ℝ] Dst

private noncomputable def center (i : Index) : Src := fun k => (i k).val / (2 : ℝ) - 3/4

private noncomputable def numbering : Index ≃ (Fin 2 → Fin 8) :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def target (i : Index) : Dst :=
  fun k => (numbering i k).val / (4 : ℝ) - 7/8

private theorem center_bound (i : Index) : ‖center i‖ ≤ 3/4 := by
  apply (pi_norm_le_iff_of_nonempty _).2
  intro k
  have h : ((i k).val : ℝ) ≤ 3 := by exact_mod_cast (show (i k).val ≤ 3 by omega)
  have h₀ : (0 : ℝ) ≤ (i k).val := by positivity
  simp only [center, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private theorem target_bound (i : Index) : ‖target i‖ ≤ 7/8 := by
  apply (pi_norm_le_iff_of_nonempty _).2
  intro k
  have h : ((numbering i k).val : ℝ) ≤ 7 := by
    exact_mod_cast (show (numbering i k).val ≤ 7 by omega)
  have h₀ : (0 : ℝ) ≤ (numbering i k).val := by positivity
  simp only [target, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private theorem center_sep {i j : Index} (h : i ≠ j) : (1/2 : ℝ) ≤ dist (center i) (center j) := by
  have hh : ∃ k, (i k).val ≠ (j k).val := by
    by_contra! hh
    exact h (funext fun k => Fin.ext (hh k))
  obtain ⟨k, hk⟩ := hh
  have hcoord := ((pi_norm_le_iff_of_nonempty (center i - center j)).mp le_rfl) k
  rw [Real.norm_eq_abs] at hcoord
  rw [dist_eq_norm]
  refine le_trans ?_ hcoord
  change (1/2 : ℝ) ≤ |(i k).val / (2 : ℝ) - 3/4 - ((j k).val / (2 : ℝ) - 3/4)|
  rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
  · have hc : ((i k).val : ℝ) + 1 ≤ (j k).val := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hc : ((j k).val : ℝ) + 1 ≤ (i k).val := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    rw [abs_of_nonneg (by linarith)]
    linarith

private def active (i : Index) : Set Src := ball (center i) (1/4)

private theorem active_unique {x : Src} {i j : Index} (hi : x ∈ active i) (hj : x ∈ active j) : i = j := by
  by_contra h
  have ht := dist_triangle (center i) x (center j)
  rw [dist_comm (center i) x] at ht
  change dist x (center i) < (1/4 : ℝ) at hi
  change dist x (center j) < (1/4 : ℝ) at hj
  linarith [center_sep h]

private theorem norm_lt_one_of_active {x : Src} {i : Index} (h : x ∈ active i) : ‖x‖ < 1 := by
  calc
    ‖x‖ = ‖(x - center i) + center i‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - center i‖ + ‖center i‖ := norm_add_le _ _
    _ < 1 := by
      have hx : ‖x - center i‖ < 1/4 := by simpa [active, dist_eq_norm] using h
      linarith [center_bound i]

private noncomputable def bump (i : Index) : ContDiffBump (center i) :=
  ⟨21/100, 23/100, by norm_num, by norm_num⟩

private noncomputable def zoom (i : Index) (x : Src) : Src := (5 : ℝ) • (x - center i)

private noncomputable def zoomDeriv : Src →L[ℝ] Src :=
  (5 : ℝ) • ContinuousLinearMap.id ℝ Src

private theorem zoom_hasFDerivAt (i : Index) (x : Src) :
    HasFDerivAt (zoom i) zoomDeriv x := by
  simpa [zoom, zoomDeriv] using (hasFDerivAt_id (𝕜 := ℝ) x).sub_const (center i) |>.const_smul (5 : ℝ)

private theorem zoom_contDiff (i : Index) : ContDiff ℝ 1 (zoom i) := by
  unfold zoom
  fun_prop

private theorem zoom_norm (i : Index) (x : Src) : ‖zoom i x‖ = 5 * dist x (center i) := by
  rw [zoom, norm_smul, dist_eq_norm, Real.norm_of_nonneg (by norm_num)]

private theorem zoomDeriv_bound : ‖zoomDeriv‖ ≤ 5 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  simp [zoomDeriv, norm_smul]

private def Localized (g : Src → Dst) : Prop := ∀ x, 1 ≤ ‖x‖ → g x = 0

private noncomputable def seedTerm (i : Index) (x : Src) : Dst := bump i x • target i

private noncomputable def pullTerm (g : Src → Dst) (i : Index) (x : Src) : Dst :=
  (1/8 : ℝ) • g (zoom i x)

private theorem seedTerm_diff (i : Index) : ContDiff ℝ 1 (seedTerm i) :=
  (bump i).contDiff.smul contDiff_const

private theorem pullTerm_diff {g : Src → Dst} (hg : ContDiff ℝ 1 g) (i : Index) :
    ContDiff ℝ 1 (pullTerm g i) := (hg.comp (zoom_contDiff i)).const_smul _

private theorem seedTerm_zero (i : Index) (x : Src) (hx : (23/100 : ℝ) ≤ dist x (center i)) :
    seedTerm i x = 0 := by
  rw [seedTerm, (bump i).zero_of_le_dist hx, zero_smul]

private theorem pullTerm_zero {g : Src → Dst} (hg : Localized g) (i : Index) (x : Src)
    (hx : (23/100 : ℝ) ≤ dist x (center i)) : pullTerm g i x = 0 := by
  rw [pullTerm, hg (zoom i x) (by rw [zoom_norm]; linarith), smul_zero]

private theorem outside_support {Y : Type*} [Zero Y] {g : Src → Y} {i : Index} {x : Src}
    (hg : ∀ y, (23/100 : ℝ) ≤ dist y (center i) → g y = 0) (hx : x ∉ active i) :
    g =ᶠ[𝓝 x] fun _ => 0 := by
  have hx' : (1/4 : ℝ) ≤ dist x (center i) := le_of_not_gt hx
  have hnear : ∀ᶠ y in 𝓝 x, (23/100 : ℝ) < dist y (center i) :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
      (show (23/100 : ℝ) < dist x (center i) by linarith)
  filter_upwards [hnear] with y hy using hg y hy.le

private theorem sparse_sum {Y : Type*} [AddCommMonoid Y] (q : Index → Y) (x : Src)
    (hq : ∀ i, x ∉ active i → q i = 0) :
    (∑ i, q i) = 0 ∨ ∃ i, x ∈ active i ∧ (∑ j, q j) = q i := by
  classical
  by_cases hx : ∃ i, x ∈ active i
  · obtain ⟨i, hi⟩ := hx
    refine Or.inr ⟨i, hi, Finset.sum_eq_single i (fun j _ hj => hq j ?_) (by simp)⟩
    exact fun hj' => hj (active_unique hj' hi)
  · exact Or.inl (Finset.sum_eq_zero fun i _ => hq i fun hi => hx ⟨i, hi⟩)

private noncomputable def seed (x : Src) : Dst := ∑ i, seedTerm i x

private noncomputable def pull (g : Src → Dst) (x : Src) : Dst := ∑ i, pullTerm g i x

private theorem seed_diff : ContDiff ℝ 1 seed := by
  exact ContDiff.sum fun i _ => seedTerm_diff i

private theorem pull_diff {g : Src → Dst} (h : ContDiff ℝ 1 g) : ContDiff ℝ 1 (pull g) :=
  ContDiff.sum fun i _ => pullTerm_diff h i

private theorem seed_local : Localized seed := by
  intro x hx
  exact Finset.sum_eq_zero fun i _ => (outside_support (seedTerm_zero i) (fun hi =>
    not_lt_of_ge hx (norm_lt_one_of_active hi))).eq_of_nhds

private theorem pull_local {g : Src → Dst} (h : Localized g) : Localized (pull g) := by
  intro x hx
  exact Finset.sum_eq_zero fun i _ => (outside_support (pullTerm_zero h i) (fun hi =>
    not_lt_of_ge hx (norm_lt_one_of_active hi))).eq_of_nhds

private theorem seed_bound (x : Src) : ‖seed x‖ ≤ 1 := by
  rcases sparse_sum (fun i => seedTerm i x) x
    (fun i hi => (outside_support (seedTerm_zero i) hi).eq_of_nhds) with h | ⟨i, _, h⟩
  · simp [seed, h]
  · rw [seed, h, seedTerm, norm_smul, Real.norm_of_nonneg (show 0 ≤ bump i x from (bump i).nonneg)]
    exact (mul_le_mul (show bump i x ≤ 1 from (bump i).le_one) (target_bound i) (norm_nonneg _) zero_le_one).trans (by norm_num)

private theorem seed_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ seed x‖ ≤ C := by
  have hs : HasCompactSupport seed := by
    apply (isCompact_closedBall (0 : Src) 1).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    simp only [mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (seed_local x h.le)
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    (seed_diff.continuous_fderiv (by norm_num))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private theorem pull_bound {g : Src → Dst} (hg : Localized g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖g x‖ ≤ B) (x : Src) : ‖pull g x‖ ≤ (1/8 : ℝ) * B := by
  rcases sparse_sum (fun i => pullTerm g i x) x
    (fun i hi => (outside_support (pullTerm_zero hg i) hi).eq_of_nhds) with h | ⟨i, _, h⟩
  · rw [pull, h, norm_zero]
    positivity
  · rw [pull, h, pullTerm, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hb _) (by norm_num)

private theorem pullTerm_fderiv {g : Src → Dst} (hg : ContDiff ℝ 1 g) (i : Index) (x : Src) :
    fderiv ℝ (pullTerm g i) x = (1/8 : ℝ) • (fderiv ℝ g (zoom i x)).comp zoomDeriv := by
  exact ((((hg.differentiable (by norm_num) _).hasFDerivAt).comp x (zoom_hasFDerivAt i x)).const_smul (1/8 : ℝ)).fderiv

private theorem pull_deriv_bound {g : Src → Dst} (hg : Localized g) (hd : ContDiff ℝ 1 g)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ B) (x : Src) :
    ‖fderiv ℝ (pull g) x‖ ≤ (5/8 : ℝ) * B := by
  unfold pull
  rw [fderiv_fun_sum (fun i _ => (pullTerm_diff hd i).differentiable (by norm_num) x)]
  rcases sparse_sum (fun i => fderiv ℝ (pullTerm g i) x) x (fun i hi => by
    rw [(outside_support (pullTerm_zero hg i) hi).fderiv_eq]
    simp) with h | ⟨i, _, h⟩
  · rw [h, norm_zero]
    positivity
  · rw [h, pullTerm_fderiv hd, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      _ ≤ (1/8 : ℝ) * (‖fderiv ℝ g (zoom i x)‖ * ‖zoomDeriv‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
      _ ≤ (1/8 : ℝ) * (B * 5) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hb _) zoomDeriv_bound (norm_nonneg _) hB) (by norm_num)
      _ = _ := by ring

/-- The two columns formed by any two derivative images have zero determinant. -/
private def Flat (L : Deriv) : Prop := ∀ u v, L u 0 * L v 1 = L u 1 * L v 0

private theorem flat_zero : Flat 0 := by
  intro u v
  simp

private theorem flat_closed : IsClosed {L : Deriv | Flat L} := by
  have h : {L : Deriv | Flat L} = ⋂ u : Src, ⋂ v : Src,
      {L : Deriv | L u 0 * L v 1 = L u 1 * L v 0} := by ext L; simp [Flat]
  rw [h]
  exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop)

private theorem seedTerm_flat (i : Index) (x : Src) : Flat (fderiv ℝ (seedTerm i) x) := by
  unfold seedTerm
  rw [fderiv_smul_const ((bump i).contDiff.differentiable (n := 1) (by norm_num) x)]
  intro u v
  simp only [ContinuousLinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem pullTerm_flat {g : Src → Dst} (hd : ContDiff ℝ 1 g)
    (hr : ∀ x, Flat (fderiv ℝ g x)) (i : Index) (x : Src) : Flat (fderiv ℝ (pullTerm g i) x) := by
  rw [pullTerm_fderiv hd]
  intro u v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination ((1/8 : ℝ) ^ 2) * (hr (zoom i x) (zoomDeriv u) (zoomDeriv v))

private theorem stepTerm_flat {g : Src → Dst} (hg : Localized g) (hd : ContDiff ℝ 1 g)
    (hr : ∀ x, Flat (fderiv ℝ g x)) (i : Index) (x : Src) :
    Flat (fderiv ℝ (fun y => seedTerm i y + pullTerm g i y) x) := by
  by_cases hx : dist x (center i) ≤ (1/5 : ℝ)
  · have hc : (bump i : Src → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
      exact (bump i).eventuallyEq_one_of_mem_ball (by
        change dist x (center i) < (21/100 : ℝ)
        linarith)
    have he : (fun y => seedTerm i y + pullTerm g i y) =ᶠ[𝓝 x]
        fun y => target i + pullTerm g i y := by
      filter_upwards [hc] with y hy
      simp [seedTerm, hy]
    rw [he.fderiv_eq]
    have hp := ((pullTerm_diff hd i).differentiable (by norm_num) x).hasFDerivAt
    rw [(hp.const_add (target i)).fderiv]
    exact pullTerm_flat hd hr i x
  · have hnear : ∀ᶠ y in 𝓝 x, (1/5 : ℝ) < dist y (center i) :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds (lt_of_not_ge hx)
    have he : (fun y => seedTerm i y + pullTerm g i y) =ᶠ[𝓝 x] seedTerm i := by
      filter_upwards [hnear] with y hy
      rw [pullTerm, hg _ (by rw [zoom_norm]; linarith), smul_zero, add_zero]
    rw [he.fderiv_eq]
    exact seedTerm_flat i x

private theorem step_flat {g : Src → Dst} (hg : Localized g) (hd : ContDiff ℝ 1 g)
    (hr : ∀ x, Flat (fderiv ℝ g x)) (x : Src) :
    Flat (fderiv ℝ (fun y => seed y + pull g y) x) := by
  have he : (fun y => seed y + pull g y) = fun y => ∑ i, (seedTerm i y + pullTerm g i y) :=
    funext fun _ => Finset.sum_add_distrib.symm
  rw [he, fderiv_fun_sum (fun i _ => ((seedTerm_diff i).add (pullTerm_diff hd i)).differentiable
    (by norm_num) x)]
  rcases sparse_sum (fun i => fderiv ℝ (fun y => seedTerm i y + pullTerm g i y) x) x (fun i hi => by
    have hz : (fun y => seedTerm i y + pullTerm g i y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [outside_support (seedTerm_zero i) hi,
        outside_support (pullTerm_zero hg i) hi] with y hy hz
      simp [hy, hz]
    rw [hz.fderiv_eq]
    simp) with h | ⟨i, _, h⟩
  · rw [h]
    exact flat_zero
  · rw [h]
    exact stepTerm_flat hg hd hr i x

private noncomputable def approx : ℕ → Src → Dst
  | 0 => fun _ => 0
  | n+1 => fun x => seed x + pull (approx n) x

private theorem approx_local (n : ℕ) : Localized (approx n) := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih => intro x hx; simp [approx, seed_local x hx, pull_local ih x hx]

private theorem approx_diff (n : ℕ) : ContDiff ℝ 1 (approx n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact seed_diff.add (pull_diff ih)

private theorem approx_flat (n : ℕ) (x : Src) : Flat (fderiv ℝ (approx n) x) := by
  induction n generalizing x with
  | zero => simpa [approx] using flat_zero
  | succ n ih => exact step_flat (approx_local n) (approx_diff n) ih x

private noncomputable def increment (n : ℕ) (x : Src) := approx (n+1) x - approx n x

private theorem increment_zero : increment 0 = seed := by
  funext x
  simp [increment, approx, pull, pullTerm]

private theorem increment_succ (n : ℕ) : increment (n+1) = pull (increment n) := by
  funext x
  simp [increment, approx, pull, pullTerm, smul_sub, Finset.sum_sub_distrib]

private theorem increment_local (n : ℕ) : Localized (increment n) := by
  intro x hx
  simp [increment, approx_local _ _ hx]

private theorem increment_diff (n : ℕ) : ContDiff ℝ 1 (increment n) :=
  (approx_diff _).sub (approx_diff _)

private theorem increment_bound (n : ℕ) (x : Src) : ‖increment n x‖ ≤ (1/8 : ℝ)^n := by
  induction n generalizing x with
  | zero => simpa [increment_zero] using seed_bound x
  | succ n ih =>
    rw [increment_succ, pow_succ']
    exact pull_bound (increment_local n) (by positivity) ih x

private theorem increment_deriv_bound {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖fderiv ℝ seed x‖ ≤ C)
    (n : ℕ) (x : Src) : ‖fderiv ℝ (increment n) x‖ ≤ C * (5/8 : ℝ)^n := by
  induction n generalizing x with
  | zero => simpa [increment_zero] using h x
  | succ n ih =>
    rw [increment_succ, pow_succ', ← mul_left_comm]
    exact pull_deriv_bound (increment_local n) (increment_diff n) (by positivity) ih x

private noncomputable def limitMap (x : Src) : Dst := ∑' n, increment n x

private theorem geom8 : Summable (fun n : ℕ => (1/8 : ℝ)^n) :=
  summable_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs])

private theorem geom58 (C : ℝ) : Summable (fun n : ℕ => C * (5/8 : ℝ)^n) :=
  (summable_geometric_of_norm_lt_one (show ‖(5/8 : ℝ)‖ < 1 by norm_num [Real.norm_eq_abs])).mul_left C

private theorem approx_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, dist (limitMap x) (approx n x) < ε := by
  have hid (n : ℕ) (x : Src) : (∑ k ∈ Finset.range n, increment k x) = approx n x := by
    induction n with
    | zero => simp [approx]
    | succ n ih => rw [Finset.sum_range_succ, ih, increment]; abel
  simpa only [hid, limitMap, dist_comm] using
    Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum_nat geom8 increment_bound) ε hε

private theorem approx_deriv_sum (n : ℕ) (x : Src) :
    (∑ k ∈ Finset.range n, fderiv ℝ (increment k) x) = fderiv ℝ (approx n) x := by
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold increment
    rw [fderiv_fun_sub ((approx_diff _).differentiable (by norm_num) _) ((approx_diff _).differentiable (by norm_num) _)]
    abel

private theorem limit_properties : ContDiff ℝ 1 limitMap ∧ ∀ x, Flat (fderiv ℝ limitMap x) := by
  obtain ⟨C, hC, hb⟩ := seed_deriv_bound
  have hsum : ∀ x, fderiv ℝ limitMap x = ∑' n, fderiv ℝ (increment n) x := by
    intro x
    exact fderiv_tsum_apply (x₀ := (0 : Src)) (geom58 C)
      (fun n => (increment_diff n).differentiable (by norm_num)) (increment_deriv_bound hC hb)
      (Summable.of_norm_bounded geom8 (fun n => increment_bound n 0)) x
  constructor
  · apply contDiff_one_iff_fderiv.mpr
    refine ⟨?_, ?_⟩
    · exact differentiable_tsum (geom58 C)
        (fun n x => ((increment_diff n).differentiable (by norm_num) x).hasFDerivAt)
        (increment_deriv_bound hC hb)
    · rw [show fderiv ℝ limitMap = fun x => ∑' n, fderiv ℝ (increment n) x from funext hsum]
      exact continuous_tsum (fun n => (increment_diff n).continuous_fderiv (by norm_num))
        (geom58 C) (increment_deriv_bound hC hb)
  · intro x
    have ht := (Summable.of_norm_bounded (geom58 C) (fun n => increment_deriv_bound hC hb n x)).hasSum.tendsto_sum_nat
    rw [← hsum x] at ht
    simp only [approx_deriv_sum] at ht
    exact flat_closed.mem_of_tendsto ht (Eventually.of_forall fun n => approx_flat n x)

private theorem tile_interval (y : ℝ) (hy : |y| ≤ 1) :
    ∃ k : Fin 8, |8 * (y - ((k.val : ℝ) / 4 - 7/8))| ≤ 1 := by
  rw [abs_le] at hy
  by_cases h₀ : y ≤ -3/4
  · refine ⟨0, ?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h₁ : y ≤ -1/2
  · refine ⟨1, ?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h₂ : y ≤ -1/4
  · refine ⟨2, ?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h₃ : y ≤ 0
  · refine ⟨3, ?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h₄ : y ≤ 1/4
  · refine ⟨4, ?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h₅ : y ≤ 1/2
  · refine ⟨5, ?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h₆ : y ≤ 3/4
  · refine ⟨6, ?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  · refine ⟨7, ?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith

private theorem target_cover (y : Dst) (hy : ‖y‖ ≤ 1) :
    ∃ i : Index, ‖(8 : ℝ) • (y - target i)‖ ≤ 1 := by
  have h (k : Fin 2) : |y k| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonempty y).mp hy k
  choose t ht using fun k => tile_interval (y k) (h k)
  refine ⟨numbering.symm t, (pi_norm_le_iff_of_nonempty _).mpr fun k => ?_⟩
  simpa only [Pi.smul_apply, Pi.sub_apply, Real.norm_eq_abs, smul_eq_mul, target, Equiv.apply_symm_apply]
    using ht k

private noncomputable def embedCell (i : Index) (x : Src) := center i + (1/5 : ℝ) • x

private theorem embedCell_dist (i : Index) (x : Src) :
    dist (embedCell i x) (center i) = (1/5 : ℝ) * ‖x‖ := by
  rw [dist_eq_norm, embedCell, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]

private theorem approx_in_cell (n : ℕ) (i : Index) (x : Src) (hx : ‖x‖ ≤ 1) :
    approx (n+1) (embedCell i x) = target i + (1/8 : ℝ) • approx n x := by
  classical
  let w := embedCell i x
  have hr : dist w (center i) ≤ (1/5 : ℝ) := by
    change dist (embedCell i x) (center i) ≤ _
    rw [embedCell_dist]
    linarith
  have ha : w ∈ active i := by
    change dist w (center i) < (1/4 : ℝ)
    linarith
  have hχ : bump i w = 1 := (bump i).one_of_mem_closedBall (by
    change dist w (center i) ≤ (21/100 : ℝ)
    linarith)
  have he : zoom i w = x := by
    dsimp [w, zoom, embedCell]
    rw [add_sub_cancel_left, smul_smul]
    norm_num
  change seed w + pull (approx n) w = _
  unfold seed pull
  have hnot (j : Index) (hj : j ≠ i) : w ∉ active j := fun ha' => hj (active_unique ha' ha)
  rw [Finset.sum_eq_single i (fun j _ hj => (outside_support (seedTerm_zero j) (hnot j hj)).eq_of_nhds)
        (by simp),
      Finset.sum_eq_single i (fun j _ hj =>
        (outside_support (pullTerm_zero (approx_local n) j) (hnot j hj)).eq_of_nhds) (by simp)]
  simp [seedTerm, pullTerm, hχ, he]

private theorem approx_covers (n : ℕ) (y : Dst) (hy : ‖y‖ ≤ 1) :
    ∃ x : Src, ‖x‖ ≤ 1 ∧ ‖approx n x - y‖ ≤ (1/8 : ℝ)^n := by
  induction n generalizing y with
  | zero => exact ⟨0, by simp, by simpa [approx] using hy⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := target_cover y hy
    obtain ⟨x, hx, hxy⟩ := ih _ hi
    refine ⟨embedCell i x, (norm_lt_one_of_active (i := i) ?_).le, ?_⟩
    · change dist (embedCell i x) (center i) < (1/4 : ℝ)
      rw [embedCell_dist]
      linarith
    · rw [approx_in_cell n i x hx, pow_succ']
      have he : target i + (1/8 : ℝ) • approx n x - y =
          (1/8 : ℝ) • (approx n x - (8 : ℝ) • (y - target i)) := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [he, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left hxy (by norm_num)

/-- The finite stages approximate every point in the target square. Compactness
of the source cube and uniform convergence turn these approximations into preimages. -/
private theorem limit_covers (y : Dst) (hy : ‖y‖ ≤ 1) : ∃ x : Src, limitMap x = y := by
  choose x hx hxy using fun n => approx_covers n y hy
  have hc : IsClosed (limitMap '' closedBall (0 : Src) 1) :=
    ((isCompact_closedBall (0 : Src) 1).image limit_properties.1.continuous).isClosed
  have hmem : ∀ n, limitMap (x n) ∈ limitMap '' closedBall (0 : Src) 1 :=
    fun n => mem_image_of_mem _ (by simpa only [mem_closedBall, dist_zero_right] using hx n)
  have hz : Tendsto (fun n => (1/8 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n => limitMap (x n)) atTop (𝓝 y) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hu := approx_uniform (ε/2) (by positivity)
    have he := (Metric.tendsto_nhds.mp hz) (ε/2) (by positivity)
    filter_upwards [hu, he] with n hn hn'
    have hpow : (1/8 : ℝ)^n < ε/2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) n)] using hn'
    have h₁ := hn (x n)
    have h₂ : dist (approx n (x n)) y ≤ (1/8 : ℝ)^n := by
      simpa only [dist_eq_norm] using hxy n
    linarith [dist_triangle (limitMap (x n)) (approx n (x n)) y]
  obtain ⟨z, _, hz⟩ := hc.mem_of_tendsto ht (Eventually.of_forall hmem)
  exact ⟨z, hz⟩

private theorem flat_not_surjective {L : Deriv} (h : Flat L) : ¬ Function.Surjective L := by
  intro hs
  obtain ⟨u, hu⟩ := hs ![1, 0]
  obtain ⟨v, hv⟩ := hs ![0, 1]
  have e := h u v
  rw [hu, hv] at e
  norm_num at e

end KaufmanRank

open KaufmanRank in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88739.main) := by
  intro h
  let A := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let B := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun x => B.symm (limitMap (A x))
  let V := B ⁻¹' ball (0 : Dst) 1
  let U := F ⁻¹' V
  have hF : ContDiff ℝ 1 F := B.symm.contDiff.comp (limit_properties.1.comp A.contDiff)
  have hV : IsOpen V := isOpen_ball.preimage B.continuous
  have hU : IsOpen U := hV.preimage hF.continuous
  have himg : F '' U = V := by
    apply Subset.antisymm (image_preimage_subset F V)
    intro y hy
    have hnorm : ‖B y‖ ≤ 1 := by
      have hy' : dist (B y) (0 : Dst) < 1 := hy
      rw [dist_zero_right] at hy'
      exact hy'.le
    obtain ⟨x, hx⟩ := limit_covers (B y) hnorm
    have hFx : F (A.symm x) = y := by simp [F, hx]
    exact ⟨A.symm x, by change F (A.symm x) ∈ V; rwa [hFx], hFx⟩
  have hUV : U.Nonempty := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V := by
      change B 0 ∈ ball (0 : Dst) 1
      simp
    rw [← himg] at h0
    obtain ⟨x, hx, _⟩ := h0
    exact ⟨x, hx⟩
  obtain ⟨x, _, hs⟩ := h U V F hU hV hUV hF.contDiffOn himg
  have hd := (limit_properties.1.differentiable (by norm_num) (A x)).hasFDerivAt
  have hD : fderiv ℝ F x = B.symm.toContinuousLinearMap.comp
      ((fderiv ℝ limitMap (A x)).comp A.toContinuousLinearMap) := by
    exact (B.symm.toContinuousLinearMap.hasFDerivAt.comp x
      (hd.comp x A.toContinuousLinearMap.hasFDerivAt)).fderiv
  apply flat_not_surjective (limit_properties.2 (A x))
  intro y
  obtain ⟨w, hw⟩ := hs (B.symm y)
  refine ⟨A w, B.symm.injective ?_⟩
  simpa only [hD, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hw

