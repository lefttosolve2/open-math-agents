import OMAStatements.S_mo_208110

namespace OMA.S_mo_208110

open Set Filter Topology TopologicalSpace

private abbrev Sequences := ℕ → ℝ
private abbrev unitCondition (x : Sequences) := squareSum x = 1
private abbrev sphereStages := sequenceStages unitCondition

/- Maps of direct unions will be lifted locally to an actual target stage. This also allows
coordinatewise constructions on pairs with their simultaneous finite stages. -/

private def value {X : Type*} {S : ℕ → Set X} (x : DirectUnion S) : X := x.1

private theorem value_injective {X : Type*} {S : ℕ → Set X} :
    Function.Injective (value (S := S)) := Subtype.val_injective

private theorem continuous_stageInclusion {X : Type*} [TopologicalSpace X]
    (S : ℕ → Set X) (n : ℕ) : Continuous (stageInclusion S n) := by
  exact continuous_le_rng (le_iSup (fun k =>
    coinduced (stageInclusion S k) inferInstance) n) continuous_coinduced_rng

private theorem continuous_directUnion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : ℕ → Set X} {f : DirectUnion S → Y} :
    Continuous f ↔ ∀ n, Continuous (f ∘ stageInclusion S n) :=
  continuous_iSup_dom.trans ⟨fun h n => continuous_coinduced_dom.mp (h n),
    fun h n => continuous_coinduced_dom.mpr (h n)⟩

private def RespectsStages {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : ℕ → Set X} {T : ℕ → Set Y} (f : DirectUnion S → DirectUnion T) : Prop :=
  ∀ n (x : S n), ∃ (m : ℕ) (g : S n → T m), ContinuousAt g x ∧
    ∀ᶠ y in 𝓝 x, f (stageInclusion S n y) = stageInclusion T m (g y)

private theorem respects_of_local {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : ℕ → Set X} {T : ℕ → Set Y} {f : DirectUnion S → DirectUnion T}
    (h : ∀ n (x : S n), ∃ (m : ℕ) (g : S n → Y), ContinuousAt g x ∧
      ∀ᶠ y in 𝓝 x, value (f (stageInclusion S n y)) = g y ∧ g y ∈ T m) :
    RespectsStages f := by
  classical
  intro n x
  obtain ⟨m, g, hg, he⟩ := h n x
  have hx : g x ∈ T m := (mem_of_mem_nhds he).2
  let lift (y : S n) : T m := if hy : g y ∈ T m then ⟨g y, hy⟩ else ⟨g x, hx⟩
  have hv : ∀ᶠ y in 𝓝 x, (lift y : Y) = g y :=
    he.mono fun y hy => by simp [lift, hy.2]
  refine ⟨m, lift, IsInducing.subtypeVal.continuousAt_iff.mpr
    (hg.congr_of_eventuallyEq hv), ?_⟩
  filter_upwards [he, hv] with y hy hl
  exact value_injective (hy.1.trans hl.symm)

private theorem RespectsStages.continuous
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : ℕ → Set X} {T : ℕ → Set Y} {f : DirectUnion S → DirectUnion T}
    (hf : RespectsStages f) : Continuous f := by
  rw [continuous_directUnion]
  intro n
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨m, g, hg, he⟩ := hf n x
  exact ((continuous_stageInclusion T m).continuousAt.comp hg).congr_of_eventuallyEq he

private theorem RespectsStages.comp
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : ℕ → Set X} {T : ℕ → Set Y} {U : ℕ → Set Z}
    {f : DirectUnion S → DirectUnion T} {g : DirectUnion T → DirectUnion U}
    (hg : RespectsStages g) (hf : RespectsStages f) : RespectsStages (g ∘ f) := by
  intro n x
  obtain ⟨m, j, hj, hf'⟩ := hf n x
  obtain ⟨k, l, hl, hg'⟩ := hg m (j x)
  refine ⟨k, l ∘ j, hl.comp hj, ?_⟩
  filter_upwards [hf', hj.eventually hg'] with y hy hz
  exact (congrArg g hy).trans hz

private theorem supported_mono {x : Sequences} {m n : ℕ} (hmn : m ≤ n)
    (hx : supported m x) : supported n x :=
  fun _ hi => hx _ (hmn.trans hi)

private theorem squareSum_eq_sum {x : Sequences} {n : ℕ} (hx : supported n x) :
    squareSum x = ∑ i ∈ Finset.range n, x i ^ 2 := by
  apply tsum_eq_sum
  intro i hi
  rw [hx i (Nat.le_of_not_gt fun h => hi (Finset.mem_range.mpr h))]
  norm_num

private theorem squareSum_nonneg (x : Sequences) : 0 ≤ squareSum x :=
  tsum_nonneg fun _ => sq_nonneg _

private theorem squareSum_scale (a : ℝ) (x : Sequences) :
    squareSum (fun i => a * x i) = a ^ 2 * squareSum x := by
  simp only [squareSum, mul_pow, tsum_mul_left]

private theorem unit_nonzero {x : Sequences} (hx : unitCondition x) :
    ∃ i, x i ≠ 0 := by
  by_contra! h
  change squareSum x = 1 at hx
  simp [squareSum, h] at hx

private def pairWrite (n : ℕ) (x : Sequences) (v : ℝ × ℝ) : Sequences :=
  fun i => if i = n then v.1 else if i = n + 1 then v.2 else x i

@[simp] private theorem pairWrite_first (n : ℕ) (x : Sequences) (v : ℝ × ℝ) :
    pairWrite n x v n = v.1 := by simp [pairWrite]

@[simp] private theorem pairWrite_second (n : ℕ) (x : Sequences) (v : ℝ × ℝ) :
    pairWrite n x v (n + 1) = v.2 := by simp [pairWrite]

private theorem pairWrite_other {n i : ℕ} (h₁ : i ≠ n) (h₂ : i ≠ n+1)
    (x : Sequences) (v : ℝ × ℝ) : pairWrite n x v i = x i := by
  simp [pairWrite, h₁, h₂]

private theorem pairWrite_supported {n m : ℕ} {x : Sequences} (hx : supported m x)
    (v : ℝ × ℝ) : supported (max m (n + 2)) (pairWrite n x v) := by
  intro i hi
  rw [pairWrite_other (by omega) (by omega)]
  exact hx i (le_max_left .. |>.trans hi)

private theorem sum_pair_split {m n : ℕ} (hn : n + 2 ≤ m) (x : Sequences) :
    (∑ i ∈ Finset.range m, x i ^ 2) =
      (∑ i ∈ ((Finset.range m).erase n).erase (n + 1), x i ^ 2) +
      x (n + 1) ^ 2 + x n ^ 2 := by
  rw [Finset.sum_erase_add, Finset.sum_erase_add]
  · exact Finset.mem_range.mpr (by omega)
  · simp [Finset.mem_range, show n + 1 < m by omega]

private theorem pairWrite_squareSum {n : ℕ} {x : Sequences} {m : ℕ}
    (hx : supported m x) (v : ℝ × ℝ)
    (hv : v.1 ^ 2 + v.2 ^ 2 = x n ^ 2 + x (n + 1) ^ 2) :
    squareSum (pairWrite n x v) = squareSum x := by
  let k := max m (n + 2)
  rw [squareSum_eq_sum (pairWrite_supported hx v),
    squareSum_eq_sum (supported_mono (le_max_left m (n + 2)) hx),
    sum_pair_split (le_max_right m (n + 2)), sum_pair_split (le_max_right m (n + 2))]
  have he :
      (∑ i ∈ ((Finset.range k).erase n).erase (n + 1), pairWrite n x v i ^ 2) =
        ∑ i ∈ ((Finset.range k).erase n).erase (n + 1), x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_erase] at hi
    rw [pairWrite_other hi.2.1 hi.1]
  change (∑ i ∈ ((Finset.range k).erase n).erase (n + 1), pairWrite n x v i ^ 2) + _ + _ = _
  rw [he, pairWrite_first, pairWrite_second]
  linarith

private theorem pair_square_bound {x : Sequences} (hx : ∃ m, supported m x)
    (n j : ℕ) (hj : j < n) : x j ^ 2 + (x n ^ 2 + x (n + 1) ^ 2) ≤ squareSum x := by
  obtain ⟨m, hm⟩ := hx
  let k := max m (n + 2)
  rw [squareSum_eq_sum (supported_mono (le_max_left m (n + 2)) hm),
    sum_pair_split (le_max_right m (n + 2))]
  have hmem : j ∈ ((Finset.range k).erase n).erase (n + 1) := by
    have hk : n + 2 ≤ k := le_max_right ..
    simp [Finset.mem_range, show j ≠ n by omega, show j ≠ n + 1 by omega, show j < k by omega]
  have hle := Finset.single_le_sum (f := fun i => x i ^ 2)
    (fun i _ => sq_nonneg (x i)) hmem
  linarith



/- A circle of radius `r` has stereographic coordinate `b / (r + a)`
from its negative horizontal pole. These formulas translate that coordinate by `c`
and extend across the pole. -/

private noncomputable def radius (v : ℝ × ℝ) : ℝ :=
  Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

private theorem radius_sq (v : ℝ × ℝ) : radius v ^ 2 = v.1 ^ 2 + v.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private noncomputable def denominator (r c : ℝ) (v : ℝ × ℝ) : ℝ :=
  2 * r + 2 * c * v.2 + c ^ 2 * (r + v.1)

private noncomputable def horizontal (r c : ℝ) (v : ℝ × ℝ) : ℝ :=
  2 * v.1 - 2 * c * v.2 - c ^ 2 * (r + v.1)

private noncomputable def vertical (r c : ℝ) (v : ℝ × ℝ) : ℝ :=
  2 * v.2 + 2 * c * (r + v.1)

private noncomputable def rawMobius (r c : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (r * horizontal r c v / denominator r c v, r * vertical r c v / denominator r c v)

private theorem denominator_pos {r : ℝ} (hr : 0 < r) (c : ℝ)
    (v : ℝ × ℝ) (hv : v.1 ^ 2 + v.2 ^ 2 = r ^ 2) :
    0 < denominator r c v := by
  have ha : 0 ≤ r + v.1 := by
    by_contra! h
    nlinarith [sq_nonneg v.2, mul_pos (show 0 < r - v.1 by linarith) (neg_pos.mpr h)]
  rcases ha.eq_or_lt with hz | hp
  · have hb : v.2 = 0 := by nlinarith
    simp [denominator, hb, ← hz, hr]
  · have h : denominator r c v * (r + v.1) =
        (r + v.1) ^ 2 + (v.2 + c * (r + v.1)) ^ 2 := by
      unfold denominator
      linear_combination -hv
    exact pos_of_mul_pos_left (h ▸ add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _))
      hp.le

private theorem rawMobius_square {r : ℝ} (hr : 0 < r) (c : ℝ)
    (v : ℝ × ℝ) (hv : v.1 ^ 2 + v.2 ^ 2 = r ^ 2) :
    (rawMobius r c v).1 ^ 2 + (rawMobius r c v).2 ^ 2 = r ^ 2 := by
  have hn : horizontal r c v ^ 2 + vertical r c v ^ 2 = denominator r c v ^ 2 := by
    unfold horizontal vertical denominator
    linear_combination 4 * hv
  dsimp only [rawMobius]
  field_simp [ne_of_gt (denominator_pos hr c v hv)]
  linear_combination hn

private theorem rawMobius_inverse {r : ℝ} (hr : 0 < r) (c : ℝ)
    (v : ℝ × ℝ) (hv : v.1 ^ 2 + v.2 ^ 2 = r ^ 2) :
    rawMobius r (-c) (rawMobius r c v) = v := by
  let z := denominator r c v
  have hz : z ≠ 0 := ne_of_gt (denominator_pos hr c v hv)
  have hd : denominator r (-c) (rawMobius r c v) = 4 * r ^ 2 / z := by
    change 2 * r + 2 * (-c) * (r * vertical r c v / z) +
      (-c)^2 * (r + r * horizontal r c v / z) = _
    field_simp [hz]
    dsimp [z, vertical, horizontal, denominator]
    ring
  apply Prod.ext
  · change r * horizontal r (-c) (rawMobius r c v) /
      denominator r (-c) (rawMobius r c v) = _
    rw [hd]
    change r * (2 * (r * horizontal r c v / z) - 2 * (-c) * (r * vertical r c v / z) -
      (-c)^2 * (r + r * horizontal r c v / z)) / (4 * r ^ 2 / z) = _
    field_simp [hz, ne_of_gt hr]
    dsimp [z, horizontal, vertical, denominator]
    ring
  · change r * vertical r (-c) (rawMobius r c v) /
      denominator r (-c) (rawMobius r c v) = _
    rw [hd]
    change r * (2 * (r * vertical r c v / z) +
      2 * (-c) * (r + r * horizontal r c v / z)) / (4 * r ^ 2 / z) = _
    field_simp [hz, ne_of_gt hr]
    dsimp [z, horizontal, vertical, denominator]
    ring

private noncomputable def mobius (c : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  if radius v = 0 then v else rawMobius (radius v) c v

private theorem mobius_square (c : ℝ) (v : ℝ × ℝ) :
    (mobius c v).1 ^ 2 + (mobius c v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  by_cases hz : radius v = 0
  · simp [mobius, hz]
  · rw [mobius, if_neg hz, rawMobius_square _ _ _ (radius_sq v).symm, radius_sq]
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)

private theorem mobius_inverse (c : ℝ) (v : ℝ × ℝ) :
    mobius (-c) (mobius c v) = v := by
  have hr : radius (mobius c v) = radius v := by
    simp only [radius, mobius_square]
  by_cases hz : radius v = 0
  · simp [mobius, hz]
  · rw [mobius, hr, if_neg hz, mobius, if_neg hz]
    exact rawMobius_inverse
      (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)) c v (radius_sq v).symm

private theorem mobius_zero (v : ℝ × ℝ) : mobius 0 v = v := by
  by_cases hv : radius v = 0
  · simp [mobius, hv]
  · rw [mobius, if_neg hv]
    apply Prod.ext <;> dsimp [rawMobius, horizontal, vertical, denominator] <;>
      field_simp [hv] <;> ring

private theorem mobius_negAxis (c a : ℝ) (ha : a ≤ 0) :
    mobius c (a, 0) = (a, 0) := by
  have h : radius (a, 0) = -a := by
    simp [radius, Real.sqrt_sq_eq_abs, abs_of_nonpos ha]
  by_cases hz : a = 0
  · simp [hz, mobius, radius]
  · rw [mobius, h, if_neg (neg_ne_zero.mpr hz)]
    apply Prod.ext <;> dsimp [rawMobius, horizontal, vertical, denominator] <;>
      field_simp [hz] <;> ring

private noncomputable def amount (n : ℕ) (v : ℝ × ℝ) : ℝ :=
  max 0 (((n : ℝ) + 2) * (v.1 ^ 2 + v.2 ^ 2) - ((n : ℝ) + 1))

private noncomputable def planeMove (n : ℕ) (direction : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  mobius (direction * amount n v) v

private theorem planeMove_square (n : ℕ) (direction : ℝ) (v : ℝ × ℝ) :
    (planeMove n direction v).1 ^ 2 + (planeMove n direction v).2 ^ 2 =
      v.1 ^ 2 + v.2 ^ 2 := mobius_square _ _

private theorem planeMove_inverse (n : ℕ) (direction : ℝ) (v : ℝ × ℝ) :
    planeMove n (-direction) (planeMove n direction v) = v := by
  have he : amount n (planeMove n direction v) = amount n v := by
    simp only [amount, planeMove_square]
  rw [planeMove, he, neg_mul]
  exact mobius_inverse _ _

private theorem planeMove_inactive {n : ℕ} (direction : ℝ) {v : ℝ × ℝ}
    (hv : ((n : ℝ) + 2) * (v.1 ^ 2 + v.2 ^ 2) ≤ (n : ℝ) + 1) :
    planeMove n direction v = v := by
  unfold planeMove amount
  rw [max_eq_left (sub_nonpos.mpr hv), mul_zero, mobius_zero]

private theorem planeMove_origin (n : ℕ) (d : ℝ) : planeMove n d (0, 0) = (0, 0) :=
  planeMove_inactive d (by norm_num; positivity)

private theorem planeMove_axis (n : ℕ) : planeMove n 1 (1, 0) = (0, 1) := by
  have ha : amount n (1, 0) = 1 := by
    unfold amount
    have he : ((n : ℝ) + 2) * ((1 : ℝ) ^ 2 + 0 ^ 2) - ((n : ℝ) + 1) = 1 := by ring
    change max 0 (((n : ℝ) + 2) * ((1 : ℝ) ^ 2 + 0 ^ 2) - ((n : ℝ) + 1)) = 1
    rw [he, max_eq_right (by norm_num)]
  have hr : radius (1, 0) = 1 := by norm_num [radius]
  norm_num [planeMove, ha, mobius, hr, rawMobius, horizontal, vertical, denominator]

private theorem continuous_planeMove (n : ℕ) (d : ℝ) : Continuous (planeMove n d) := by
  rw [continuous_iff_continuousAt]
  intro v
  have hc : Continuous (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) := by fun_prop
  have hr : Continuous radius := hc.sqrt
  have ha : Continuous (amount n) := by
    unfold amount
    exact continuous_const.max ((continuous_const.mul hc).sub continuous_const)
  by_cases hv : radius v = 0
  · have hz : v.1 ^ 2 + v.2 ^ 2 = 0 := by rw [← radius_sq, hv]; norm_num
    have hcont : Continuous (fun w : ℝ × ℝ => ((n : ℝ) + 2) * (w.1 ^ 2 + w.2 ^ 2)) :=
      continuous_const.mul hc
    have he := hcont.continuousAt.eventually_lt continuousAt_const
      (show ((n : ℝ) + 2) * (v.1 ^ 2 + v.2 ^ 2) < (n : ℝ) + 1 by rw [hz, mul_zero]; positivity)
    apply continuousAt_id.congr_of_eventuallyEq
    exact he.mono fun w hw => planeMove_inactive d hw.le
  · have hden : Continuous (fun w => denominator (radius w) (d * amount n w) w) := by
      unfold denominator
      fun_prop
    have hh : Continuous (fun w => radius w * horizontal (radius w) (d * amount n w) w) := by
      unfold horizontal
      fun_prop
    have hk : Continuous (fun w => radius w * vertical (radius w) (d * amount n w) w) := by
      unfold vertical
      fun_prop
    have hdz := ne_of_gt (denominator_pos
      (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)) (d * amount n v) v (radius_sq v).symm)
    have hraw : ContinuousAt (fun w => rawMobius (radius w) (d * amount n w) w) v :=
      (hh.continuousAt.div hden.continuousAt hdz).prodMk
        (hk.continuousAt.div hden.continuousAt hdz)
    apply hraw.congr_of_eventuallyEq
    filter_upwards [hr.continuousAt.eventually_ne hv] with w hw
    exact if_neg hw


/- Move the positive axis point from coordinate n to coordinate n+1, with
a cutoff whose support approaches the unit circle as n increases. -/

private noncomputable def move (n : ℕ) (d : ℝ) (x : Sequences) : Sequences :=
  pairWrite n x (planeMove n d (x n, x (n+1)))

private theorem move_other {n i : ℕ} (hn : i ≠ n) (hs : i ≠ n+1)
    (d : ℝ) (x : Sequences) : move n d x i = x i :=
  pairWrite_other hn hs _ _

private theorem move_fixed {n : ℕ} {d : ℝ} {x : Sequences}
    (h : planeMove n d (x n, x (n+1)) = (x n, x (n+1))) :
    move n d x = x := by
  unfold move
  rw [h]
  funext i
  by_cases h₁ : i = n
  · subst i
    exact pairWrite_first ..
  by_cases h₂ : i = n + 1
  · subst i
    exact pairWrite_second ..
  exact pairWrite_other h₁ h₂ _ _

private theorem move_fixed_of_supported {n : ℕ} {x : Sequences}
    (hx : supported n x) (d : ℝ) : move n d x = x := by
  apply move_fixed
  rw [hx n le_rfl, hx (n+1) (by omega), planeMove_origin]

private theorem move_supported {n m : ℕ} {x : Sequences} (hx : supported m x) (d : ℝ) :
    supported (max m (n + 2)) (move n d x) :=
  pairWrite_supported hx _

private theorem move_squareSum {n m : ℕ} {x : Sequences} (hx : supported m x) (d : ℝ) :
    squareSum (move n d x) = squareSum x :=
  pairWrite_squareSum hx _ (planeMove_square n d _)

private theorem move_inverse (n : ℕ) (d : ℝ) (x : Sequences) :
    move n (-d) (move n d x) = x := by
  have h : (move n d x n, move n d x (n+1)) = planeMove n d (x n, x (n+1)) := by
    simp [move]
  funext i
  by_cases h₁ : i = n
  · subst i
    change pairWrite n (move n d x) (planeMove n (-d) _) n = _
    rw [pairWrite_first, h, planeMove_inverse]
  by_cases h₂ : i = n + 1
  · subst i
    change pairWrite n (move n d x) (planeMove n (-d) _) (n+1) = _
    rw [pairWrite_second, h, planeMove_inverse]
  rw [move_other h₁ h₂, move_other h₁ h₂]

private theorem continuous_move (n : ℕ) (d : ℝ) : Continuous (move n d) := by
  apply continuous_pi
  intro i
  have hpair : Continuous (fun x : Sequences => (x n, x (n+1))) :=
    (continuous_apply n).prodMk (continuous_apply (n+1))
  have hc := (continuous_planeMove n d).comp hpair
  by_cases h₁ : i = n
  · subst i
    simpa [move, Function.comp_def] using hc.fst
  by_cases h₂ : i = n + 1
  · subst i
    simpa [move, Function.comp_def] using hc.snd
  simpa [move_other h₁ h₂] using (continuous_apply i : Continuous fun x : Sequences => x i)

private noncomputable def moveEquiv (n : ℕ) : Sequences ≃ Sequences where
  toFun := move n 1
  invFun := move n (-1)
  left_inv := move_inverse n 1
  right_inv x := by simpa only [neg_neg] using move_inverse n (-1) x

private noncomputable def pushThrough : ℕ → Sequences ≃ Sequences
  | 0 => Equiv.refl _
  | n + 1 => (pushThrough n).trans (moveEquiv n)

@[simp] private theorem prefix_succ (n : ℕ) (x : Sequences) :
    pushThrough (n+1) x = move n 1 (pushThrough n x) := rfl

@[simp] private theorem prefix_succ_symm (n : ℕ) (x : Sequences) :
    (pushThrough (n+1)).symm x = (pushThrough n).symm (move n (-1) x) := rfl

private theorem continuous_prefix (n : ℕ) : Continuous (pushThrough n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (continuous_move n 1).comp ih

private theorem continuous_prefix_symm (n : ℕ) : Continuous (pushThrough n).symm := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.comp (continuous_move n (-1))

private theorem prefix_supported (n : ℕ) {m : ℕ} {x : Sequences} (hx : supported m x) :
    supported (max m (n+1)) (pushThrough n x) := by
  induction n with
  | zero => exact supported_mono (le_max_left ..) hx
  | succ n ih =>
    rw [prefix_succ]
    exact supported_mono (by omega) (move_supported ih 1)

private theorem prefix_symm_supported (n : ℕ) {m : ℕ} {x : Sequences} (hx : supported m x) :
    supported (max m (n+1)) ((pushThrough n).symm x) := by
  induction n generalizing m x with
  | zero => exact supported_mono (le_max_left ..) hx
  | succ n ih =>
    rw [prefix_succ_symm]
    exact supported_mono (by omega) (ih (move_supported hx (-1)))

private theorem prefix_squareSum (n : ℕ) {m : ℕ} {x : Sequences} (hx : supported m x) :
    squareSum (pushThrough n x) = squareSum x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefix_succ, move_squareSum (prefix_supported n hx), ih]

private theorem prefix_symm_squareSum (n : ℕ) {m : ℕ} {x : Sequences} (hx : supported m x) :
    squareSum ((pushThrough n).symm x) = squareSum x := by
  have h := prefix_squareSum n (prefix_symm_supported n hx)
  rwa [Equiv.apply_symm_apply, eq_comm] at h

private theorem prefix_symm_stable {m n : ℕ} {x : Sequences}
    (hmn : m ≤ n) (hx : supported m x) :
    (pushThrough n).symm x = (pushThrough m).symm x := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [prefix_succ_symm, move_fixed_of_supported (supported_mono hmn hx), ih]

private theorem prefix_earlier {m n j : ℕ} (hmn : m ≤ n) (hj : j < m)
    (x : Sequences) : pushThrough n x j = pushThrough m x j := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih => rw [prefix_succ, move_other (by omega) (by omega), ih]

private def axis (n : ℕ) (a : ℝ) : Sequences :=
  fun i => if i = n then a else 0

private theorem squareSum_axis (n : ℕ) (a : ℝ) : squareSum (axis n a) = a ^ 2 := by
  rw [squareSum, tsum_eq_single n]
  · simp [axis]
  · intro b hb
    simp [axis, hb]

private theorem move_axis (n : ℕ) : move n 1 (axis n 1) = axis (n+1) 1 := by
  have hs : (axis n 1 n, axis n 1 (n+1)) = (1, 0) := by simp [axis]
  unfold move
  rw [hs, planeMove_axis]
  funext i
  by_cases h₁ : i = n
  · subst i
    simp [axis]
  by_cases h₂ : i = n + 1
  · subst i
    simp [axis]
  simp [pairWrite_other h₁ h₂, axis, h₁, h₂]

private theorem prefix_axis (n : ℕ) : pushThrough n (axis 0 1) = axis n 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefix_succ, ih, move_axis]

private abbrev pole := axis 0 1
private abbrev puncturedStages := sequenceStages (fun x => unitCondition x ∧ x ≠ pole)
private abbrev Punctured := DirectUnion puncturedStages

private theorem inverse_prefix_avoids_pole {m : ℕ} {x : Sequences} (hx : supported m x) :
    (pushThrough m).symm x ≠ pole := by
  intro he
  have he' : x = axis m 1 := by
    have he₁ := congrArg (pushThrough m) he
    rw [Equiv.apply_symm_apply] at he₁
    exact he₁.trans (prefix_axis m)
  have hz : x m = 0 := hx m le_rfl
  rw [he', axis, if_pos rfl] at hz
  norm_num at hz

private noncomputable def puncture (x : SphereInf) : Punctured :=
  ⟨(pushThrough x.2.choose).symm (value x), ⟨x.2.choose + 1,
    by
      have hx : supported x.2.choose (value x) := x.2.choose_spec.1
      exact ⟨by simpa using prefix_symm_supported x.2.choose hx,
        (prefix_symm_squareSum x.2.choose hx).trans x.2.choose_spec.2,
        inverse_prefix_avoids_pole hx⟩⟩⟩

private theorem value_puncture (x : SphereInf) {n : ℕ} (hn : supported n (value x)) :
    value (puncture x) = (pushThrough n).symm (value x) := by
  change (pushThrough x.2.choose).symm (value x) = _
  have hx : supported x.2.choose (value x) := x.2.choose_spec.1
  rcases le_total n x.2.choose with h | h
  · exact prefix_symm_stable h hn
  · exact (prefix_symm_stable h hx).symm

private theorem puncture_injective : Function.Injective puncture := by
  intro x y h
  let n := max x.2.choose y.2.choose
  have h₁ : supported n (value x) := supported_mono (le_max_left ..) x.2.choose_spec.1
  have h₂ : supported n (value y) := supported_mono (le_max_right ..) y.2.choose_spec.1
  apply value_injective
  apply (pushThrough n).symm.injective
  rw [← value_puncture x h₁, ← value_puncture y h₂, h]

private theorem puncture_respects : RespectsStages puncture := by
  apply respects_of_local
  intro n x
  refine ⟨n+1, fun y => (pushThrough n).symm (y : Sequences),
    ((continuous_prefix_symm n).comp continuous_subtype_val).continuousAt, ?_⟩
  apply Eventually.of_forall
  intro y
  exact ⟨value_puncture _ y.2.1,
    by simpa using prefix_symm_supported n y.2.1,
    (prefix_symm_squareSum n y.2.1).trans y.2.2, inverse_prefix_avoids_pole y.2.1⟩


/- Forward compositions stabilize locally on each punctured finite stage.
A nonzero coordinate left behind bounds all later plane radii below one.
If there is no such coordinate, the point is on the negative axis, which
is fixed on the next move for the whole negative-axis slice of that stage. -/

private def StableAt (x : Sequences) (k : ℕ) : Prop :=
  supported (k+1) (pushThrough k x) ∧ ∀ n ≥ k, move n 1 (pushThrough k x) = pushThrough k x

private theorem stable_prefix {x : Sequences} {k n : ℕ} (hs : StableAt x k)
    (hkn : k ≤ n) : pushThrough n x = pushThrough k x := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih => rw [prefix_succ, ih, hs.2 n hkn]

private theorem stable_locally (m : ℕ) (x : puncturedStages m) :
    ∃ k, ∀ᶠ (y : puncturedStages m) in 𝓝 x, StableAt (y : Sequences) k := by
  have hs (y : puncturedStages m) {k : ℕ} (h : m ≤ k) :
      supported (k+1) (pushThrough k (y : Sequences)) := by
    simpa only [max_eq_right (show m ≤ k+1 by omega)] using prefix_supported k y.2.1
  have hq (y : puncturedStages m) (k : ℕ) :
      squareSum (pushThrough k (y : Sequences)) = 1 :=
    (prefix_squareSum k y.2.1).trans y.2.2.1
  by_cases h : ∃ j < m, pushThrough m (x : Sequences) j ≠ 0
  · obtain ⟨j, hj, hjx⟩ := h
    obtain ⟨δ, hδ, hxδ⟩ := exists_between (sq_pos_of_ne_zero hjx)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    let k := max m N
    have hmk : m ≤ k := le_max_left ..
    have hc : Continuous (fun y : puncturedStages m => pushThrough m (y : Sequences) j ^ 2) :=
      (((continuous_apply j).comp (continuous_prefix m)).comp continuous_subtype_val).pow 2
    refine ⟨k, ?_⟩
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hxδ] with y hy
    refine ⟨hs y hmk, ?_⟩
    intro n hkn
    apply move_fixed
    apply planeMove_inactive
    have hjn : j < n := by omega
    have hpair := pair_square_bound ⟨k+1, hs y hmk⟩ n j hjn
    rw [hq y k, prefix_earlier hmk hj] at hpair
    have hq' : pushThrough k (y : Sequences) n ^ 2 + pushThrough k (y : Sequences) (n+1) ^ 2 ≤
        1 - δ := by linarith
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right m N).trans hkn
    have hnd : 1 < ((n : ℝ) + 2) * δ := by
      apply (div_lt_iff₀ hδ).mp
      linarith
    have hm' := mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (n : ℝ) + 2)
    change ((n : ℝ) + 2) *
      (pushThrough k (y : Sequences) n ^ 2 + pushThrough k (y : Sequences) (n+1) ^ 2) ≤ (n : ℝ) + 1
    nlinarith only [hm', hnd]
  · have he : pushThrough m (x : Sequences) = axis m (pushThrough m (x : Sequences) m) := by
      funext i
      by_cases hi : i = m
      · subst i
        simp [axis]
      rw [axis, if_neg hi]
      by_cases hj : i < m
      · by_contra hne
        exact h ⟨i, hj, hne⟩
      exact hs x le_rfl i (by omega)
    have hne : pushThrough m (x : Sequences) m ≠ 1 := by
      intro h1
      apply x.2.2.2
      apply (pushThrough m).injective
      rw [prefix_axis, he, h1]
    have hsq : pushThrough m (x : Sequences) m ^ 2 = 1 := by
      have hx := hq x m
      rwa [he, squareSum_axis] at hx
    have hneg : pushThrough m (x : Sequences) m < 0 := by
      have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (by norm_num : (1 : ℝ) = 1 ^ 2))
      rcases hcases with h1 | h1
      · exact (hne h1).elim
      · rw [h1]; norm_num
    have hc : Continuous (fun y : puncturedStages m => pushThrough m (y : Sequences) m) :=
      ((continuous_apply m).comp (continuous_prefix m)).comp continuous_subtype_val
    refine ⟨m, ?_⟩
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hneg] with y hy
    refine ⟨hs y le_rfl, ?_⟩
    intro n hn
    by_cases hk : n = m
    · subst n
      apply move_fixed
      rw [hs y le_rfl (m+1) le_rfl]
      exact mobius_negAxis _ _ hy.le
    exact move_fixed_of_supported (supported_mono (by omega) (hs y le_rfl)) 1

private theorem stable_exists (x : Punctured) : ∃ k, StableAt (value x) k := by
  let y : puncturedStages x.2.choose := ⟨value x, x.2.choose_spec⟩
  obtain ⟨k, hk⟩ := stable_locally _ y
  have hy : y ∈ {v : puncturedStages x.2.choose | StableAt (v : Sequences) k} :=
    mem_of_mem_nhds hk
  exact ⟨k, hy⟩

private noncomputable def unpuncture (x : Punctured) : SphereInf :=
  ⟨pushThrough (stable_exists x).choose (value x), ⟨(stable_exists x).choose+1,
    (stable_exists x).choose_spec.1,
    (prefix_squareSum (stable_exists x).choose x.2.choose_spec.1).trans x.2.choose_spec.2.1⟩⟩

private theorem value_unpuncture (x : Punctured) {k : ℕ} (hk : StableAt (value x) k) :
    value (unpuncture x) = pushThrough k (value x) := by
  change pushThrough (stable_exists x).choose (value x) = _
  rcases le_total k (stable_exists x).choose with h | h
  · exact stable_prefix hk h
  · exact (stable_prefix (stable_exists x).choose_spec h).symm

private theorem puncture_unpuncture (x : Punctured) : puncture (unpuncture x) = x := by
  obtain ⟨k, hk⟩ := stable_exists x
  have hs : supported (k+1) (value (unpuncture x)) := by
    rw [value_unpuncture x hk]
    exact hk.1
  apply value_injective
  rw [value_puncture _ hs, value_unpuncture x hk, ← stable_prefix hk (Nat.le_succ k),
    Equiv.symm_apply_apply]

private theorem unpuncture_puncture (x : SphereInf) : unpuncture (puncture x) = x :=
  puncture_injective (puncture_unpuncture (puncture x))

private theorem unpuncture_respects : RespectsStages unpuncture := by
  apply respects_of_local
  intro n x
  obtain ⟨k, hk⟩ := stable_locally n x
  refine ⟨k+1, fun y => pushThrough k (y : Sequences),
    ((continuous_prefix k).comp continuous_subtype_val).continuousAt, ?_⟩
  filter_upwards [hk] with y hy
  exact ⟨value_unpuncture _ hy, hy.1, (prefix_squareSum k y.2.1).trans y.2.2.1⟩


/- Stereographic projection identifies the punctured sphere with the
finite-support real sequences, with both directions continuous on stages. -/

private abbrev vectorStages := sequenceStages (fun _ => True)
private abbrev VectorInf := DirectUnion vectorStages

private def seqCons (a : ℝ) (x : Sequences) : Sequences
  | 0 => a
  | i + 1 => x i

private def seqTail (x : Sequences) : Sequences := fun i => x (i+1)

private theorem cons_tail (x : Sequences) : seqCons (x 0) (seqTail x) = x := by
  funext i
  cases i <;> rfl

private theorem supported_cons {x : Sequences} {n : ℕ} (hx : supported n x) (a : ℝ) :
    supported (n+1) (seqCons a x) := by
  intro i hi
  cases i with
  | zero => omega
  | succ i => exact hx i (by omega)

private theorem supported_tail {x : Sequences} {n : ℕ} (hx : supported n x) :
    supported n (seqTail x) := fun i hi => hx (i+1) (by omega)

private theorem supported_scale {x : Sequences} {n : ℕ} (hx : supported n x) (a : ℝ) :
    supported n (fun i => a * x i) := by
  intro i hi
  change a * x i = 0
  rw [hx i hi, mul_zero]

private theorem squareSum_cons {x : Sequences} {n : ℕ} (hx : supported n x) (a : ℝ) :
    squareSum (seqCons a x) = a ^ 2 + squareSum x := by
  rw [squareSum_eq_sum (supported_cons hx a), squareSum_eq_sum hx, Finset.sum_range_succ']
  simp [seqCons, add_comm]

private theorem squareSum_split {x : Sequences} {n : ℕ} (hx : supported n x) :
    squareSum x = x 0 ^ 2 + squareSum (seqTail x) := by
  simpa only [cons_tail] using squareSum_cons (supported_tail hx) (x 0)

private theorem coordinates_zero_of_squareSum_zero {x : Sequences} {n : ℕ} (hx : supported n x)
    (hq : squareSum x = 0) (i : ℕ) : x i = 0 := by
  by_cases hi : i < n
  · rw [squareSum_eq_sum hx] at hq
    have hle := Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_range.mpr hi)
    nlinarith only [hle, hq, sq_nonneg (x i)]
  · exact hx i (by omega)

private theorem head_ne_one {x : Sequences} {n : ℕ} (hx : supported n x)
    (hunit : unitCondition x) (hp : x ≠ pole) : x 0 ≠ 1 := by
  intro h0
  have hsplit := squareSum_split hx
  change squareSum x = 1 at hunit
  rw [hunit, h0] at hsplit
  have hz : squareSum (seqTail x) = 0 := by linarith
  apply hp
  funext i
  cases i with
  | zero => exact h0
  | succ i =>
    exact coordinates_zero_of_squareSum_zero (supported_tail hx) hz i

private noncomputable def stereoSeq (x : Sequences) : Sequences :=
  fun i => (1 / (1 - x 0)) * x (i+1)

private noncomputable def unStereoSeq (x : Sequences) : Sequences :=
  seqCons ((squareSum x - 1) / (squareSum x + 1))
    (fun i => (2 / (squareSum x + 1)) * x i)

private theorem stereo_supported {x : Sequences} {n : ℕ} (hx : supported n x) :
    supported n (stereoSeq x) :=
  supported_scale (supported_tail hx) _

private theorem unStereo_supported {x : Sequences} {n : ℕ} (hx : supported n x) :
    supported (n+1) (unStereoSeq x) :=
  supported_cons (supported_scale hx _) _

private theorem stereoDenom_pos (x : Sequences) : 0 < squareSum x + 1 := by
  linarith only [squareSum_nonneg x]

private theorem unStereo_unit {x : Sequences} {n : ℕ} (hx : supported n x) :
    unitCondition (unStereoSeq x) := by
  change squareSum (unStereoSeq x) = 1
  unfold unStereoSeq
  rw [squareSum_cons (supported_scale hx _), squareSum_scale]
  field_simp [ne_of_gt (stereoDenom_pos x)]
  ring

private theorem unStereo_gap (x : Sequences) :
    1 - unStereoSeq x 0 = 2 / (squareSum x + 1) := by
  change 1 - (squareSum x - 1) / (squareSum x + 1) = _
  field_simp [ne_of_gt (stereoDenom_pos x)]
  ring

private theorem unStereo_ne_pole (x : Sequences) : unStereoSeq x ≠ pole := by
  intro h
  have hz : 1 - unStereoSeq x 0 = 0 := by rw [h]; norm_num [pole, axis]
  rw [unStereo_gap] at hz
  exact (div_pos (by norm_num) (stereoDenom_pos x)).ne' hz

private theorem squareSum_stereo {x : Sequences} {n : ℕ} (hx : supported n x)
    (hunit : unitCondition x) (h0 : x 0 ≠ 1) :
    squareSum (stereoSeq x) = (1 + x 0) / (1 - x 0) := by
  have ht : squareSum (seqTail x) = 1 - x 0 ^ 2 := by
    have he := squareSum_split hx
    change squareSum x = 1 at hunit
    rw [hunit] at he
    linarith
  change squareSum (fun i => (1 / (1 - x 0)) * seqTail x i) = _
  rw [squareSum_scale, ht]
  field_simp [sub_ne_zero.mpr h0.symm]
  ring

private theorem unStereo_stereo {x : Sequences} {n : ℕ} (hx : supported n x)
    (hunit : unitCondition x) (h0 : x 0 ≠ 1) : unStereoSeq (stereoSeq x) = x := by
  have hd : 1 - x 0 ≠ 0 := sub_ne_zero.mpr h0.symm
  have hp : squareSum (stereoSeq x) + 1 = 2 / (1 - x 0) := by
    rw [squareSum_stereo hx hunit h0]
    field_simp [hd]
    ring
  have hm : squareSum (stereoSeq x) - 1 = 2 * x 0 / (1 - x 0) := by
    rw [squareSum_stereo hx hunit h0]
    field_simp [hd]
    ring
  funext i
  cases i with
  | zero =>
    change (squareSum (stereoSeq x) - 1) / (squareSum (stereoSeq x) + 1) = _
    rw [hp, hm]
    field_simp [hd]
  | succ i =>
    change (2 / (squareSum (stereoSeq x) + 1)) * ((1 / (1 - x 0)) * x (i+1)) = _
    rw [hp]
    field_simp [hd]

private theorem stereo_unStereo (x : Sequences) : stereoSeq (unStereoSeq x) = x := by
  funext i
  change (1 / (1 - unStereoSeq x 0)) * ((2 / (squareSum x + 1)) * x i) = _
  rw [unStereo_gap]
  field_simp [ne_of_gt (stereoDenom_pos x)]

private noncomputable def stereo (x : Punctured) : VectorInf :=
  ⟨stereoSeq (value x), ⟨x.2.choose, stereo_supported x.2.choose_spec.1, trivial⟩⟩

private noncomputable def unStereo (x : VectorInf) : Punctured :=
  ⟨unStereoSeq (value x), ⟨x.2.choose+1,
    unStereo_supported x.2.choose_spec.1, unStereo_unit x.2.choose_spec.1, unStereo_ne_pole _⟩⟩

private theorem unStereo_stereoPoint (x : Punctured) : unStereo (stereo x) = x := by
  apply value_injective
  exact unStereo_stereo x.2.choose_spec.1 x.2.choose_spec.2.1
    (head_ne_one x.2.choose_spec.1 x.2.choose_spec.2.1 x.2.choose_spec.2.2)

private theorem stereo_unStereoPoint (x : VectorInf) : stereo (unStereo x) = x :=
  value_injective (stereo_unStereo (value x))

private theorem stereo_respects : RespectsStages stereo := by
  apply respects_of_local
  intro n x
  have hc (i : ℕ) : Continuous (fun y : puncturedStages n => (y : Sequences) i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hd (y : puncturedStages n) : 1 - (y : Sequences) 0 ≠ 0 :=
    sub_ne_zero.mpr (head_ne_one y.2.1 y.2.2.1 y.2.2.2).symm
  have hcont : Continuous (fun y : puncturedStages n => stereoSeq (y : Sequences)) := by
    apply continuous_pi
    intro i
    exact (continuous_const.div (continuous_const.sub (hc 0)) hd).mul (hc (i+1))
  exact ⟨n, fun y => stereoSeq (y : Sequences), hcont.continuousAt,
    Eventually.of_forall fun y => ⟨rfl, stereo_supported y.2.1, trivial⟩⟩

private theorem unStereo_respects : RespectsStages unStereo := by
  apply respects_of_local
  intro n x
  have hq : Continuous (fun y : vectorStages n => squareSum (y : Sequences)) := by
    have he (y : vectorStages n) := squareSum_eq_sum y.2.1
    simp_rw [he]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).pow 2
  have hn (y : vectorStages n) : squareSum (y : Sequences) + 1 ≠ 0 :=
    ne_of_gt (stereoDenom_pos _)
  have hcont : Continuous (fun y : vectorStages n => unStereoSeq (y : Sequences)) := by
    apply continuous_pi
    intro i
    cases i with
    | zero => exact (hq.sub continuous_const).div (hq.add continuous_const) hn
    | succ i =>
      exact (continuous_const.div (hq.add continuous_const) hn).mul
        ((continuous_apply i).comp continuous_subtype_val)
  exact ⟨n+1, fun y => unStereoSeq (y : Sequences), hcont.continuousAt,
    Eventually.of_forall fun y =>
      ⟨rfl, unStereo_supported y.2.1, unStereo_unit y.2.1, unStereo_ne_pole _⟩⟩

private noncomputable def sphereChart : SphereInf ≃ VectorInf where
  toFun := stereo ∘ puncture
  invFun := unpuncture ∘ unStereo
  left_inv x := by simp only [Function.comp_apply, unStereo_stereoPoint, unpuncture_puncture]
  right_inv x := by simp only [Function.comp_apply, puncture_unpuncture, stereo_unStereoPoint]

private theorem sphereChart_respects : RespectsStages sphereChart :=
  stereo_respects.comp puncture_respects

private theorem sphereChart_symm_respects : RespectsStages sphereChart.symm :=
  unpuncture_respects.comp unStereo_respects


/- Conjugate the antipodal involution into the sequence space.
Interleave two copies of that space to apply one involution per channel. -/

private def negateSphere (x : SphereInf) : SphereInf :=
  ⟨fun i => -(value x) i, ⟨x.2.choose,
    by
      have hs : supported x.2.choose (value x) := x.2.choose_spec.1
      intro i hi
      simp [hs i hi],
    by
      have hu : squareSum (value x) = 1 := x.2.choose_spec.2
      change squareSum (fun i => -(value x) i) = 1
      simpa only [squareSum, neg_sq] using hu⟩⟩

private theorem negateSphere_twice (x : SphereInf) : negateSphere (negateSphere x) = x := by
  apply value_injective
  funext i
  exact neg_neg _

private theorem negateSphere_free (x : SphereInf) : negateSphere x ≠ x := by
  obtain ⟨i, hi⟩ := unit_nonzero x.2.choose_spec.2
  change value x i ≠ 0 at hi
  intro he
  have h := congrArg (fun x : SphereInf => value x i) he
  change -(value x) i = value x i at h
  exact hi (by linarith)

private theorem negateSphere_respects : RespectsStages negateSphere := by
  apply respects_of_local
  intro n x
  have hc : Continuous (fun y : sphereStages n => fun i => -(y : Sequences) i) :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).neg
  refine ⟨n, fun y => fun i => -(y : Sequences) i, hc.continuousAt, Eventually.of_forall ?_⟩
  intro y
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    change -(y : Sequences) i = 0
    rw [y.2.1 i hi, neg_zero]
  · change squareSum (fun i => -(y : Sequences) i) = 1
    simpa only [squareSum, neg_sq] using y.2.2

private noncomputable def antipodalVector (x : VectorInf) : VectorInf :=
  sphereChart (negateSphere (sphereChart.symm x))

private theorem antipodalVector_twice (x : VectorInf) :
    antipodalVector (antipodalVector x) = x := by
  unfold antipodalVector
  rw [Equiv.symm_apply_apply, negateSphere_twice, Equiv.apply_symm_apply]

private theorem antipodalVector_free (x : VectorInf) : antipodalVector x ≠ x := by
  intro he
  apply negateSphere_free (sphereChart.symm x)
  simpa only [antipodalVector, Equiv.symm_apply_apply] using congrArg sphereChart.symm he

private theorem antipodalVector_respects : RespectsStages antipodalVector :=
  sphereChart_respects.comp (negateSphere_respects.comp sphereChart_symm_respects)

private noncomputable def flip (b : ZMod 2) (x : VectorInf) : VectorInf :=
  if b = 0 then x else antipodalVector x

private theorem zmod_two_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have hb := ZMod.val_lt b
  rcases (show b.val = 0 ∨ b.val = 1 by omega) with h | h
  · exact Or.inl ((ZMod.val_eq_zero b).mp h)
  · exact Or.inr (ZMod.val_injective 2 (h.trans (ZMod.val_one'' (by decide)).symm))

private theorem flip_add (a b : ZMod 2) (x : VectorInf) :
    flip (a+b) x = flip a (flip b x) := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [flip, antipodalVector_twice, show (1 : ZMod 2) ≠ 0 by decide,
      show (1 : ZMod 2) + 1 = 0 by decide]

private theorem flip_fixed {b : ZMod 2} {x : VectorInf} (hx : flip b x = x) : b = 0 := by
  by_contra hb
  exact antipodalVector_free x (by simpa [flip, hb] using hx)

private theorem flip_respects (b : ZMod 2) : RespectsStages (flip b) := by
  by_cases hb : b = 0
  · intro n x
    exact ⟨n, id, continuousAt_id, Eventually.of_forall fun y => by simp [flip, hb]⟩
  · have he : flip b = antipodalVector := funext fun _ => if_neg hb
    rw [he]
    exact antipodalVector_respects

private def stride (b : ℕ) (x : Sequences) : Sequences := fun i => x (2*i+b)

private def interleave (x y : Sequences) : Sequences :=
  fun i => if i % 2 = 0 then x (i/2) else y (i/2)

private theorem stride_supported {x : Sequences} {n : ℕ} (hx : supported n x) (b : ℕ) :
    supported n (stride b x) := fun i hi => hx (2*i+b) (by omega)

private theorem interleave_supported {x y : Sequences} {m n : ℕ} (hx : supported m x)
    (hy : supported n y) : supported (2 * max m n) (interleave x y) := by
  intro i hi
  have hm : m ≤ max m n := le_max_left ..
  have hn : n ≤ max m n := le_max_right ..
  simp [interleave, hx (i/2) (by omega), hy (i/2) (by omega)]

private def channel (b : ℕ) (x : VectorInf) : VectorInf :=
  ⟨stride b (value x), ⟨x.2.choose, stride_supported x.2.choose_spec.1 b, trivial⟩⟩

private def join (x y : VectorInf) : VectorInf :=
  ⟨interleave (value x) (value y), ⟨2 * max x.2.choose y.2.choose,
    interleave_supported x.2.choose_spec.1 y.2.choose_spec.1, trivial⟩⟩

private theorem channel_join_even (x y : VectorInf) : channel 0 (join x y) = x := by
  apply value_injective
  funext i
  change interleave (value x) (value y) (2*i+0) = _
  simp [interleave, show 2*i % 2 = 0 by omega, show 2*i / 2 = i by omega]

private theorem channel_join_odd (x y : VectorInf) : channel 1 (join x y) = y := by
  apply value_injective
  funext i
  change interleave (value x) (value y) (2*i+1) = _
  simp [interleave, show (2*i+1) / 2 = i by omega]

private theorem join_channels (x : VectorInf) : join (channel 0 x) (channel 1 x) = x := by
  apply value_injective
  funext i
  change interleave (stride 0 (value x)) (stride 1 (value x)) i = _
  by_cases hi : i % 2 = 0
  · simp [interleave, stride, hi, show 2*(i/2) = i by omega]
  · simp [interleave, stride, hi, show 2*(i/2)+1 = i by omega]

private theorem channel_respects (b : ℕ) : RespectsStages (channel b) := by
  apply respects_of_local
  intro n x
  have hc : Continuous (fun y : vectorStages n => stride b (y : Sequences)) :=
    continuous_pi fun i => (continuous_apply (2*i+b)).comp continuous_subtype_val
  exact ⟨n, fun y => stride b (y : Sequences), hc.continuousAt,
    Eventually.of_forall fun y => ⟨rfl, stride_supported y.2.1 b, trivial⟩⟩

private theorem continuous_interleave :
    Continuous (fun z : Sequences × Sequences => interleave z.1 z.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i % 2 = 0
  · simpa only [interleave, if_pos hi, Function.comp_def] using
      ((continuous_apply (i/2)).comp continuous_fst :
        Continuous fun z : Sequences × Sequences => z.1 (i/2))
  · simpa only [interleave, if_neg hi, Function.comp_def] using
      ((continuous_apply (i/2)).comp continuous_snd :
        Continuous fun z : Sequences × Sequences => z.2 (i/2))

private theorem join_respects {f g : VectorInf → VectorInf}
    (hf : RespectsStages f) (hg : RespectsStages g) :
    RespectsStages (fun x => join (f x) (g x)) := by
  apply respects_of_local
  intro n x
  obtain ⟨m, j, hj, hf'⟩ := hf n x
  obtain ⟨k, l, hl, hg'⟩ := hg n x
  have hpair : ContinuousAt (fun y => ((j y : Sequences), (l y : Sequences))) x :=
    (continuous_subtype_val.continuousAt.comp hj).prodMk
      (continuous_subtype_val.continuousAt.comp hl)
  refine ⟨2 * max m k, fun y => interleave (j y : Sequences) (l y : Sequences),
    continuous_interleave.continuousAt.comp hpair, ?_⟩
  filter_upwards [hf', hg'] with y hy hz
  refine ⟨?_, interleave_supported (j y).2.1 (l y).2.1, trivial⟩
  change interleave (value (f (stageInclusion _ _ y))) (value (g (stageInclusion _ _ y))) = _
  rw [hy, hz]
  rfl

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private noncomputable def actVector (g : Klein) (x : VectorInf) : VectorInf :=
  join (flip (Multiplicative.toAdd g).1 (channel 0 x))
    (flip (Multiplicative.toAdd g).2 (channel 1 x))

private theorem actVector_one (x : VectorInf) : actVector 1 x = x := by
  change join (flip 0 (channel 0 x)) (flip 0 (channel 1 x)) = x
  simp [flip, join_channels]

private theorem actVector_mul (g h : Klein) (x : VectorInf) :
    actVector (g*h) x = actVector g (actVector h x) := by
  simp only [actVector, channel_join_even, channel_join_odd]
  change join (flip ((Multiplicative.toAdd g).1 + (Multiplicative.toAdd h).1) (channel 0 x))
    (flip ((Multiplicative.toAdd g).2 + (Multiplicative.toAdd h).2) (channel 1 x)) = _
  rw [flip_add, flip_add]

private theorem actVector_fixed {g : Klein} {x : VectorInf} (hx : actVector g x = x) : g = 1 := by
  have h₁ : flip (Multiplicative.toAdd g).1 (channel 0 x) = channel 0 x := by
    simpa only [actVector, channel_join_even] using congrArg (channel 0) hx
  have h₂ : flip (Multiplicative.toAdd g).2 (channel 1 x) = channel 1 x := by
    simpa only [actVector, channel_join_odd] using congrArg (channel 1) hx
  change Multiplicative.toAdd g = ((0, 0) : ZMod 2 × ZMod 2)
  exact Prod.ext (flip_fixed h₁) (flip_fixed h₂)

private theorem actVector_respects (g : Klein) : RespectsStages (actVector g) :=
  join_respects ((flip_respects (Multiplicative.toAdd g).1).comp (channel_respects 0))
    ((flip_respects (Multiplicative.toAdd g).2).comp (channel_respects 1))

private noncomputable def actSphere (g : Klein) (x : SphereInf) : SphereInf :=
  sphereChart.symm (actVector g (sphereChart x))

private theorem actSphere_one (x : SphereInf) : actSphere 1 x = x := by
  rw [actSphere, actVector_one, Equiv.symm_apply_apply]

private theorem actSphere_mul (g h : Klein) (x : SphereInf) :
    actSphere (g*h) x = actSphere g (actSphere h x) := by
  simp only [actSphere, Equiv.apply_symm_apply, actVector_mul]

private theorem actSphere_fixed {g : Klein} {x : SphereInf} (hx : actSphere g x = x) : g = 1 := by
  apply actVector_fixed (x := sphereChart x)
  simpa only [actSphere, Equiv.apply_symm_apply] using congrArg sphereChart hx

private theorem continuous_actSphere (g : Klein) : Continuous (actSphere g) :=
  (sphereChart_symm_respects.comp ((actVector_respects g).comp sphereChart_respects)).continuous

private noncomputable def actionHomeomorph (g : Klein) : SphereInf ≃ₜ SphereInf where
  toFun := actSphere g
  invFun := actSphere g⁻¹
  left_inv x := by rw [← actSphere_mul, inv_mul_cancel, actSphere_one]
  right_inv x := by rw [← actSphere_mul, mul_inv_cancel, actSphere_one]
  continuous_toFun := continuous_actSphere g
  continuous_invFun := continuous_actSphere g⁻¹

private noncomputable def actionRep : Klein →* (SphereInf ≃ₜ SphereInf) where
  toFun := actionHomeomorph
  map_one' := Homeomorph.ext actSphere_one
  map_mul' g h := Homeomorph.ext (actSphere_mul g h)

end OMA.S_mo_208110

theorem OMA.solution : type_of% @OMA.S_mo_208110.main := by
  exact ⟨OMA.S_mo_208110.actionRep, fun _ _ h => OMA.S_mo_208110.actSphere_fixed h⟩
