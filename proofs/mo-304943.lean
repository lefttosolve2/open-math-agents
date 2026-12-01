import OMAStatements.S_mo_304943

namespace C3HolderDensity

open Set Filter Metric OMA.S_mo_304943
open scoped Topology

noncomputable def cusp : ℝ → ℝ := (fun x => x ^ (3 / 2 : ℝ)) - fun x => (x + 1) / 2

noncomputable def slope (x : ℝ) : ℝ := 3 / 2 * Real.sqrt x - 1 / 2

theorem pow_neg_zero {x : ℝ} (hx : x < 0) : x ^ (3 / 2 : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hx, show (3 / 2 : ℝ) * Real.pi =
    Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]

theorem hasDerivAt_cusp (x : ℝ) : HasDerivAt cusp (slope x) x := by
  have hlin : HasDerivAt (fun y : ℝ => (y + 1) / 2) (1 / 2) x :=
    ((hasDerivAt_id x).add_const 1).div_const 2
  by_cases hx : x < 0
  · have h : HasDerivAt (fun y : ℝ => y ^ (3 / 2 : ℝ)) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (gt_mem_nhds hx |>.mono fun _ h => pow_neg_zero h)
    simpa [cusp, slope, Real.sqrt_eq_zero_of_nonpos hx.le] using h.sub hlin
  · have h := Real.hasDerivAt_rpow_const (x := x) (p := 3 / 2) (Or.inr (by norm_num))
    norm_num at h
    simpa [cusp, slope, Real.sqrt_eq_rpow] using h.sub hlin

theorem cusp_contDiff : ContDiff ℝ 1 cusp := by
  rw [contDiff_one_iff_deriv]
  have h : deriv cusp = slope := funext fun x => (hasDerivAt_cusp x).deriv
  refine ⟨fun x => (hasDerivAt_cusp x).differentiableAt, ?_⟩
  rw [h]
  exact (continuous_const.mul Real.continuous_sqrt).sub continuous_const

theorem sqrt_holder (x y : ℝ) : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  suffices h : ∀ a b : ℝ, b ≤ a → |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| by
    obtain hxy | hyx := le_total y x
    · exact h x y hxy
    · rw [abs_sub_comm (Real.sqrt x), abs_sub_comm x]
      exact h y x hyx
  intro a b hba
  have hs := Real.sqrt_le_sqrt hba
  rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr hba)]
  have hsq (x : ℝ) : Real.sqrt x ^ 2 = max x 0 := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, Real.sq_sqrt hx]
    · simp [max_eq_right hx, Real.sqrt_eq_zero_of_nonpos hx]
  have ha := hsq a
  have hb := hsq b
  have hm : max a 0 - max b 0 ≤ a - b := by
    rcases le_total 0 b with hb | hb
    · rw [max_eq_left (hb.trans hba), max_eq_left hb]
    · rw [max_eq_right hb, sub_zero]
      exact max_le (by linarith) (sub_nonneg.mpr hba)
  apply Real.le_sqrt_of_sq_le
  have hm' := mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg b)
  nlinarith

theorem jet_eval {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (hx : UniqueDiffWithinAt ℝ s x)
    (v : Fin 1 → ℝ) :
    iteratedFDerivWithin ℝ 1 f s x v = derivWithin f s x * v 0 := by
  rw [iteratedFDerivWithin_one_apply hx]
  simpa [derivWithin, mul_comm] using
    (map_smul (fderivWithin ℝ f s x) (v 0) (1 : ℝ))

theorem cusp_holder {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    TopDerivativeBound 1 (1 / 2) s cusp (3 / 2) := by
  intro x hx y hy
  rw [← Real.sqrt_eq_rpow]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [sub_apply, jet_eval (hs x hx), jet_eval (hs y hy),
    (hasDerivAt_cusp x).hasDerivWithinAt.derivWithin (hs x hx),
    (hasDerivAt_cusp y).hasDerivWithinAt.derivWithin (hs y hy)]
  simp only [Fin.prod_univ_one, Real.norm_eq_abs]
  rw [show slope x * v 0 - slope y * v 0 =
      (3 / 2 : ℝ) * (Real.sqrt x - Real.sqrt y) * v 0 by unfold slope; ring,
    abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.dist_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_holder x y) (by norm_num)) (abs_nonneg _)

theorem locallyHolder_id (s : Set ℝ) (hs : IsOpen s) :
    LocallyHolderSmooth 2 (1 / 2) s id := by
  refine ⟨contDiff_id.contDiffOn, fun x _ => ⟨univ, isOpen_univ, trivial, 0, le_rfl, ?_⟩⟩
  intro y hy z hz
  have hz' (w : ℝ) (hw : w ∈ s) : iteratedFDerivWithin ℝ 2 id s w = 0 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn contDiff_id.contDiffAt hw]
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedFDeriv_succ_eq_comp_right]
    simp [fderiv_id, iteratedFDeriv_const_of_ne]
  simp [hz' y hy.1, hz' z hz.1]

theorem smooth_interval : RegularDomain 2 (1 / 2) (Ioo (-1 : ℝ) 1) := by
  refine ⟨isOpen_Ioo, isConnected_Ioo (by norm_num), ?_⟩
  rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]
  intro x hx
  have hx' : x = -1 ∨ x = 1 := by simpa using hx
  rcases hx' with rfl | rfl
  · let U := Iio (1 : ℝ)
    let e := OpenPartialHomeomorph.ofSet U isOpen_Iio
    let ℓ := -(ContinuousLinearMap.id ℝ ℝ)
    refine ⟨e, ℓ, by norm_num [e, U], ?_, locallyHolder_id U isOpen_Iio,
      locallyHolder_id U isOpen_Iio, ?_⟩
    · intro h
      have h1 := DFunLike.congr_fun h 1
      norm_num [ℓ] at h1
    · intro y hy
      change y < 1 at hy
      change (-1 < y ∧ y < 1) ↔ -y < -(-1)
      constructor <;> intro h
      · linarith [h.1]
      · exact ⟨by linarith, hy⟩
  · let U := Ioi (-1 : ℝ)
    let e := OpenPartialHomeomorph.ofSet U isOpen_Ioi
    let ℓ := ContinuousLinearMap.id ℝ ℝ
    refine ⟨e, ℓ, by norm_num [e, U], ?_, locallyHolder_id U isOpen_Ioi,
      locallyHolder_id U isOpen_Ioi, ?_⟩
    · intro h
      have h1 := DFunLike.congr_fun h 1
      norm_num [ℓ] at h1
    · intro y hy
      change -1 < y at hy
      change (-1 < y ∧ y < 1) ↔ y < 1
      exact ⟨And.right, fun h => ⟨hy, h⟩⟩

theorem cusp_space : BoundaryZeroHolder 1 (1 / 2) (Ioo (-1 : ℝ) 1) cusp := by
  unfold BoundaryZeroHolder
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1),
    frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]
  have hs := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)
  refine ⟨cusp_contDiff.contDiffOn, ?_, ⟨3 / 2, by norm_num, cusp_holder hs⟩, ?_⟩
  · have h (j : ℕ) (hj : j ≤ 1) :
        ∃ C, ∀ x ∈ Icc (-1 : ℝ) 1, ‖iteratedFDerivWithin ℝ j cusp (Icc (-1) 1) x‖ ≤ C :=
      isCompact_Icc.exists_bound_of_continuousOn
        (cusp_contDiff.contDiffOn.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hs)
    obtain ⟨C₀, h₀⟩ := h 0 (by decide)
    obtain ⟨C₁, h₁⟩ := h 1 le_rfl
    refine ⟨max 0 (max C₀ C₁), le_max_left _ _, ?_⟩
    intro j hj x hx
    interval_cases j
    · exact (h₀ x hx).trans (le_max_of_le_right (le_max_left _ _))
    · exact (h₁ x hx).trans (le_max_of_le_right (le_max_right _ _))
  · intro x hx
    have hx' : x = -1 ∨ x = 1 := by simpa using hx
    rcases hx' with rfl | rfl
    · simp [cusp, Pi.sub_apply, pow_neg_zero (by norm_num : (-1 : ℝ) < 0)]
    · norm_num [cusp, Pi.sub_apply]

theorem no_close (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Icc (-1) 1)) :
    ¬ HolderClose 1 (1 / 2) (Icc (-1) 1) cusp g (1 / 2) := by
  intro hc
  let s := Icc (-1 : ℝ) 1
  let dg := derivWithin g s
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by norm_num)
  have h0 : (0 : ℝ) ∈ s := by norm_num [s]
  have hs0 : s ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hdiff : DifferentiableAt ℝ dg 0 :=
    ((hg.derivWithin hs (m := 1) (by norm_num)).differentiableOn (by norm_num)
      0 h0).differentiableAt hs0
  have hv := hdiff.hasDerivAt.isLittleO
  have he := hv.def (by norm_num : (0 : ℝ) < 1)
  rw [Metric.eventually_nhds_iff] at he
  obtain ⟨ρ, hρ, hnear⟩ := he
  let A := |deriv dg 0| + 1
  let t := min (min (ρ / 2) (1 / 2)) (1 / (2 * A))
  have hA : 0 < A := by dsimp [A]; positivity
  have ht : 0 < t := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have ht1 : t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have htρ : t ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have htA : A * t ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * A by positivity)).mp (min_le_right
      (min (ρ / 2) (1 / 2)) (1 / (2 * A)))
    linarith
  have hts : t ^ 2 ∈ s := by
    constructor <;> nlinarith
  have htv : dist (t ^ 2) 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg t)]
    nlinarith
  have hsmall := hnear htv
  simp only [sub_zero, one_mul, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at hsmall
  have hdg : |dg (t ^ 2) - dg 0| ≤ A * t ^ 2 := by
    calc
      _ = |(dg (t ^ 2) - dg 0 - t ^ 2 * deriv dg 0) + t ^ 2 * deriv dg 0| := by ring_nf
      _ ≤ |dg (t ^ 2) - dg 0 - t ^ 2 * deriv dg 0| + |t ^ 2 * deriv dg 0| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg (sq_nonneg t)]; dsimp [A]; linarith
  let m : Fin 1 → ℝ := fun _ => 1
  have hb := ContinuousMultilinearMap.le_of_opNorm_le (hc.2 (t ^ 2) hts 0 h0) m
  have eval_one (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      iteratedFDerivWithin ℝ 1 f (Icc (-1) 1) x m = derivWithin f (Icc (-1) 1) x := by
    rw [jet_eval (hs x hx), show m 0 = 1 from rfl, mul_one]
  simp only [sub_apply] at hb
  rw [eval_one cusp _ hts, eval_one g _ hts, eval_one cusp _ h0, eval_one g _ h0,
    (hasDerivAt_cusp (t ^ 2)).hasDerivWithinAt.derivWithin (hs _ hts),
    (hasDerivAt_cusp 0).hasDerivWithinAt.derivWithin (hs _ h0)] at hb
  simp only [m, Fin.prod_univ_one, norm_one, mul_one, Real.norm_eq_abs,
    Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg t), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, abs_of_pos ht] at hb
  change |slope (t ^ 2) - dg (t ^ 2) - (slope 0 - dg 0)| ≤ (1 / 2 : ℝ) * t at hb
  simp only [slope, Real.sqrt_zero, mul_zero, zero_sub, Real.sqrt_sq_eq_abs, abs_of_pos ht] at hb
  have hb' := le_of_abs_le hb
  have hdg' := le_of_abs_le hdg
  nlinarith [mul_le_mul_of_nonneg_right htA ht.le]

end C3HolderDensity

open Set C3HolderDensity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304943.main) := by
  intro h
  obtain ⟨g, hg, hc⟩ := h ℝ 1 (1 / 2) (Ioo (-1) 1) (by norm_num) (by norm_num)
    smooth_interval cusp cusp_space (1 / 2) (by norm_num)
  have hg₂ := hg.1
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hg₂ hc
  exact no_close g hg₂ hc
