import OMAStatements.S_mo_369180
import Mathlib

/-!
Disproof: `T f = f ∘ f` is not Fréchet differentiable at the `C^1` function `f = 0`.
If `L` were a derivative at `0`, then (as `T 0 = 0` and `L h + L (-h) = 0`) we would get
`‖T h + T (-h)‖ = o(‖h‖)`. For the test function `h = ε (φ₁ - φ₂)`, with bumps `φ₁` at `0` and
`φ₂` at `ε`, we have `‖h‖ ≤ ε`, `h 0 = ε`, `h ε = -ε`, `h (-ε) = 0`, so
`(T h + T (-h)) 0 = h ε - h (-ε) = -ε`, which is not `o(ε)`.
-/

open OMA.S_mo_369180

lemma T_apply' (f : ZeroAtInftyContinuousMap ℝ ℝ) (x : ℝ) : T f x = f (f x) := rfl

noncomputable def bA (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε / 4, ε / 2, by positivity, by linarith⟩

noncomputable def bB (ε : ℝ) (hε : 0 < ε) : ContDiffBump (ε : ℝ) :=
  ⟨ε / 4, ε / 2, by positivity, by linarith⟩

noncomputable def tst (ε : ℝ) (hε : 0 < ε) : ZeroAtInftyContinuousMap ℝ ℝ where
  toFun y := ε * (bA ε hε y - bB ε hε y)
  continuous_toFun := by
    have h1 := (bA ε hε).continuous
    have h2 := (bB ε hε).continuous
    fun_prop
  zero_at_infty' := by
    have h : HasCompactSupport (fun y => ε * (bA ε hε y - bB ε hε y)) :=
      ((bA ε hε).hasCompactSupport.sub (bB ε hε).hasCompactSupport).mul_left
    exact h.is_zero_at_infty

lemma tst_apply (ε : ℝ) (hε : 0 < ε) (y : ℝ) :
    tst ε hε y = ε * (bA ε hε y - bB ε hε y) := rfl

lemma tst_zero (ε : ℝ) (hε : 0 < ε) : tst ε hε 0 = ε := by
  rw [tst_apply]
  have h1 : bA ε hε 0 = 1 := (bA ε hε).one_of_mem_closedBall (by
    simp [bA]; positivity)
  have h2 : bB ε hε 0 = 0 := (bB ε hε).zero_of_le_dist (by
    simp [bB, Real.dist_eq, abs_of_pos hε]; linarith)
  rw [h1, h2]; ring

lemma tst_eps (ε : ℝ) (hε : 0 < ε) : tst ε hε ε = -ε := by
  rw [tst_apply]
  have h1 : bA ε hε ε = 0 := (bA ε hε).zero_of_le_dist (by
    simp [bA, abs_of_pos hε]; linarith)
  have h2 : bB ε hε ε = 1 := (bB ε hε).one_of_mem_closedBall (by
    simp [bB]; positivity)
  rw [h1, h2]; ring

lemma tst_neg_eps (ε : ℝ) (hε : 0 < ε) : tst ε hε (-ε) = 0 := by
  rw [tst_apply]
  have h1 : bA ε hε (-ε) = 0 := (bA ε hε).zero_of_le_dist (by
    simp [bA, abs_of_pos hε]; linarith)
  have h2 : bB ε hε (-ε) = 0 := (bB ε hε).zero_of_le_dist (by
    simp only [bB, Real.dist_eq]
    rw [show -ε - ε = -(2 * ε) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith)
  rw [h1, h2]; ring

lemma tst_norm (ε : ℝ) (hε : 0 < ε) : ‖tst ε hε‖ ≤ ε := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le hε.le]
  intro y
  change ‖tst ε hε y‖ ≤ ε
  rw [tst_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
  have a0 := (bA ε hε).nonneg (x := y)
  have a1 := (bA ε hε).le_one (x := y)
  have b0 := (bB ε hε).nonneg (x := y)
  have b1 := (bB ε hε).le_one (x := y)
  have : |bA ε hε y - bB ε hε y| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith

theorem T_not_diff : ¬ DifferentiableAt ℝ T 0 := by
  rintro ⟨L, hL⟩
  have hT0 : T 0 = 0 := by
    ext x
    simp [T_apply']
  have hc := hL.isLittleO.def (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [Metric.eventually_nhds_iff] at hc
  obtain ⟨δ, hδ, hball⟩ := hc
  have hε : 0 < δ / 2 := by positivity
  set ε := δ / 2 with hεdef
  set h := tst ε hε with hhdef
  have hn : ‖h‖ ≤ ε := tst_norm ε hε
  have h1 := hball (y := h) (by rw [dist_zero_right]; linarith)
  have h2 := hball (y := -h) (by rw [dist_zero_right, norm_neg]; linarith)
  simp only [hT0, sub_zero, map_neg, norm_neg] at h1 h2
  have key : ‖T h + T (-h)‖ ≤ 1 / 2 * ε := by
    calc ‖T h + T (-h)‖ = ‖(T h - L h) + (T (-h) - -L h)‖ := by congr 1; abel
    _ ≤ ‖T h - L h‖ + ‖T (-h) - -L h‖ := norm_add_le _ _
    _ ≤ 1 / 4 * ‖h‖ + 1 / 4 * ‖h‖ := add_le_add h1 h2
    _ ≤ 1 / 2 * ε := by linarith
  have pt : (T h + T (-h)) 0 = -ε := by
    rw [BoundedContinuousFunction.add_apply, T_apply', T_apply']
    simp only [ZeroAtInftyContinuousMap.neg_apply]
    rw [hhdef, tst_zero, tst_eps, tst_neg_eps]
    ring
  have hle := BoundedContinuousFunction.norm_coe_le_norm (T h + T (-h)) 0
  rw [pt, norm_neg, Real.norm_of_nonneg hε.le] at hle
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369180.main) := by
  intro H
  apply T_not_diff
  apply H 0
  rw [ZeroAtInftyContinuousMap.coe_zero]
  exact contDiff_const
