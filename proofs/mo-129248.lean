import OMAStatements.S_mo_129248
import Mathlib

namespace OMA.P129248

open MeasureTheory

/-- A smooth bump supported in `(1/2, 3/2)`, equal to one near `1`. -/
noncomputable def bump : ContDiffBump (1 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

lemma bump_zero {s : ℝ} (h : 1/2 ≤ |s - 1|) : bump s = 0 :=
  ContDiffBump.zero_of_le_dist _ (by simpa [Real.dist_eq, bump] using h)

lemma bump_hcs : HasCompactSupport (bump : ℝ → ℝ) := bump.hasCompactSupport

noncomputable def W : SchwartzMap ℝ ℝ :=
  bump_hcs.toSchwartzMap (bump.contDiff)

lemma W_apply (s : ℝ) : W s = bump s := rfl

lemma W_nonneg (s : ℝ) : 0 ≤ W s := bump.nonneg

lemma W_pos {s : ℝ} (h : 1/2 < s) (h' : s < 3/2) : 0 < W s := by
  apply bump.pos_of_mem_ball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hr : bump.rOut = 1/2 := rfl
  rw [hr]
  constructor <;> linarith

lemma cs {n : ℕ} (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin (n + 1)) => W (‖x‖ ^ 2 / 2) * g x) := by
  apply HasCompactSupport.mul_right
  apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2)
  intro x hx
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [W_apply]
  apply bump_zero
  have h2 : 4 < ‖x‖ ^ 2 := by nlinarith
  rw [abs_of_nonneg (by linarith)]
  linarith

lemma cont {n : ℕ} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) => W (‖x‖ ^ 2 / 2) * g x) := by
  have : Continuous (W : ℝ → ℝ) := W.continuous
  fun_prop

lemma intg {n : ℕ} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) => W (‖x‖ ^ 2 / 2) * g x) :=
  (cont hg).integrable_of_hasCompactSupport (cs g)

lemma pos_int {n : ℕ} (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hg : Continuous g)
    (hnn : ∀ x, 0 ≤ g x) (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : 0 < W (‖x‖ ^ 2 / 2))
    (hgx : g x ≠ 0) :
    0 < ∫ y : EuclideanSpace ℝ (Fin (n + 1)), W (‖y‖ ^ 2 / 2) * g y := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x)
    (cont hg) (cs g)
  · intro y; exact mul_nonneg (W_nonneg _) (hnn y)
  · exact (mul_pos hx (lt_of_le_of_ne (hnn x) (Ne.symm hgx))).ne'

lemma exists_sin (t : ℝ) (ht : 0 < t) :
    ∃ a : ℝ, 1 < a ^ 2 ∧ a ^ 2 < 3 ∧ Real.sin (t * a) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have h1 := hcon (6/5) (by norm_num) (by norm_num)
  have h2 := hcon (Real.sqrt 2) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  obtain ⟨p, hp⟩ := Real.sin_eq_zero_iff.1 h1
  obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.1 h2
  have hpi := Real.pi_pos
  have hp0 : (p : ℝ) ≠ 0 := by
    intro h; rw [h] at hp; nlinarith
  apply irrational_sqrt_two
  refine ⟨(6 * q) / (5 * p), ?_⟩
  push_cast
  have ht' : t = 5 * p * Real.pi / 6 := by linarith
  rw [ht'] at hq
  have h6 : (6 * q : ℝ) = 5 * p * Real.sqrt 2 := by
    apply mul_right_cancel₀ hpi.ne'
    linear_combination 6 * hq
  rw [div_eq_iff (mul_ne_zero (by norm_num) hp0)]
  linarith

lemma main_ineq (n : ℕ) (t : ℝ) (ht : 0 < t) :
    |∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        (x 0) ^ 2 * W (‖x‖ ^ 2 / 2) * Real.cos (t * x 0)| <
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * W (‖x‖ ^ 2 / 2) := by
  obtain ⟨a, ha1, ha2, hsin⟩ := exists_sin t ht
  set x : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 a with hxdef
  have hx0 : x 0 = a := by simp [hxdef]
  have hxn : ‖x‖ ^ 2 = a ^ 2 := by simp [hxdef]
  have hWx : 0 < W (‖x‖ ^ 2 / 2) := by
    rw [hxn]; exact W_pos (by linarith) (by linarith)
  have hc : Real.cos (t * a) ≠ 1 ∧ Real.cos (t * a) ≠ -1 := by
    have := Real.sin_sq_add_cos_sq (t * a)
    constructor <;> intro h <;> rw [h] at this <;> apply hsin <;> nlinarith
  have ha0 : a ≠ 0 := by intro h; rw [h] at ha1; norm_num at ha1
  have e1 : (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      (y 0) ^ 2 * W (‖y‖ ^ 2 / 2)) = fun y => W (‖y‖ ^ 2 / 2) * ((y 0) ^ 2) := by
    funext y; ring
  have e2 : (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      (y 0) ^ 2 * W (‖y‖ ^ 2 / 2) * Real.cos (t * y 0)) =
      fun y => W (‖y‖ ^ 2 / 2) * ((y 0) ^ 2 * Real.cos (t * y 0)) := by
    funext y; ring
  have c0 : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) => (y 0) ^ 2) := by fun_prop
  have c1 : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      (y 0) ^ 2 * Real.cos (t * y 0)) := by fun_prop
  have c2 : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      (y 0) ^ 2 * (1 - Real.cos (t * y 0))) := by fun_prop
  have c3 : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      (y 0) ^ 2 * (1 + Real.cos (t * y 0))) := by fun_prop
  have p2 := pos_int (n := n) _ c2
    (fun y => mul_nonneg (sq_nonneg _) (by linarith [Real.cos_le_one (t * y 0)])) x hWx
    (by rw [hx0]; exact mul_ne_zero (pow_ne_zero 2 ha0) (sub_ne_zero.2 (Ne.symm hc.1)))
  have p3 := pos_int (n := n) _ c3
    (fun y => mul_nonneg (sq_nonneg _) (by linarith [Real.neg_one_le_cos (t * y 0)])) x hWx
    (by rw [hx0]; exact mul_ne_zero (pow_ne_zero 2 ha0)
          (by intro h; apply hc.2; linarith))
  have i0 := intg (n := n) c0
  have i1 := intg (n := n) c1
  have s2 : ∫ y : EuclideanSpace ℝ (Fin (n + 1)), W (‖y‖ ^ 2 / 2) *
      ((y 0) ^ 2 * (1 - Real.cos (t * y 0))) =
      (∫ y : EuclideanSpace ℝ (Fin (n + 1)), W (‖y‖ ^ 2 / 2) * ((y 0) ^ 2)) -
      ∫ y : EuclideanSpace ℝ (Fin (n + 1)), W (‖y‖ ^ 2 / 2) *
        ((y 0) ^ 2 * Real.cos (t * y 0)) := by
    rw [← integral_sub i0 i1]
    congr 1; funext y; ring
  have s3 : ∫ y : EuclideanSpace ℝ (Fin (n + 1)), W (‖y‖ ^ 2 / 2) *
      ((y 0) ^ 2 * (1 + Real.cos (t * y 0))) =
      (∫ y : EuclideanSpace ℝ (Fin (n + 1)), W (‖y‖ ^ 2 / 2) * ((y 0) ^ 2)) +
      ∫ y : EuclideanSpace ℝ (Fin (n + 1)), W (‖y‖ ^ 2 / 2) *
        ((y 0) ^ 2 * Real.cos (t * y 0)) := by
    rw [← integral_add i0 i1]
    congr 1; funext y; ring
  rw [e1, e2, abs_lt]
  constructor <;> linarith

end OMA.P129248

theorem OMA.solution : type_of% @OMA.S_mo_129248.main := by
  refine ⟨OMA.P129248.W, OMA.P129248.W_nonneg, ?_, ?_⟩
  · intro H
    have hd : Differentiable ℝ (OMA.P129248.W : ℝ → ℝ) := fun x => OMA.P129248.W.differentiableAt
    have h1 : AntitoneOn (OMA.P129248.W : ℝ → ℝ) (Set.Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hd.continuous.continuousOn
        hd.differentiableOn
      intro s hs
      rw [interior_Ioi] at hs
      have := H 1 s hs
      rw [iteratedDeriv_one] at this
      linarith
    have h2 := h1 (show (1/4 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
    have h3 : OMA.P129248.W (1/4) = 0 := OMA.P129248.bump_zero (by norm_num [abs_of_neg])
    have h4 := OMA.P129248.W_pos (s := 1) (by norm_num) (by norm_num)
    linarith
  · intro n t ht
    exact OMA.P129248.main_ineq n t ht
