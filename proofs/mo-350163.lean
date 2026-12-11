import OMAStatements.S_mo_350163
import Mathlib

-- Problem: mo-350163
-- Upstream: https://mathoverflow.net/questions/350163
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_350163

open Set OMA.S_mo_350163

lemma term_bounds (a k : Fin 4 → ℝ) (i : Fin 4) {L U x : ℝ}
    (hL : 0 < L) (hx : x ∈ Icc L U) :
    min (term a k i L) (term a k i U) ≤ term a k i x ∧
      term a k i x ≤ max (term a k i L) (term a k i U) := by
  have hxpos := hL.trans_le hx.1
  let p := k i - 1
  let c := a i * k i
  change min (c * L ^ p) (c * U ^ p) ≤ c * x ^ p ∧
    c * x ^ p ≤ max (c * L ^ p) (c * U ^ p)
  by_cases hp : 0 ≤ p
  · have hl := Real.rpow_le_rpow hL.le hx.1 hp
    have hu := Real.rpow_le_rpow hxpos.le hx.2 hp
    by_cases hc : 0 ≤ c
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hc),
        (mul_le_mul_of_nonneg_left hu hc).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu (le_of_not_ge hc)),
        (mul_le_mul_of_nonpos_left hl (le_of_not_ge hc)).trans (le_max_left _ _)⟩
  · have hl := Real.rpow_le_rpow_of_nonpos hL hx.1 (le_of_not_ge hp)
    have hu := Real.rpow_le_rpow_of_nonpos hxpos hx.2 (le_of_not_ge hp)
    by_cases hc : 0 ≤ c
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonneg_left hu hc),
        (mul_le_mul_of_nonneg_left hl hc).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonpos_left hl (le_of_not_ge hc)),
        (mul_le_mul_of_nonpos_left hu (le_of_not_ge hc)).trans (le_max_right _ _)⟩

lemma value_deriv (a k : Fin 4 → ℝ) (e : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (value a k e) (∑ i, term a k i x) x := by
  have hterm (i : Fin 4) :
      HasDerivAt (fun y : ℝ => a i * y ^ k i) (term a k i x) x := by
    simpa only [term, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := k i) (Or.inl hx.ne')).const_mul (a i)
  exact (HasDerivAt.fun_sum (fun i _ => hterm i)).add_const e

lemma clamp_bound {L U r : ℝ} (hr : r ∈ Icc L U) (t : ℝ) :
    |max L (min U t) - r| ≤ |t - r| := by
  have ht := abs_le.mp (le_refl |t - r|)
  apply abs_le.mpr
  constructor
  · apply le_sub_iff_add_le.mpr
    apply le_max_of_le_right
    exact le_min (by linarith [hr.2, abs_nonneg (t - r)]) (by linarith [ht.1])
  · apply sub_le_iff_le_add.mpr
    apply max_le (by linarith [hr.1, abs_nonneg (t - r)])
    exact (min_le_right U t).trans (by linarith [ht.2])

end OMA.Aux_mo_350163

theorem OMA.solution : type_of% @OMA.S_mo_350163.main := by
  open Set OMA.S_mo_350163 OMA.Aux_mo_350163 in
  intro a k e L U q hL hLU hq hq1 hvL hvU hlo hhi
  have hd (x : ℝ) (hx : x ∈ Icc L U) :=
    value_deriv a k e (hL.trans_le hx.1)
  have hsum (x : ℝ) (hx : x ∈ Icc L U) :
      1 - q ≤ (∑ i, term a k i x) ∧ (∑ i, term a k i x) ≤ 1 + q := by
    constructor
    · exact hlo.trans (Finset.sum_le_sum fun i _ => (term_bounds a k i hL hx).1)
    · exact (Finset.sum_le_sum fun i _ => (term_bounds a k i hL hx).2).trans hhi
  have hc : ContinuousOn (value a k e) (Icc L U) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc hLU hc (show 0 ∈ Icc _ _ from ⟨hvL, hvU⟩)
  have hmono : StrictMonoOn (value a k e) (Icc L U) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc L U) hc
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact (sub_pos.mpr hq1).trans_le (hsum x hx').1
  refine ⟨r, hr, hroot, fun y hy hy0 => hmono.injOn hy hr (hy0.trans hroot.symm), ?_⟩
  let g : ℝ → ℝ := fun x => x - value a k e x
  have hg (x : ℝ) (hx : x ∈ Icc L U) :
      HasDerivAt g (1 - ∑ i, term a k i x) x :=
    (hasDerivAt_id x).sub (hd x hx)
  have hbound (x : ℝ) (hx : x ∈ Icc L U) : ‖deriv g x‖ ≤ q := by
    rw [(hg x hx).deriv, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hsum x hx).1, (hsum x hx).2]
  have hgr : g r = r := by simp [g, hroot]
  have hstep (x : ℝ) (hx : x ∈ Icc L U) :
      |step a k e L U x - r| ≤ q * |x - r| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hg z hz).differentiableAt) hbound (convex_Icc L U) hr hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hgr] at h
    exact (clamp_bound hr (g x)).trans h
  have hmem (x : ℝ) : step a k e L U x ∈ Icc L U :=
    ⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩
  intro x hx n
  induction n with
  | zero =>
      rw [Function.iterate_zero_apply, pow_zero, one_mul]
      exact ⟨hx, le_rfl⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hmem _, (hstep _ ih.1).trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 hq
