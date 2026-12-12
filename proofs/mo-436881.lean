import OMAStatements.S_mo_436881

open Set Filter
open scoped Topology
noncomputable section
namespace OMA.S_mo_436881

private def cut (g : ℝ → ℝ) (x : ℝ) := if x ≤ 0 then 0 else g x

private lemma glue {g d : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (d x) x)
    (h : g 0 = 0) (k : d 0 = 0) (x : ℝ) :
    HasDerivAt (cut g) (cut d x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [show cut d x = 0 by simp [cut, hx.le]]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy using if_pos (le_of_lt hy)
  · subst x
    simp only [cut, le_refl, if_true]
    rw [← hasDerivWithinAt_univ, ← (show Iic (0 : ℝ) ∪ Ici 0 = univ from Iic_union_Ici)]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr
      · intro y hy
        exact if_pos hy
      · simp [cut]
    · have hg0 := hg 0
      rw [k] at hg0
      apply hg0.hasDerivWithinAt.congr
      · intro y hy
        rcases eq_or_lt_of_le (show 0 ≤ y from hy) with rfl | hp
        · simp [cut, h]
        · simp [cut, hp.not_ge]
      · simp [cut, h]
  · rw [show cut d x = d x by simp [cut, hx.not_ge]]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy using if_neg (not_le_of_gt hy)

private def g (x : ℝ) := x^4 - 2*x^3
private def d (x : ℝ) := 4*x^3 - 6*x^2
private def e (x : ℝ) := 12*x^2 - 12*x

private lemma dg (x : ℝ) : HasDerivAt (cut g) (cut d x) x := by
  refine glue (fun z => ?_) (by norm_num [g]) (by norm_num [d]) x
  have h := hasDerivAt_id' z
  exact ((h.pow 4).sub ((h.pow 3).const_mul 2)).congr_deriv (by unfold d; ring)

private lemma dd (x : ℝ) : HasDerivAt (cut d) (cut e x) x := by
  refine glue (fun z => ?_) (by norm_num [d]) (by norm_num [e]) x
  have h := hasDerivAt_id' z
  exact (((h.pow 3).const_mul 4).sub ((h.pow 2).const_mul 6)).congr_deriv (by unfold e; ring)

private def f (x : ℝ) := 1 + cut g (x-1) + cut g (-x-1)
private def v (x : ℝ) := cut d (x-1) - cut d (-x-1)
private def w (x : ℝ) := cut e (x-1) + cut e (-x-1)

private lemma df (x : ℝ) : HasDerivAt f (v x) x := by
  have h := hasDerivAt_id' x
  exact ((((dg (x-1)).comp x (h.sub_const 1)).const_add 1).add
    ((dg (-x-1)).comp x (h.neg.sub_const 1))).congr_deriv (g' := v x) (by unfold v; ring)

private lemma dv (x : ℝ) : HasDerivAt v (w x) x := by
  have h := hasDerivAt_id' x
  exact (((dd (x-1)).comp x (h.sub_const 1)).sub
    ((dd (-x-1)).comp x (h.neg.sub_const 1))).congr_deriv (g' := w x) (by unfold w; ring)

private def s (x : ℝ) := min 1 (max 0 (|x|-1))
private def den (z : ℝ) := 1 + z + z^2 * (1-z)
private def q (x : ℝ) := -12*s x / den (s x)

private lemma pos (x : ℝ) : den (s x) ≠ 0 := by
  have h : 0 ≤ s x := le_min zero_le_one (le_max_left _ _)
  have k : 0 ≤ 1 - s x := sub_nonneg.mpr (min_le_left _ _)
  unfold den
  positivity

private lemma cq : Continuous q := by
  unfold q
  exact Continuous.div (by unfold s; fun_prop) (by unfold den s; fun_prop) pos

private lemma ode (x : ℝ) (hx : x ∈ Ioo (-2) 2) : w x = q x * f x := by
  obtain ⟨hl,hr⟩ := hx
  unfold q
  rw [div_mul_eq_mul_div, eq_div_iff (pos x)]
  have hm : s x = max 0 (|x|-1) := min_eq_right (max_le zero_le_one
    (by have := abs_lt.mpr (show -2 < x ∧ x < 2 from ⟨hl,hr⟩); linarith))
  rw [hm]
  rcases le_total 0 x with hp | hp
  · rw [abs_of_nonneg hp]
    by_cases h : x-1 ≤ 0
    · simp [w, f, cut, h, show -x-1 ≤ 0 by linarith]
    · simp [w, f, cut, h, show -x-1 ≤ 0 by linarith, max_eq_right (le_of_not_ge h), e, g, den]
      ring
  · rw [abs_of_nonpos hp]
    by_cases h : -x-1 ≤ 0
    · simp [w, f, cut, h, show x-1 ≤ 0 by linarith]
    · simp [w, f, cut, h, show x-1 ≤ 0 by linarith, max_eq_right (le_of_not_ge h), e, g, den]
      ring


private def u (x y t : ℝ) := f x * f y * Real.exp (-t)

private lemma ux (x y t : ℝ) : HasDerivAt (fun z => u z y t)
    (v x * f y * Real.exp (-t)) x :=
  ((df x).mul_const _).mul_const _

private lemma uy (x y t : ℝ) : HasDerivAt (fun z => u x z t)
    (f x * v y * Real.exp (-t)) y :=
  ((df y).const_mul _).mul_const _

private lemma ex : dx u = fun x y t => v x * f y * Real.exp (-t) :=
  funext fun x => funext fun y => funext fun t => (ux x y t).deriv

private lemma ey : dy u = fun x y t => f x * v y * Real.exp (-t) :=
  funext fun x => funext fun y => funext fun t => (uy x y t).deriv

private lemma flat (x : ℝ) (h : x ∈ Ioo (-1) 1) : f x = 1 ∧ v x = 0 := by
  obtain ⟨hl,hr⟩ := h
  simp [f, v, cut, show x-1 ≤ 0 by linarith, show -x-1 ≤ 0 by linarith]

end OMA.S_mo_436881

open OMA.S_mo_436881

theorem OMA.solution : type_of% @OMA.S_mo_436881.main := by
  refine ⟨fun z => 1 + q z.1 + q z.2, u, fun x y => f x * f y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.add (cq.comp continuous_fst)).add (cq.comp continuous_snd)
  · have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
    unfold u
    fun_prop
  · intro x y t hx hy _
    have ht : HasDerivAt (u x y) (f x * f y * (Real.exp (-t) * (-1))) t :=
      (hasDerivAt_id' t).neg.exp.const_mul _
    have hxx : HasDerivAt (fun z => dx u z y t) (w x * f y * Real.exp (-t)) x := by
      rw [ex]
      exact ((dv x).mul_const _).mul_const _
    have hyy : HasDerivAt (fun z => dy u x z t) (f x * w y * Real.exp (-t)) y := by
      rw [ey]
      exact ((dv y).const_mul _).mul_const _
    refine ⟨ht.differentiableAt, (ux x y t).differentiableAt, (uy x y t).differentiableAt,
      hxx.differentiableAt, hyy.differentiableAt, ?_⟩
    rw [ht.deriv, show dx (dx u) x y t = _ from hxx.deriv,
      show dy (dy u) x y t = _ from hyy.deriv, ode x hx, ode y hy]
    unfold u
    ring
  · intro x y
    simp [u]
  · intro x y t _ _ _ hb
    have hl : f (-2) = 0 := by norm_num [f, cut, g]
    have hr : f 2 = 0 := by norm_num [f, cut, g]
    rcases hb with rfl | rfl | rfl | rfl <;> simp [u, hl, hr]
  · intro x y t hx hy _ a b _
    simp [ex, ey, (flat x hx).2, (flat y hy).2]
  · intro x y hx hy
    simp [(flat x hx).1, (flat y hy).1]
