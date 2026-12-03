import OMAStatements.S_mo_277481
import Mathlib

namespace OMA.MO277481
open OMA.S_mo_277481 MvPolynomial

/-- Loud's isochronous quadratic center `x' = x² - y`, `y' = x + x y`. -/
noncomputable def P1 : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 - X 1
noncomputable def Q1 : MvPolynomial (Fin 2) ℝ := X 0 + X 0 * X 1

lemma evP1 (p : ℝ × ℝ) : ev P1 p = p.1 ^ 2 - p.2 := by
  simp [ev, P1]

lemma evQ1 (p : ℝ × ℝ) : ev Q1 p = p.1 * (1 + p.2) := by
  simp [ev, Q1]; ring

lemma degP1 : P1.totalDegree = 2 := by
  apply le_antisymm
  · unfold P1
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp [totalDegree_X_pow]
    · simp [totalDegree_X]
  · have : (Finsupp.single (0 : Fin 2) 2) ∈ P1.support := by
      rw [mem_support_iff]
      simp [P1, coeff_X, coeff_X_pow, Finsupp.single_eq_single_iff]
    have h := le_totalDegree this
    have e : ((Finsupp.single (0 : Fin 2) 2).sum fun _ e => e) = 2 := by simp
    rw [e] at h; exact h

lemma degQ1 : Q1.totalDegree = 2 := by
  apply le_antisymm
  · unfold Q1
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [totalDegree_X]
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  · have : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ∈ Q1.support := by
      rw [mem_support_iff]; simp [Q1, coeff_X, coeff_X_mul']
    have h := le_totalDegree this
    have e : ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum fun _ e => e) = 2 := by
      rw [Finsupp.sum_add_index'] <;> simp
    rw [e] at h; exact h

/-! ### The center: explicit linearization `u = x/(1+y)`, `v = -y/(1+y)` -/

noncomputable def uu (u0 v0 t : ℝ) : ℝ := u0 * Real.cos t + v0 * Real.sin t
noncomputable def vv (u0 v0 t : ℝ) : ℝ := v0 * Real.cos t - u0 * Real.sin t

lemma hasDerivAt_uu (u0 v0 t : ℝ) : HasDerivAt (uu u0 v0) (vv u0 v0 t) t := by
  have key : HasDerivAt (fun y => u0 * Real.cos y + v0 * Real.sin y)
      (u0 * (-Real.sin t) + v0 * Real.cos t) t :=
    ((Real.hasDerivAt_cos t).const_mul u0).add ((Real.hasDerivAt_sin t).const_mul v0)
  show HasDerivAt (fun y => u0 * Real.cos y + v0 * Real.sin y) _ t
  convert key using 1
  simp only [vv]; ring

lemma hasDerivAt_vv (u0 v0 t : ℝ) : HasDerivAt (vv u0 v0) (-uu u0 v0 t) t := by
  have key : HasDerivAt (fun y => v0 * Real.cos y - u0 * Real.sin y)
      (v0 * (-Real.sin t) - u0 * Real.cos t) t :=
    ((Real.hasDerivAt_cos t).const_mul v0).sub ((Real.hasDerivAt_sin t).const_mul u0)
  show HasDerivAt (fun y => v0 * Real.cos y - u0 * Real.sin y) _ t
  convert key using 1
  simp only [uu]; ring

lemma uu_vv_sq (u0 v0 t : ℝ) : uu u0 v0 t ^ 2 + vv u0 v0 t ^ 2 = u0 ^ 2 + v0 ^ 2 := by
  have := Real.sin_sq_add_cos_sq t
  unfold uu vv
  linear_combination (u0 ^ 2 + v0 ^ 2) * this

lemma one_add_vv_pos (u0 v0 t : ℝ) (h : u0 ^ 2 + v0 ^ 2 < 1) : 0 < 1 + vv u0 v0 t := by
  have e := uu_vv_sq u0 v0 t
  nlinarith [sq_nonneg (uu u0 v0 t), sq_nonneg (vv u0 v0 t + 1)]

noncomputable def gam1 (u0 v0 : ℝ) (t : ℝ) : ℝ × ℝ :=
  (uu u0 v0 t / (1 + vv u0 v0 t), -vv u0 v0 t / (1 + vv u0 v0 t))

lemma traj1 (u0 v0 : ℝ) (h : u0 ^ 2 + v0 ^ 2 < 1) : IsTrajectory P1 Q1 (gam1 u0 v0) := by
  intro t
  have hne : 1 + vv u0 v0 t ≠ 0 := (one_add_vv_pos u0 v0 t h).ne'
  have hu := hasDerivAt_uu u0 v0 t
  have hv := hasDerivAt_vv u0 v0 t
  have hden := (hasDerivAt_const t (1:ℝ)).add hv
  have hx := hu.div hden hne
  have hy := hv.neg.div hden hne
  have hx' : HasDerivAt (fun s => (gam1 u0 v0 s).1) (ev P1 (gam1 u0 v0 t)) t := by
    refine (hx.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => rfl)).congr_deriv ?_
    rw [evP1]; simp only [gam1]
    simp only [Pi.add_apply, Pi.neg_apply]
    beta_reduce
    generalize uu u0 v0 t = a at hne ⊢
    generalize vv u0 v0 t = b at hne ⊢
    field_simp
    ring
  have hy' : HasDerivAt (fun s => (gam1 u0 v0 s).2) (ev Q1 (gam1 u0 v0 t)) t := by
    refine (hy.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => rfl)).congr_deriv ?_
    rw [evQ1]; simp only [gam1]
    simp only [Pi.add_apply, Pi.neg_apply]
    beta_reduce
    generalize uu u0 v0 t = a at hne ⊢
    generalize vv u0 v0 t = b at hne ⊢
    field_simp
    ring
  exact hx'.prodMk hy'

lemma gam1_periodic (u0 v0 t : ℝ) : gam1 u0 v0 (t + 2 * Real.pi) = gam1 u0 v0 t := by
  simp only [gam1, uu, vv, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma isCenter1 : IsCenter P1 Q1 := by
  refine ⟨1 / 4, by norm_num, fun p hp hlt => ⟨?_, ?_⟩⟩ <;> obtain ⟨x0, y0⟩ := p <;>
    simp only at hlt
  · have hy1 : -1 / 4 < y0 := by nlinarith [sq_nonneg x0, sq_nonneg (y0 + 1 / 4)]
    intro h
    rw [evP1, evQ1, Prod.mk_eq_zero] at h
    obtain ⟨h1, h2⟩ := h
    simp only at h1 h2
    have hne : 1 + y0 ≠ 0 := by linarith
    have hx0 : x0 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h hne
    have hy0 : y0 = 0 := by rw [hx0] at h1; linarith
    exact hp (by simp [hx0, hy0])
  · have hy1 : -1 / 4 < y0 := by nlinarith [sq_nonneg x0, sq_nonneg (y0 + 1 / 4)]
    have hpos : 0 < 1 + y0 := by linarith
    have hsmall : (x0 / (1 + y0)) ^ 2 + (-y0 / (1 + y0)) ^ 2 < 1 := by
      rw [div_pow, div_pow, ← add_div, div_lt_one (by positivity)]
      nlinarith [sq_nonneg x0, sq_nonneg (y0 + 1 / 4)]
    refine ⟨gam1 (x0 / (1 + y0)) (-y0 / (1 + y0)), 2 * Real.pi, by positivity, ?_,
      gam1_periodic _ _, traj1 _ _ hsmall⟩
    simp only [gam1, uu, vv, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, sub_zero]
    have hne : 1 + y0 ≠ 0 := hpos.ne'
    have h2 : 1 + -y0 / (1 + y0) ≠ 0 := by
      rw [show 1 + -y0 / (1 + y0) = 1 / (1 + y0) by field_simp; ring]; positivity
    ext
    · simp only; field_simp; ring
    · simp only; field_simp; ring

/-! ### Curvature of the metric attached to Loud's center at `(1, 0)` -/

lemma deriv_eq_of (f g : ℝ → ℝ) (x d e : ℝ) (h : HasDerivAt g d x) (hfg : ∀ u, f u = g u)
    (hde : d = e) : deriv f x = e := by
  have : f = g := funext hfg
  subst this; rw [h.deriv, hde]

lemma evx (f g : ℝ → ℝ) (h : ∀ t, 0 < t → f t = g t) : f =ᶠ[nhds 1] g := by
  filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  exact h t ht

lemma met_closed1 (x y : ℝ) (h2 : x ^ 2 + y ^ 2 ≠ 0) :
    metE P1 Q1 (x, y) = x ^ 2 * (1 + y) ^ 2 + y ^ 2 / (x ^ 2 + y ^ 2) ^ 2 ∧
    metF P1 Q1 (x, y) = x * (1 + y) * (y - x ^ 2) - x * y / (x ^ 2 + y ^ 2) ^ 2 ∧
    metG P1 Q1 (x, y) = (y - x ^ 2) ^ 2 + x ^ 2 / (x ^ 2 + y ^ 2) ^ 2 := by
  have hpsi : psiV P1 Q1 (x, y) = -1 := by
    unfold psiV; rw [evP1, evQ1]; simp only
    rw [div_eq_iff h2]; ring
  have ha : fa P1 Q1 (x, y) = y - x ^ 2 := by
    unfold fa; rw [hpsi, evP1]; simp only; ring
  have hc : fc P1 Q1 (x, y) = -(x * (1 + y)) := by
    unfold fc; rw [hpsi, evQ1]; simp only; ring
  have hdet : fdet P1 Q1 (x, y) = 1 := by
    unfold fdet; rw [ha, hc]; unfold fb fd; simp only
    field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold metE; rw [hdet, hc]; unfold fd; simp only; field_simp; try ring
  · unfold metF; rw [hdet, hc, ha]; unfold fb fd; simp only; field_simp; try ring
  · unfold metG; rw [hdet, ha]; unfold fb; simp only; field_simp; try ring

lemma onx1 (t : ℝ) (ht : 0 < t) :
    metE P1 Q1 (t, 0) = t ^ 2 ∧ metF P1 Q1 (t, 0) = -t ^ 3 ∧
      metG P1 Q1 (t, 0) = t ^ 4 + 1 / t ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := met_closed1 t 0 (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; simp
  · rw [h2]; simp; ring
  · rw [h3]; field_simp; ring

lemma dxE1 : dx (metE P1 Q1) (1, 0) = 2 := by
  unfold dx; simp only
  rw [(evx _ (fun t => t ^ 2) (fun t ht => (onx1 t ht).1)).deriv_eq]
  rw [(hasDerivAt_pow 2 (1:ℝ)).deriv]; norm_num

lemma dxF1 : dx (metF P1 Q1) (1, 0) = -3 := by
  unfold dx; simp only
  rw [(evx _ (fun t => -t ^ 3) (fun t ht => (onx1 t ht).2.1)).deriv_eq]
  refine deriv_eq_of _ _ _ _ _ (hasDerivAt_pow 3 (1:ℝ)).neg (fun u => rfl) ?_
  norm_num

lemma dxG1_t (t : ℝ) (ht : 0 < t) : dx (metG P1 Q1) (t, 0) = 4 * t ^ 3 - 2 / t ^ 3 := by
  unfold dx; simp only
  have hev : (fun s => metG P1 Q1 (s, 0)) =ᶠ[nhds t] (fun s => s ^ 4 + 1 / s ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (onx1 s hs).2.2
  rw [hev.deriv_eq]
  have := (hasDerivAt_pow 4 t).add
    ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_pow 2 t) (by positivity))
  refine deriv_eq_of _ _ _ _ _ this (fun u => rfl) ?_
  simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, show (4:ℕ) - 1 = 3 from rfl, pow_one]
  field_simp; ring

lemma dxG1 : dx (metG P1 Q1) (1, 0) = 2 := by
  rw [dxG1_t 1 (by norm_num)]; norm_num

lemma dxxG1 : dx (dx (metG P1 Q1)) (1, 0) = 18 := by
  unfold dx at *
  simp only
  have := evx (fun t => deriv (fun s => metG P1 Q1 (s, 0)) t) (fun t => 4 * t ^ 3 - 2 / t ^ 3)
    (fun t ht => by have := dxG1_t t ht; unfold dx at this; simpa using this)
  rw [this.deriv_eq]
  have hd := ((hasDerivAt_pow 3 (1:ℝ)).const_mul 4).sub
    ((hasDerivAt_const (1:ℝ) (2:ℝ)).div (hasDerivAt_pow 3 (1:ℝ)) (by norm_num))
  refine deriv_eq_of _ _ _ _ _ hd (fun u => rfl) ?_
  norm_num

noncomputable def ee2 (w : ℝ) : ℝ := w / (1 + w) ^ 2
noncomputable def ee2' (w : ℝ) : ℝ := (1 - w) / (1 + w) ^ 3
noncomputable def gg2 (w : ℝ) : ℝ := 1 / (1 + w) ^ 2

lemma hasDerivAt_ee2 (w : ℝ) (hw : 0 ≤ w) : HasDerivAt ee2 (ee2' w) w := by
  have h1 : 1 + w ≠ 0 := by positivity
  have hB := (hasDerivAt_id' w).div (((hasDerivAt_const w (1:ℝ)).add (hasDerivAt_id' w)).pow 2)
    (pow_ne_zero 2 h1)
  refine (hB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => rfl)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  beta_reduce
  simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
  unfold ee2'
  field_simp
  ring

lemma ony1_E (s : ℝ) : metE P1 Q1 (1, s) = (1 + s) ^ 2 + ee2 (s ^ 2) := by
  rw [(met_closed1 1 s (by positivity)).1]; unfold ee2; ring

lemma ony1_G (s : ℝ) : metG P1 Q1 (1, s) = (s - 1) ^ 2 + gg2 (s ^ 2) := by
  rw [(met_closed1 1 s (by positivity)).2.2]; unfold gg2; ring

lemma dyE1_t (t : ℝ) : dy (metE P1 Q1) (1, t) = 2 * (1 + t) + ee2' (t ^ 2) * (2 * t) := by
  unfold dy; simp only
  have hf : (fun s => metE P1 Q1 (1, s)) = fun s => (1 + s) ^ 2 + ee2 (s ^ 2) := funext ony1_E
  rw [hf]
  have := (((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id' t)).pow 2).add
    ((hasDerivAt_ee2 (t ^ 2) (by positivity)).comp t (hasDerivAt_pow 2 t))
  refine deriv_eq_of _ _ _ _ _ this (fun u => rfl) ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  beta_reduce
  simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
  ring

lemma dyE1 : dy (metE P1 Q1) (1, 0) = 2 := by
  have := dyE1_t 0; simpa using this

lemma dyyE1 : dy (dy (metE P1 Q1)) (1, 0) = 4 := by
  unfold dy; simp only
  have hf : (fun t => deriv (fun s => metE P1 Q1 (1, s)) t) =
      fun t => 2 * (1 + t) + ee2' (t ^ 2) * (2 * t) := by
    funext t; have := dyE1_t t; unfold dy at this; simpa using this
  rw [hf]
  have hd : DifferentiableAt ℝ (fun t : ℝ => ee2' (t ^ 2)) 0 := by
    unfold ee2'; fun_prop (disch := positivity)
  have := (((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id' 0)).const_mul 2).add
    (hd.hasDerivAt.mul ((hasDerivAt_id' (0:ℝ)).const_mul 2))
  refine deriv_eq_of _ _ _ _ _ this (fun u => rfl) ?_
  unfold ee2'; norm_num

lemma dyG1 : dy (metG P1 Q1) (1, 0) = -2 := by
  unfold dy; simp only
  have hf : (fun s => metG P1 Q1 (1, s)) = fun s => (s - 1) ^ 2 + gg2 (s ^ 2) := funext ony1_G
  rw [hf]
  have hd : DifferentiableAt ℝ gg2 0 := by
    unfold gg2; fun_prop (disch := positivity)
  have := (((hasDerivAt_id' (0:ℝ)).sub (hasDerivAt_const (0:ℝ) (1:ℝ))).pow 2).add
    (HasDerivAt.comp_of_eq (0:ℝ) hd.hasDerivAt (hasDerivAt_pow 2 (0:ℝ)) (by norm_num))
  refine deriv_eq_of _ _ _ _ _ this (fun u => rfl) ?_
  norm_num

lemma dyF1_t (t : ℝ) (ht : 0 < t) : dy (metF P1 Q1) (t, 0) = t * (1 - t ^ 2) - 1 / t ^ 3 := by
  unfold dy; simp only
  have hf : (fun s => metF P1 Q1 (t, s)) = fun s => t * (1 + s) * (s - t ^ 2) -
      s * (t / (t ^ 2 + s ^ 2) ^ 2) := by
    funext s
    rw [(met_closed1 t s (by positivity)).2.1]; ring
  rw [hf]
  have hd : DifferentiableAt ℝ (fun s : ℝ => t / (t ^ 2 + s ^ 2) ^ 2) 0 := by
    fun_prop (disch := positivity)
  have := ((((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id' 0)).const_mul t).mul
    ((hasDerivAt_id' (0:ℝ)).sub (hasDerivAt_const (0:ℝ) (t ^ 2)))).sub
    ((hasDerivAt_id' (0:ℝ)).mul hd.hasDerivAt)
  refine deriv_eq_of _ _ _ _ _ this (fun u => rfl) ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  beta_reduce
  field_simp
  ring

lemma dyF1 : dy (metF P1 Q1) (1, 0) = -1 := by
  rw [dyF1_t 1 (by norm_num)]; norm_num

lemma dxyF1 : dx (dy (metF P1 Q1)) (1, 0) = 1 := by
  unfold dx; simp only
  rw [(evx (fun t => dy (metF P1 Q1) (t, 0)) (fun t => t * (1 - t ^ 2) - 1 / t ^ 3)
    (fun t ht => dyF1_t t ht)).deriv_eq]
  have := ((hasDerivAt_id' (1:ℝ)).mul ((hasDerivAt_const (1:ℝ) (1:ℝ)).sub
    (hasDerivAt_pow 2 (1:ℝ)))).sub
    ((hasDerivAt_const (1:ℝ) (1:ℝ)).div (hasDerivAt_pow 3 (1:ℝ)) (by norm_num))
  refine deriv_eq_of _ _ _ _ _ this (fun u => rfl) ?_
  norm_num

lemma vals1 : metE P1 Q1 (1, 0) = 1 ∧ metF P1 Q1 (1, 0) = -1 ∧ metG P1 Q1 (1, 0) = 2 := by
  obtain ⟨h1, h2, h3⟩ := onx1 1 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num

lemma curv1 : gaussCurv (metE P1 Q1) (metF P1 Q1) (metG P1 Q1) (1, 0) = -12 := by
  obtain ⟨h1, h2, h3⟩ := vals1
  unfold gaussCurv
  rw [dxE1, dxF1, dxG1, dxxG1, dyE1, dyF1, dyG1, dyyE1, dxyF1, h1, h2, h3]
  simp [Matrix.det_fin_three]
  norm_num

end OMA.MO277481

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277481.main) := by
  intro h
  have h1 := (h OMA.MO277481.P1 OMA.MO277481.Q1 OMA.MO277481.degP1 OMA.MO277481.degQ1
    (by rw [OMA.MO277481.evP1]; simp) (by rw [OMA.MO277481.evQ1]; simp)).mp
    OMA.MO277481.isCenter1 (1, 0) (by rw [OMA.MO277481.evP1, OMA.MO277481.evQ1]; norm_num)
  rw [OMA.MO277481.curv1] at h1
  norm_num at h1
