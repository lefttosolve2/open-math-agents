import OMAStatements.S_mo_285637
import Mathlib

-- Problem: mo-285637
-- Upstream: https://mathoverflow.net/questions/285637
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_285637

open OMA.S_mo_285637
open scoped ContDiff
open Real

def dot (u v : Vec3) : ℝ := dotProduct u v

theorem dot_exp (u v : Vec3) : dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dot, dotProduct, Fin.sum_univ_three]

theorem dot_comm (u v : Vec3) : dot u v = dot v u := by
  simp only [dot_exp]; ring

theorem dot_add (u v w : Vec3) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot_exp, Pi.add_apply]; ring

theorem dot_smul (c : ℝ) (u v : Vec3) : dot (c • u) v = c * dot u v := by
  simp only [dot_exp, Pi.smul_apply, smul_eq_mul]; ring

theorem dot_add_r (u v w : Vec3) : dot u (v + w) = dot u v + dot u w := by
  rw [dot_comm u, dot_add, dot_comm v u, dot_comm w u]

theorem dot_smul_r (c : ℝ) (u v : Vec3) : dot u (c • v) = c * dot u v := by
  rw [dot_comm u, dot_smul, dot_comm v u]

theorem dot_zero (u : Vec3) : dot u 0 = 0 := by simp [dot_exp]

theorem dot_nonneg (u : Vec3) : 0 ≤ dot u u := by
  rw [dot_exp]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

theorem dot_pos (u : Vec3) (hu : u ≠ 0) : 0 < dot u u := by
  by_contra! h
  have h0 : u 0 = 0 := by rw [dot_exp] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h1 : u 1 = 0 := by rw [dot_exp] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h2 : u 2 = 0 := by rw [dot_exp] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  apply hu
  funext i
  fin_cases i <;> assumption

noncomputable def X (t f : ℝ) : Vec3 :=
  ![sin t * cos f, sin t * sin f, cos t]
noncomputable def E (t f : ℝ) : Vec3 :=
  ![cos t * cos f, cos t * sin f, -sin t]
noncomputable def F (f : ℝ) : Vec3 :=
  ![-sin f, cos f, 0]

theorem frame (t f : ℝ) :
    dot (X t f) (X t f) = 1 ∧ dot (E t f) (E t f) = 1 ∧ dot (F f) (F f) = 1 ∧
    dot (X t f) (E t f) = 0 ∧ dot (X t f) (F f) = 0 ∧ dot (E t f) (F f) = 0 := by
  have ht := sin_sq_add_cos_sq t
  have hf := sin_sq_add_cos_sq f
  simp only [dot_exp, X, E, F, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · calc
      _ = sin t ^ 2 * (sin f ^ 2 + cos f ^ 2) + cos t ^ 2 := by ring
      _ = 1 := by rw [hf]; nlinarith
  constructor
  · calc
      _ = cos t ^ 2 * (sin f ^ 2 + cos f ^ 2) + sin t ^ 2 := by ring
      _ = 1 := by rw [hf]; nlinarith
  constructor
  · nlinarith
  constructor
  · calc
      _ = sin t * cos t * (sin f ^ 2 + cos f ^ 2 - 1) := by ring
      _ = 0 := by rw [hf]; ring
  constructor <;> first | rfl | ring

theorem decomp (t f : ℝ) (u : Vec3) :
    u = dot u (X t f) • X t f + dot u (E t f) • E t f + dot u (F f) • F f := by
  have ht := sin_sq_add_cos_sq t
  have hf := sin_sq_add_cos_sq f
  funext i
  fin_cases i <;> simp [dot_exp, X, E, F]
  · linear_combination - (u 0 * cos f ^ 2 + u 1 * sin f * cos f) * ht - u 0 * hf
  · linear_combination - (u 1 * sin f ^ 2 + u 0 * sin f * cos f) * ht - u 1 * hf
  · linear_combination - u 2 * ht


noncomputable def V (t f p : ℝ) : Vec3 := cos p • E t f + sin p • F f
noncomputable def W (t f p : ℝ) : Vec3 := -sin p • E t f + cos p • F f

theorem frameV (t f p : ℝ) :
    dot (V t f p) (V t f p) = 1 ∧ dot (W t f p) (W t f p) = 1 ∧
    dot (X t f) (V t f p) = 0 ∧ dot (V t f p) (W t f p) = 0 := by
  obtain ⟨hX,hE,hF,hXE,hXF,hEF⟩ := frame t f
  have hFE : dot (F f) (E t f) = 0 := by rw [dot_comm, hEF]
  simp only [V, W, dot_add, dot_add_r, dot_smul, dot_smul_r, hE,hF,hXE,hXF,hEF,hFE,
    mul_zero, mul_one, add_zero, zero_add]
  have hp := sin_sq_add_cos_sq p
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · trivial
  · ring

theorem norm_combo (u v : Vec3) (a b : ℝ) (hu : dot u u = 1) (hv : dot v v = 1)
    (huv : dot u v = 0) : dot (a • u + b • v) (a • u + b • v) = a^2+b^2 := by
  have hvu : dot v u = 0 := by rw [dot_comm, huv]
  simp only [dot_add, dot_add_r, dot_smul, dot_smul_r, hu,hv,huv,hvu]
  ring

theorem circle_angle (x y : ℝ) (h : x^2+y^2=1) :
    ∃ t ∈ Set.Icc 0 (2*Real.pi), cos t = x ∧ sin t = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hs : sin (arccos x) = |y| := by
    rw [sin_arccos, show 1-x^2 = y^2 by linarith, sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · refine ⟨arccos x, ⟨arccos_nonneg _, ?_⟩, cos_arccos hx1 hx2, ?_⟩
    · linarith [arccos_le_pi x, pi_pos]
    · simpa [abs_of_nonneg hy] using hs
  · refine ⟨2*Real.pi-arccos x, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [arccos_le_pi x, pi_pos]
    · linarith [arccos_nonneg x]
    · rw [show 2*Real.pi-arccos x = -arccos x + 2*Real.pi by ring, cos_add_two_pi, cos_neg, cos_arccos hx1 hx2]
    · rw [show 2*Real.pi-arccos x = -arccos x + 2*Real.pi by ring, sin_add_two_pi, sin_neg, hs, abs_of_neg (lt_of_not_ge hy), neg_neg]

theorem sphere_angle (u : Vec3) (hu : dot u u = 1) :
    ∃ t ∈ Set.Icc 0 Real.pi, ∃ f ∈ Set.Icc 0 (2*Real.pi), X t f = u := by
  rw [dot_exp] at hu
  let t := arccos (u 2)
  have ht : t ∈ Set.Icc 0 Real.pi := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hc : cos t = u 2 := cos_arccos (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
    (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  have hs : sin t ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    have := sin_sq_add_cos_sq t
    rw [hc] at this
    nlinarith
  refine ⟨t, ht, ?_⟩
  by_cases hz : sin t = 0
  · have h0 : u 0 = 0 := by rw [hz] at hs; nlinarith [sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by rw [hz] at hs; nlinarith [sq_nonneg (u 0)]
    refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    funext i
    fin_cases i <;> simp [X,hz,h0,h1,hc]
  · obtain ⟨f,hf,hcf,hsf⟩ := circle_angle (u 0 / sin t) (u 1 / sin t) (by
      field_simp; nlinarith)
    refine ⟨f,hf,?_⟩
    funext i
    fin_cases i <;> simp [X,hcf,hsf,hc] <;> field_simp

theorem polar_eq (a r t f p : ℝ) :
    polar a (r,t,f,p) = (X t f, sqrt (r^4-a^4) • V t f p) := rfl

theorem cover (a : ℝ) (ha : 0 < a) :
    polar a '' eulerDomain a = {p ∈ tangentBundle | p.2 ≠ 0} := by
  ext z
  constructor
  · rintro ⟨⟨r,t,f,p⟩, hq, rfl⟩
    have hr : a < r := hq.1
    have hrad : 0 < r^4-a^4 := by nlinarith [pow_lt_pow_left₀ hr ha.le (by decide : 4 ≠ 0)]
    obtain ⟨hX,_,_,_,_,_⟩ := frame t f
    obtain ⟨hV,_,hXV,_⟩ := frameV t f p
    rw [polar_eq]
    change (dot (X t f) (X t f) = 1 ∧ dot (X t f) (sqrt (r^4-a^4) • V t f p) = 0) ∧
      sqrt (r^4-a^4) • V t f p ≠ 0
    refine ⟨⟨hX, by rw [dot_smul_r,hXV,mul_zero]⟩, ?_⟩
    intro h
    have hn : dot (sqrt (r^4-a^4) • V t f p) (sqrt (r^4-a^4) • V t f p) = 0 := by rw [h,dot_zero]
    rw [dot_smul,dot_smul_r,hV,mul_one] at hn
    nlinarith [sqrt_pos.2 hrad]
  · rintro ⟨⟨hx,hxy⟩, hv⟩
    change dot z.1 z.1 = 1 at hx
    change dot z.1 z.2 = 0 at hxy
    obtain ⟨t,ht,f,hf,hx'⟩ := sphere_angle z.1 hx
    have hdecomp := decomp t f z.2
    rw [dot_comm z.2, hx', hxy, zero_smul, zero_add] at hdecomp
    let c := dot z.2 (E t f)
    let d := dot z.2 (F f)
    change z.2 = c • E t f + d • F f at hdecomp
    obtain ⟨_,hE,hF,_,_,hEF⟩ := frame t f
    have hn : dot z.2 z.2 = c^2+d^2 := by nth_rw 1 2 [hdecomp]; exact norm_combo _ _ _ _ hE hF hEF
    let s := sqrt (dot z.2 z.2)
    have hs : 0 < s := sqrt_pos.2 (dot_pos _ hv)
    have hs2 : s^2 = c^2+d^2 := by rw [show s^2 = dot z.2 z.2 from sq_sqrt (dot_nonneg _) , hn]
    obtain ⟨p,hp,hcp,hsp⟩ := circle_angle (c/s) (d/s) (by field_simp; linarith)
    let r := sqrt (sqrt (a^4+s^2))
    have hr0 : 0 ≤ r := sqrt_nonneg _
    have hr4 : r^4 = a^4+s^2 := by
      have h1 : r^2 = sqrt (a^4+s^2) := sq_sqrt (sqrt_nonneg _)
      calc
        r^4 = (r^2)^2 := by ring
        _ = _ := by rw [h1, sq_sqrt (by positivity)]
    have hr : a < r := by
      by_contra! h
      have := pow_le_pow_left₀ hr0 h 4
      nlinarith
    have hrad : sqrt (r^4-a^4) = s := by rw [hr4, show a^4+s^2-a^4 = s^2 by ring, sqrt_sq_eq_abs, abs_of_pos hs]
    refine ⟨(r,t,f,p), ⟨hr,ht,hf,⟨hp.1,by linarith [hp.2,pi_pos]⟩⟩, ?_⟩
    rw [polar_eq,hx',hrad]
    congr 1
    rw [V,hcp,hsp,smul_add,smul_smul,smul_smul]
    rw [show s*(c/s)=c by field_simp, show s*(d/s)=d by field_simp]
    exact hdecomp.symm


noncomputable def Lx (i : Fin 3) : Ambient →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ Vec3 Vec3)
noncomputable def Ly (i : Fin 3) : Ambient →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)

noncomputable def D (p w : Ambient) : Vec3 := w.2 + dot p.2 w.1 • p.1

noncomputable def Ld (p : Ambient) (i : Fin 3) : Ambient →L[ℝ] ℝ :=
  Ly i + p.1 i • (∑ j : Fin 3, p.2 j • Lx j)

theorem Ld_apply (p w : Ambient) (i : Fin 3) : Ld p i w = D p w i := by
  simp [Ld,D,Lx,Ly,dot_exp,Fin.sum_univ_three]
  ring

noncomputable def rank (L : Ambient →L[ℝ] ℝ) : BilinearForm := L.smulRight L

theorem rank_apply (L : Ambient →L[ℝ] ℝ) (u v : Ambient) :
    rank L u v = L u * L v := by simp [rank]

theorem smooth_rank (L : Ambient → Ambient →L[ℝ] ℝ) (h : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (fun p => rank (L p)) := by
  let : NormedAddCommGroup (Ambient →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Ambient →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup BilinearForm := inferInstance
  let : NormedSpace ℝ BilinearForm := inferInstance
  let B : (Ambient →L[ℝ] ℝ) →L[ℝ] (Ambient →L[ℝ] ℝ) →L[ℝ] BilinearForm :=
    ContinuousLinearMap.smulRightL ℝ Ambient (Ambient →L[ℝ] ℝ)
  have hc : ContDiff ℝ ∞ (fun p => B (L p)) := B.contDiff.comp h
  exact hc.clm_apply h

noncomputable def R (a : ℝ) (p : Ambient) : ℝ := sqrt (a^4 + dot p.2 p.2)

theorem R_pos (a : ℝ) (ha : 0 < a) (p : Ambient) : 0 < R a p := by
  apply sqrt_pos.2
  have := dot_nonneg p.2
  positivity

noncomputable def metric (a : ℝ) (p : Ambient) : BilinearForm :=
  (R a p / 4) • (∑ i : Fin 3, rank (Lx i)) +
    (1 / (4 * R a p)) • (∑ i : Fin 3, rank (Ld p i))

theorem metric_apply (a : ℝ) (p u v : Ambient) :
    metric a p u v = R a p / 4 * dot u.1 v.1 + 1 / (4 * R a p) * dot (D p u) (D p v) := by
  simp [metric, rank_apply, Ld_apply, Lx, dot_exp, Fin.sum_univ_three]
  ring

theorem smooth_metric (a : ℝ) (ha : 0 < a) : ContDiff ℝ ∞ (metric a) := by
  have hR : ContDiff ℝ ∞ (R a) := by
    apply ContDiff.sqrt
    · unfold dot; simp only [dotProduct]
      apply ContDiff.add contDiff_const
      apply ContDiff.sum
      intro i _
      fun_prop
    · intro p
      have := dot_nonneg p.2
      exact ne_of_gt (by positivity)
  have h1 : ContDiff ℝ ∞ (fun p : Ambient => R a p / 4) := hR.div contDiff_const (fun _ => by norm_num)
  have h2 : ContDiff ℝ ∞ (fun p : Ambient => 1 / (4 * R a p)) :=
    contDiff_const.div (contDiff_const.mul hR) (fun p => by have := R_pos a ha p; positivity)
  let : NormedAddCommGroup (Ambient →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Ambient →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup BilinearForm := inferInstance
  let : NormedSpace ℝ BilinearForm := inferInstance
  let : IsBoundedSMul ℝ BilinearForm := NormedSpace.toIsBoundedSMul
  apply (h1.smul contDiff_const).add (h2.smul ?_)
  apply ContDiff.sum
  intro i _
  apply smooth_rank
  unfold Ld
  apply ContDiff.add contDiff_const
  have hi : ContDiff ℝ ∞ (fun p : Ambient => p.1 i) := by fun_prop
  have hj : ContDiff ℝ ∞ (fun p : Ambient => ∑ j : Fin 3, p.2 j • Lx j) := by
    apply ContDiff.sum
    intro j _
    have hj' : ContDiff ℝ ∞ (fun p : Ambient => p.2 j) := by fun_prop
    exact hj'.smul contDiff_const
  exact hi.smul hj

theorem metric_sym (a : ℝ) (p u v : Ambient) :
    metric a p u v = metric a p v u := by
  rw [metric_apply, metric_apply, dot_comm u.1, dot_comm (D p u)]

theorem metric_pos (a : ℝ) (ha : 0 < a) (p w : Ambient) (hw : w ≠ 0) :
    0 < metric a p w w := by
  rw [metric_apply]
  have hR := R_pos a ha p
  have hD := dot_nonneg (D p w)
  have hX := dot_nonneg w.1
  by_cases h : w.1 = 0
  · have hY : w.2 ≠ 0 := by
      intro h'
      apply hw
      exact Prod.ext h h'
    have hD' : D p w = w.2 := by rw [D,h,dot_zero,zero_smul,add_zero]
    rw [hD']
    have := dot_pos _ hY
    positivity
  · have := dot_pos _ h
    positivity


def line (x dx h : ℝ) := x + h * dx

theorem line_zero (x dx : ℝ) : line x dx 0 = x := by simp [line]

theorem deriv_line (x dx : ℝ) : HasDerivAt (line x dx) dx 0 := by
  unfold line
  simpa only [id_eq, one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const dx).const_add x

theorem deriv_sin (x dx : ℝ) :
    HasDerivAt (fun h => sin (line x dx h)) (cos x * dx) 0 := by
  simpa only [line_zero] using (deriv_line x dx).sin

theorem deriv_cos (x dx : ℝ) :
    HasDerivAt (fun h => cos (line x dx h)) (-sin x * dx) 0 := by
  simpa only [line_zero] using (deriv_line x dx).cos

theorem deriv_X (t f dt df : ℝ) :
    HasDerivAt (fun h => X (line t dt h) (line f df h))
      (dt • E t f + (sin t * df) • F f) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun h => sin (line t dt h) * cos (line f df h))
      (dt * (cos t * cos f) + sin t * df * -sin f) 0
    convert (deriv_sin t dt).mul (deriv_cos f df) using 1
    all_goals first | rfl | (rw [line_zero, line_zero]; ring)
  · change HasDerivAt (fun h => sin (line t dt h) * sin (line f df h))
      (dt * (cos t * sin f) + sin t * df * cos f) 0
    convert (deriv_sin t dt).mul (deriv_sin f df) using 1
    all_goals first | rfl | (rw [line_zero, line_zero]; ring)
  · change HasDerivAt (fun h => cos (line t dt h)) (dt * -sin t + sin t * df * 0) 0
    convert deriv_cos t dt using 1
    ring

theorem deriv_E (t f dt df : ℝ) :
    HasDerivAt (fun h => E (line t dt h) (line f df h))
      ((-dt) • X t f + (cos t * df) • F f) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun h => cos (line t dt h) * cos (line f df h))
      (-dt * (sin t * cos f) + cos t * df * -sin f) 0
    convert (deriv_cos t dt).mul (deriv_cos f df) using 1
    all_goals first | rfl | (rw [line_zero, line_zero]; ring)
  · change HasDerivAt (fun h => cos (line t dt h) * sin (line f df h))
      (-dt * (sin t * sin f) + cos t * df * cos f) 0
    convert (deriv_cos t dt).mul (deriv_sin f df) using 1
    all_goals first | rfl | (rw [line_zero, line_zero]; ring)
  · change HasDerivAt (fun h => -sin (line t dt h)) (-dt * cos t + cos t * df * 0) 0
    convert (deriv_sin t dt).neg using 1
    all_goals first | rfl | ring

theorem deriv_F (t f df : ℝ) :
    HasDerivAt (fun h => F (line f df h))
      ((-df * sin t) • X t f + (-df * cos t) • E t f) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have ht := sin_sq_add_cos_sq t
  fin_cases i
  · change HasDerivAt (fun h => -sin (line f df h))
      (-df*sin t*(sin t*cos f) + -df*cos t*(cos t*cos f)) 0
    convert (deriv_sin f df).neg using 1 <;> try rfl
    linear_combination -df * cos f * ht
  · change HasDerivAt (fun h => cos (line f df h))
      (-df*sin t*(sin t*sin f) + -df*cos t*(cos t*sin f)) 0
    convert deriv_cos f df using 1
    linear_combination -df * sin f * ht
  · change HasDerivAt (fun _ : ℝ => (0:ℝ)) (-df*sin t*cos t + -df*cos t*(-sin t)) 0
    convert hasDerivAt_const (0:ℝ) (0:ℝ) using 1
    all_goals first | rfl | ring

theorem deriv_V (t f p dt df dp : ℝ) :
    HasDerivAt (fun h => V (line t dt h) (line f df h) (line p dp h))
      ((-(cos p*dt + sin p*sin t*df)) • X t f + (dp+cos t*df) • W t f p) 0 := by
  unfold V
  have h := ((deriv_cos p dp).smul (deriv_E t f dt df)).add
    ((deriv_sin p dp).smul (deriv_F t f df))
  convert h using 1
  all_goals try rfl
  all_goals try simp only [line_zero,W]
  all_goals try (funext i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

theorem deriv_rad (a r dr : ℝ) (hr : 0 < r^4-a^4) :
    HasDerivAt (fun h => sqrt ((line r dr h)^4-a^4))
      (2*r^3*dr / sqrt (r^4-a^4)) 0 := by
  have h := ((deriv_line r dr).pow 4).sub_const (a^4)
  have h' := h.sqrt (by simpa [line_zero] using ne_of_gt hr)
  convert h' using 1 <;> try rfl
  change 2*r^3*dr / sqrt (r^4-a^4) =
    (4:ℝ) * line r dr 0 ^ (4-1) * dr / (2 * sqrt ((line r dr 0)^4-a^4))
  rw [line_zero]
  norm_num
  field_simp; ring

theorem diff_polar (a r t f p : ℝ) (hr : 0 < r^4-a^4) :
    DifferentiableAt ℝ (polar a) (r,t,f,p) := by
  have hs : DifferentiableAt ℝ (fun q : Euler => sqrt (q.1^4-a^4)) (r,t,f,p) := by
    apply DifferentiableAt.sqrt
    · fun_prop
    · exact ne_of_gt hr
  have hx : DifferentiableAt ℝ (fun q : Euler => X q.2.1 q.2.2.1) (r,t,f,p) := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [X] <;> fun_prop
  have hv : DifferentiableAt ℝ (fun q : Euler => V q.2.1 q.2.2.1 q.2.2.2) (r,t,f,p) := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [V,E,F] <;> fun_prop
  exact hx.prodMk (hs.smul hv)

theorem polar_deriv (a r t f p dr dt df dp : ℝ) (hr : 0 < r^4-a^4) :
    fderiv ℝ (polar a) (r,t,f,p) (dr,dt,df,dp) =
      (dt • E t f + (sin t*df) • F f,
        sqrt (r^4-a^4) • ((-(cos p*dt + sin p*sin t*df)) • X t f + (dp+cos t*df) • W t f p) +
          (2*r^3*dr / sqrt (r^4-a^4)) • V t f p) := by
  let q := (r,t,f,p)
  let w := (dr,dt,df,dp)
  let path : ℝ → Euler := fun h => q + h • w
  have hpath : HasDerivAt path w 0 := by
    simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add q
  have hcomp := (diff_polar a r t f p hr).hasFDerivAt
  have hcomp' : HasFDerivAt (polar a) (fderiv ℝ (polar a) q) (path 0) := by
    simpa [path] using hcomp
  have h1 := (hcomp'.comp_hasDerivAt 0 hpath).deriv
  have h2 := ((deriv_X t f dt df).prodMk ((deriv_rad a r dr hr).smul (deriv_V t f p dt df dp))).deriv
  simp only [line_zero] at h2
  have heq : polar a ∘ path =
      fun h => (X (line t dt h) (line f df h),
        sqrt ((line r dr h)^4-a^4) • V (line t dt h) (line f df h) (line p dp h)) := by
    rfl
  rw [heq] at h1
  exact h1.symm.trans h2


theorem pullback (a r t f p dr dt df dp : ℝ) (ha : 0 < a) (hr : a < r) :
    let q : Euler := (r,t,f,p)
    let w : Euler := (dr,dt,df,dp)
    let d := fderiv ℝ (polar a) q w
    metric a (polar a q) d d = eulerEnergy a q w := by
  dsimp
  have hr0 : 0 < r := lt_trans ha hr
  have hrad : 0 < r^4-a^4 := by nlinarith [pow_lt_pow_left₀ hr ha.le (by decide : 4 ≠ 0)]
  rw [polar_eq, polar_deriv a r t f p dr dt df dp hrad, metric_apply]
  obtain ⟨hX,hE,hF,hXE,hXF,hEF⟩ := frame t f
  obtain ⟨hV,hW,hXV,hVW⟩ := frameV t f p
  let s := sqrt (r^4-a^4)
  let dx := dt • E t f + (sin t*df) • F f
  let dv := s • ((-(cos p*dt + sin p*sin t*df)) • X t f + (dp+cos t*df) • W t f p) +
    (2*r^3*dr / s) • V t f p
  let z : Ambient := (X t f, s • V t f p)
  let d : Ambient := (dx,dv)
  change R a z / 4 * dot dx dx + 1 / (4 * R a z) * dot (D z d) (D z d) = _
  have hs : 0 < s := sqrt_pos.2 hrad
  have hs2 : s^2 = r^4-a^4 := sq_sqrt hrad.le
  have hR : R a z = r^2 := by
    unfold R
    change sqrt (a^4 + dot (s • V t f p) (s • V t f p)) = r^2
    rw [dot_smul,dot_smul_r,hV,mul_one, ← pow_two, hs2]
    rw [show a^4 + (r^4-a^4) = (r^2)^2 by ring, sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg r)]
  have hdx : dot dx dx = dt^2+(sin t*df)^2 := norm_combo _ _ _ _ hE hF hEF
  have hFE : dot (F f) (E t f) = 0 := by rw [dot_comm,hEF]
  have hd : dot (s • V t f p) dx = s*(cos p*dt + sin p*sin t*df) := by
    simp only [dx,V,dot_smul,dot_smul_r,dot_add,dot_add_r,hE,hF,hEF,hFE,mul_one,mul_zero,add_zero,zero_add]
    ring
  have hD : D z d = (2*r^3*dr / s) • V t f p + (s*(dp+cos t*df)) • W t f p := by
    change dv + dot (s • V t f p) dx • X t f = _
    rw [hd]
    unfold dv
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hR,hdx,hD,norm_combo _ _ _ _ hV hW hVW]
  change r^2 / 4 * (dt^2+(sin t*df)^2) + 1 / (4*r^2) *
    ((2*r^3*dr/s)^2+(s*(dp+cos t*df))^2) =
    dr^2 / (1-(a/r)^4) +
      r^2 * (((-cos p*dt-sin t*sin p*df)/2)^2 + ((sin p*dt-sin t*cos p*df)/2)^2) +
      r^2 * (1-(a/r)^4) * ((-dp-cos t*df)/2)^2
  have hang : ((-cos p*dt-sin t*sin p*df)/2)^2+((sin p*dt-sin t*cos p*df)/2)^2 =
      (dt^2+(sin t*df)^2)/4 := by
    linear_combination (dt^2+(sin t*df)^2)/4 * sin_sq_add_cos_sq p
  rw [hang]
  have hg : 1-(a/r)^4 = s^2/r^4 := by
    rw [hs2]
    field_simp
  rw [hg]
  field_simp
  ring

end OMA.Aux_mo_285637

open OMA.S_mo_285637 OMA.Aux_mo_285637 in
theorem OMA.solution : type_of% @OMA.S_mo_285637.main := by
  intro a ha
  refine ⟨cover a ha, metric a, smooth_metric a ha, ?_, ?_, ?_⟩
  · intro p _ u _ v _
    exact metric_sym a p u v
  · intro p _ w _ hw
    exact metric_pos a ha p w hw
  · rintro ⟨r,t,f,p⟩ hq ⟨dr,dt,df,dp⟩
    exact pullback a r t f p dr dt df dp ha hq.1
