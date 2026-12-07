import OMAStatements.S_mo_210741

open OMA.S_mo_210741 Set Filter
open scoped ContinuousAlternatingMap
noncomputable section

namespace OMA.P_mo_210741

def energy (p v : Plane) : ℝ := angular p v * radial p v

theorem energy_eq (p v : Plane) : energy p v = metric p v v / 2 := by
  unfold energy metric
  ring

theorem metric_smooth : ContDiff ℝ ⊤ (fun z : Plane × Plane × Plane =>
    metric z.1 z.2.1 z.2.2) := by
  unfold metric radial angular r2
  fun_prop

theorem determinant (p : Plane) :
    metric p (1, 0) (1, 0) * metric p (0, 1) (0, 1) -
      metric p (1, 0) (0, 1) * metric p (0, 1) (1, 0) = -(r2 p)^2 := by
  simp only [metric, radial, angular, r2]
  ring

theorem annulus_compact : IsCompact annulus := by
  have hr : Continuous r2 := by
    unfold r2
    fun_prop
  have hc : IsClosed annulus := (isClosed_le continuous_const hr).inter
    (isClosed_le hr continuous_const)
  have hBox : IsCompact (Icc ((-2 : ℝ), (-2 : ℝ)) ((2 : ℝ), (2 : ℝ))) := isCompact_Icc
  refine hBox.of_isClosed_subset hc ?_
  intro p hp
  change _ ∧ _ at hp
  have hp4 : p.1 ^ 2 + p.2 ^ 2 ≤ 4 := hp.2
  have hx := sq_nonneg p.1
  have hy := sq_nonneg p.2
  change (_ ∧ _) ∧ (_ ∧ _)
  constructor <;> constructor <;> nlinarith


@[simp] theorem permute_involutive (s : Bool) (p : Plane) : permute s (permute s p) = p := by
  cases s <;> rfl

@[simp] theorem radius_permute (s : Bool) (p : Plane) : r2 (permute s p) = r2 p := by
  cases s <;> simp [permute, r2, add_comm]

theorem chart_smooth (s : Bool) : ContDiff ℝ ⊤ (chart s) := by
  cases s <;> unfold chart permute r2 <;> dsimp <;> fun_prop

theorem unchart_smooth (s : Bool) (ε : ℝ) : ContDiffOn ℝ ⊤ (unchart s ε) chartTarget := by
  intro q hq
  have hr : q.2 - q.1 ^ 2 ≠ 0 := (show 0 < q.2 - q.1 ^ 2 from hq).ne'
  apply ContDiffAt.contDiffWithinAt
  cases s <;> unfold unchart permute <;> dsimp <;> fun_prop (disch := assumption)

theorem sector_open (s : Bool) (ε : ℝ) : IsOpen (sector s ε) := by
  cases s <;> apply isOpen_lt continuous_const <;> unfold permute <;> dsimp <;> fun_prop

theorem chart_target_open : IsOpen chartTarget := by
  apply isOpen_lt continuous_const
  fun_prop

theorem chart_maps (s : Bool) (ε : ℝ) (p : Plane) (hp : p ∈ sector s ε) :
    chart s p ∈ chartTarget := by
  have hsecond : (permute s p).2 ≠ 0 := by
    intro hz
    change 0 < ε * (permute s p).2 at hp
    rw [hz, mul_zero] at hp
    exact (lt_irrefl _) hp
  change 0 < r2 p - (permute s p).1 ^ 2
  rw [← radius_permute s p]
  unfold r2
  nlinarith [sq_pos_of_ne_zero hsecond]

theorem unchart_maps (s : Bool) (ε : ℝ) (hε : ε ^ 2 = 1) (q : Plane)
    (hq : q ∈ chartTarget) : unchart s ε q ∈ sector s ε := by
  change 0 < ε * (permute s (unchart s ε q)).2
  rw [unchart, permute_involutive]
  change 0 < ε * (ε * Real.sqrt (q.2 - q.1 ^ 2))
  rw [← mul_assoc, ← pow_two, hε, one_mul]
  exact Real.sqrt_pos.2 hq

theorem chart_left_inv (s : Bool) (ε : ℝ) (hε : ε ^ 2 = 1) (p : Plane)
    (hp : p ∈ sector s ε) : unchart s ε (chart s p) = p := by
  have he : r2 p - (permute s p).1 ^ 2 = ((permute s p).2) ^ 2 := by
    rw [← radius_permute s p]
    unfold r2
    ring
  have hs : ε * |(permute s p).2| = (permute s p).2 := by
    have heps : (ε - 1) * (ε + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp heps with h | h
    · have h1 : ε = 1 := by linarith
      subst ε
      change 0 < 1 * (permute s p).2 at hp
      rw [one_mul, abs_of_pos (by linarith)]
    · have h1 : ε = -1 := by linarith
      subst ε
      change 0 < -1 * (permute s p).2 at hp
      rw [abs_of_neg (by linarith)]
      ring
  unfold unchart chart
  simp only [he, Real.sqrt_sq_eq_abs, hs]
  exact permute_involutive s p

theorem chart_right_inv (s : Bool) (ε : ℝ) (hε : ε ^ 2 = 1) (q : Plane)
    (hq : q ∈ chartTarget) : chart s (unchart s ε q) = q := by
  rcases q with ⟨x, r⟩
  unfold chart unchart
  rw [permute_involutive, radius_permute]
  apply Prod.ext
  · rfl
  · change x ^ 2 + (ε * Real.sqrt (r - x ^ 2)) ^ 2 = r
    rw [mul_pow, hε, one_mul, Real.sq_sqrt hq.le]
    ring

theorem sector_cover (p : Plane) (hp : p ∈ annulus) :
    ∃ s ε, ε ^ 2 = 1 ∧ p ∈ sector s ε := by
  have hr : 0 < r2 p := by
    have hl : (1 : ℝ) / 4 ≤ r2 p := hp.1
    linarith
  by_cases h : p.2 = 0
  · have hx : p.1 ≠ 0 := by
      intro hx
      simp [r2, h, hx] at hr
    rcases lt_or_gt_of_ne hx with hn | hp
    · exact ⟨true, -1, by norm_num, by change 0 < -1 * p.1; linarith⟩
    · exact ⟨true, 1, by norm_num, by change 0 < 1 * p.1; linarith⟩
  · rcases lt_or_gt_of_ne h with hn | hp
    · exact ⟨false, -1, by norm_num, by change 0 < -1 * p.2; linarith⟩
    · exact ⟨false, 1, by norm_num, by change 0 < 1 * p.2; linarith⟩

theorem annulus_chart_membership (s : Bool) (p : Plane) :
    p ∈ annulus ↔ (chart s p).2 ∈ Icc ((1 : ℝ) / 4) 4 := Iff.rfl

theorem canonical_chart_tangent (s : Bool) (ε : ℝ) (hε : ε ^ 2 = 1)
    (p : Plane) (hp : p ∈ sector s ε) :
    (fderiv ℝ (unchart s ε) (chart s p)).comp (fderiv ℝ (chart s) p) =
      ContinuousLinearMap.id ℝ Plane ∧
    (fderiv ℝ (chart s) p).comp (fderiv ℝ (unchart s ε) (chart s p)) =
      ContinuousLinearMap.id ℝ Plane := by
  have hq := chart_maps s ε p hp
  have hf : DifferentiableAt ℝ (chart s) p := (chart_smooth s).differentiable (by simp) p
  have hg : DifferentiableAt ℝ (unchart s ε) (chart s p) := by
    exact ((unchart_smooth s ε).contDiffAt (chart_target_open.mem_nhds hq)).differentiableAt
      (by simp)
  have hleft : (unchart s ε ∘ chart s) =ᶠ[nhds p] id := by
    filter_upwards [(sector_open s ε).mem_nhds hp] with q hq'
    exact chart_left_inv s ε hε q hq'
  have hright : (chart s ∘ unchart s ε) =ᶠ[nhds (chart s p)] id := by
    filter_upwards [chart_target_open.mem_nhds hq] with q hq'
    exact chart_right_inv s ε hε q hq'
  have h₁ := (hg.hasFDerivAt.comp p hf.hasFDerivAt).congr_of_eventuallyEq hleft.symm
  have hf' : HasFDerivAt (chart s) (fderiv ℝ (chart s) p) (unchart s ε (chart s p)) := by
    rw [chart_left_inv s ε hε p hp]
    exact hf.hasFDerivAt
  have h₂ := hf'.comp (chart s p) hg.hasFDerivAt
  exact ⟨h₁.unique (hasFDerivAt_id p),
    (h₂.congr_of_eventuallyEq hright.symm).unique (hasFDerivAt_id (chart s p))⟩

theorem chartMetric_eval (p u v : Plane) : chartMetric p u v = metric p u v := rfl

theorem lorentzian_sign (p : Plane) (hp : p ∈ annulus) :
    chartMetric p (1, 0) (1, 0) * chartMetric p (0, 1) (0, 1) -
      chartMetric p (1, 0) (0, 1) * chartMetric p (0, 1) (1, 0) < 0 := by
  simp only [chartMetric_eval, determinant]
  have h : (1 : ℝ) / 4 ≤ r2 p := hp.1
  exact neg_neg_of_pos (sq_pos_of_pos (by linarith))

def angle (t : ℝ) : ℝ := -Real.log (1 - t)
def speed (t : ℝ) : ℝ := 1 / (1 - t)
def position (t : ℝ) : Plane := (Real.cos (angle t), Real.sin (angle t))
def velocity (t : ℝ) : Plane :=
  (-speed t * Real.sin (angle t), speed t * Real.cos (angle t))

theorem on_circle (t : ℝ) : r2 (position t) = 1 := by
  simpa [r2, position, add_comm] using Real.sin_sq_add_cos_sq (angle t)

theorem on_annulus (t : ℝ) : position t ∈ annulus := by
  change (1 : ℝ) / 4 ≤ r2 (position t) ∧ r2 (position t) ≤ 4
  rw [on_circle]
  norm_num


theorem angle_deriv (t : ℝ) (ht : t < 1) : HasDerivAt angle (speed t) t := by
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    (hasDerivAt_id' t).const_sub 1
  unfold angle speed
  simpa only [neg_div, neg_neg, one_div] using
    (hsub.log (sub_ne_zero.mpr ht.ne')).fun_neg

theorem position_deriv (t : ℝ) (ht : t < 1) : HasDerivAt position (velocity t) t := by
  have hcos := (Real.hasDerivAt_cos (angle t)).comp t (angle_deriv t ht)
  have hsin := (Real.hasDerivAt_sin (angle t)).comp t (angle_deriv t ht)
  unfold position
  simpa [velocity, Function.comp_def, mul_comm, mul_neg, neg_mul] using
    hcos.prodMk hsin

theorem speed_deriv (t : ℝ) (ht : t < 1) : HasDerivAt speed (speed t ^ 2) t := by
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    (hasDerivAt_id' t).const_sub 1
  unfold speed
  simpa only [neg_neg, one_div, inv_pow] using
    hsub.fun_inv (sub_ne_zero.mpr ht.ne')

theorem angular_at_velocity (t : ℝ) : angular (position t) (velocity t) = speed t := by
  have hc := Real.sin_sq_add_cos_sq (angle t)
  simp only [angular, position, velocity]
  linear_combination speed t * hc

theorem radial_at_velocity (t : ℝ) : radial (position t) (velocity t) = 0 := by
  unfold radial
  rw [on_circle]
  simp only [position, velocity]
  ring

theorem actual_null (t : ℝ) : metric (position t) (velocity t) (velocity t) = 0 := by
  simp [metric, radial_at_velocity]


def dot (p w : Plane) : ℝ := p.1 * w.1 + p.2 * w.2

def momentum (p v w : Plane) : ℝ := deriv (fun a => energy p (step a v w)) 0

def force (p v w : Plane) : ℝ := deriv (fun a => energy (step a p w) v) 0

private theorem lineDeriv (a b : ℝ) : HasDerivAt (fun x : ℝ => a + x * b) b 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a

theorem momentum_eq (p v w : Plane) :
    momentum p v w = angular p w * radial p v + angular p v * radial p w := by
  have ha : HasDerivAt (fun a => angular p (step a v w)) (angular p w) 0 := by
    convert lineDeriv (angular p v) (angular p w) using 1
    funext a
    unfold angular step
    ring
  have hb : HasDerivAt (fun a => radial p (step a v w)) (radial p w) 0 := by
    convert lineDeriv (radial p v) (radial p w) using 1
    funext a
    unfold radial angular step
    ring
  simpa [momentum, energy, step] using (ha.fun_mul hb).deriv

theorem force_eq (p v w : Plane) :
    force p v w = angular w v * radial p v + angular p v *
      (dot w v + dot p w * angular p v + (r2 p - 1) / 2 * angular w v) := by
  have ha : HasDerivAt (fun a => angular (step a p w) v) (angular w v) 0 := by
    convert lineDeriv (angular p v) (angular w v) using 1
    funext a
    unfold angular step
    ring
  have hl : HasDerivAt (fun a => dot (step a p w) v) (dot w v) 0 := by
    convert lineDeriv (dot p v) (dot w v) using 1
    funext a
    unfold dot step
    ring
  have hsq :
      HasDerivAt (fun a => (r2 (step a p w) - 1) / 2) (dot p w) 0 := by
    convert (((lineDeriv p.1 w.1).pow 2).fun_add
      ((lineDeriv p.2 w.2).pow 2)).sub_const 1 |>.div_const 2 using 1 <;> first | rfl | (simp [dot, r2, step] <;> ring)
  have hb := hl.fun_add (hsq.fun_mul ha)
  have he := (ha.fun_mul hb).deriv
  simpa [force, energy, radial, dot, step, add_assoc] using he

theorem momentum_circle (t : ℝ) (w : Plane) :
    momentum (position t) (velocity t) w = speed t * dot (position t) w := by
  rw [momentum_eq, angular_at_velocity, radial_at_velocity,
    (show radial (position t) w = dot (position t) w by simp [radial, dot, on_circle])]
  ring

theorem kinetic_equation (t : ℝ) (ht : t < 1) (w : Plane) :
    HasDerivAt (fun s => momentum (position s) (velocity s) w)
      (force (position t) (velocity t) w) t := by
  have hcos := (Real.hasDerivAt_cos (angle t)).comp t (angle_deriv t ht)
  have hsin := (Real.hasDerivAt_sin (angle t)).comp t (angle_deriv t ht)
  have hp : HasDerivAt (fun s => dot (position s) w) (dot (velocity t) w) t := by
    simpa [dot, position, velocity, Function.comp_def, neg_mul, mul_comm] using
      (hcos.mul_const w.1).fun_add (hsin.mul_const w.2)
  have hm := (speed_deriv t ht).fun_mul hp
  have heq : force (position t) (velocity t) w =
      speed t ^ 2 * dot (position t) w + speed t * dot (velocity t) w := by
    rw [force_eq, radial_at_velocity, angular_at_velocity, on_circle]
    simp only [angular, dot, position, velocity]
    ring
  simpa only [momentum_circle, heq] using hm


theorem metric_symm (p u v : Plane) : metric p u v = metric p v u := by
  unfold metric
  ring

theorem metricDerivative_symm (p d u w : Plane) :
    metricDerivative p d u w = metricDerivative p d w u := by
  unfold metricDerivative
  congr 1
  funext a
  exact metric_symm _ _ _

theorem christoffel_torsionFree (p u v w : Plane) :
    christoffelLower p u v w = christoffelLower p v u w := by
  unfold christoffelLower
  rw [metricDerivative_symm p w u v]
  ring

theorem christoffel_metricCompatible (p d u w : Plane) :
    christoffelLower p d u w + christoffelLower p d w u = metricDerivative p d u w := by
  unfold christoffelLower
  rw [metricDerivative_symm p d w u]
  ring

theorem christoffel_unique (p : Plane) (C : Plane → Plane → Plane → ℝ)
    (ht : ∀ u v w, C u v w = C v u w)
    (hm : ∀ d u w, C d u w + C d w u = metricDerivative p d u w)
    (u v w : Plane) : C u v w = christoffelLower p u v w := by
  unfold christoffelLower
  rw [← hm u v w, ← hm v u w, ← hm w u v, ht v u w, ht w u v, ht w v u]
  ring

theorem momentum_is_metric (p v w : Plane) : momentum p v w = metric p v w := by
  rw [momentum_eq]
  unfold metric
  ring

theorem force_is_half_metricDerivative (p v w : Plane) :
    force p v w = metricDerivative p w v v / 2 := by
  unfold force metricDerivative
  simp only [energy_eq]
  have hd : DifferentiableAt ℝ (fun a => metric (step a p w) v v) 0 := by
    unfold metric radial angular r2 step
    fun_prop
  exact (hd.hasDerivAt.div_const 2).deriv

private theorem step_deriv (p u : Plane) : HasDerivAt (fun a => step a p u) u 0 := by
  exact (lineDeriv p.1 u.1).prodMk (lineDeriv p.2 u.2)

theorem hasDerivAt_metric_along {q v : ℝ → Plane} {t : ℝ} {d a : Plane}
    (hq : HasDerivAt q d t) (hv : HasDerivAt v a t) (w : Plane) :
    HasDerivAt (fun s => metric (q s) (v s) w)
      (metricDerivative (q t) d (v t) w + metric (q t) a w) t := by
  let M : Plane × Plane → ℝ := fun z => metric z.1 z.2 w
  have hM : DifferentiableAt ℝ M (q t, v t) := by
    unfold M metric radial angular r2
    fun_prop
  let D := fderiv ℝ M (q t, v t)
  have heval : D (d, a) = D (d, 0) + D (0, a) := by
    rw [← map_add]
    congr 1
    exact (show ((d, a) : Plane × Plane) = (d, 0) + (0, a) by
      ext <;> simp)
  have hDp : D (d, 0) = metricDerivative (q t) d (v t) w := by
    have hc := (step_deriv (q t) d).prodMk (hasDerivAt_const (0 : ℝ) (v t))
    have hzero : ((step 0 (q t) d, v t) : Plane × Plane) = (q t, v t) := by
      simp [step]
    have hMf : HasFDerivAt M D (step 0 (q t) d, v t) := by
      rw [hzero]
      exact hM.hasFDerivAt
    exact (hMf.comp_hasDerivAt 0 hc).deriv.symm
  have hDv : D (0, a) = metric (q t) a w := by
    have hc := (hasDerivAt_const (0 : ℝ) (q t)).prodMk (step_deriv (v t) a)
    have hzero : ((q t, step 0 (v t) a) : Plane × Plane) = (q t, v t) := by
      simp [step]
    have hMf : HasFDerivAt M D (q t, step 0 (v t) a) := by
      rw [hzero]
      exact hM.hasFDerivAt
    have hf := hMf.comp_hasDerivAt 0 hc
    have hline : (fun s => metric (q t) (step s (v t) a) w) =
        fun s => metric (q t) (v t) w + s * metric (q t) a w := by
      funext s
      unfold metric radial angular step
      ring
    change HasDerivAt (fun s => metric (q t) (step s (v t) a) w) (D (0, a)) 0 at hf
    rw [hline] at hf
    exact hf.unique (lineDeriv _ _)
  simpa only [Function.comp_def, M, ← hDp, ← hDv, ← heval] using
    hM.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)

theorem kinetic_iff_affine {q v : ℝ → Plane} {t : ℝ} {a : Plane}
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    (∀ w, HasDerivAt (fun s => momentum (q s) (v s) w) (force (q t) (v t) w) t) ↔
      isAffineAcceleration (q t) (v t) a := by
  simp only [momentum_is_metric, force_is_half_metricDerivative]
  constructor
  · intro h w
    have he := (hasDerivAt_metric_along hq hv w).unique (h w)
    unfold christoffelLower
    linarith
  · intro h w
    have he := h w
    unfold christoffelLower at he
    have heq : metricDerivative (q t) (v t) (v t) w + metric (q t) a w =
        metricDerivative (q t) w (v t) (v t) / 2 := by linarith
    exact heq ▸ hasDerivAt_metric_along hq hv w

def acceleration (t : ℝ) : Plane :=
  (-(speed t ^ 2 * Real.sin (angle t) + speed t ^ 2 * Real.cos (angle t)),
    speed t ^ 2 * Real.cos (angle t) - speed t ^ 2 * Real.sin (angle t))

theorem velocity_deriv (t : ℝ) (ht : t < 1) : HasDerivAt velocity (acceleration t) t := by
  have hcos := (Real.hasDerivAt_cos (angle t)).comp t (angle_deriv t ht)
  have hsin := (Real.hasDerivAt_sin (angle t)).comp t (angle_deriv t ht)
  have hleft := ((speed_deriv t ht).fun_mul hsin).fun_neg
  have hright := (speed_deriv t ht).fun_mul hcos
  have heq :
      (-(speed t ^ 2 * (Real.sin ∘ angle) t + speed t * (Real.cos (angle t) * speed t)),
        speed t ^ 2 * (Real.cos ∘ angle) t + speed t * -(Real.sin (angle t) * speed t))
        = acceleration t := by
    simp only [acceleration, Function.comp_def]
    congr 1 <;> ring
  rw [← heq]
  unfold velocity
  simpa only [Function.comp_def, neg_mul] using hleft.prodMk hright

theorem affine_at (t : ℝ) (ht : t < 1) :
    isAffineAcceleration (position t) (velocity t) (acceleration t) :=
  (kinetic_iff_affine (position_deriv t ht) (velocity_deriv t ht)).mp (kinetic_equation t ht)

theorem escaping (K : Set (Plane × Plane)) (hK : IsCompact K) :
    ∃ t ∈ Ico (0 : ℝ) 1, (position t, velocity t) ∉ K := by
  let f : Plane × Plane → ℝ := fun z => angular z.1 z.2
  have hf : Continuous f := by
    dsimp [f, angular]
    fun_prop
  obtain ⟨B, hB⟩ := hK.bddAbove_image hf.continuousOn
  let C := max (1 : ℝ) B + 1
  have hC : 1 < C := by dsimp [C]; linarith [le_max_left (1 : ℝ) B]
  have hBlt : B < C := by dsimp [C]; linarith [le_max_right (1 : ℝ) B]
  have hCp : 0 < C := by linarith
  let t := 1 - 1 / C
  have ht : t ∈ Ico (0 : ℝ) 1 := by
    constructor
    · dsimp [t]
      have : (1 : ℝ) / C ≤ 1 := (div_le_iff₀ hCp).2 (by linarith)
      linarith
    · dsimp [t]
      linarith [one_div_pos.mpr hCp]
  refine ⟨t, ht, fun h => ?_⟩
  have hbound := hB (mem_image_of_mem f h)
  change angular (position t) (velocity t) ≤ B at hbound
  rw [angular_at_velocity] at hbound
  have hspeed : speed t = C := by
    dsimp [speed, t]
    rw [show (1 : ℝ) - (1 - 1 / C) = 1 / C by ring, one_div_one_div]
  linarith



def scaledPosition (c t : ℝ) : Plane := position (c * t)
def scaledVelocity (c t : ℝ) : Plane := c • velocity (c * t)

theorem momentum_smul (p v w : Plane) (c : ℝ) :
    momentum p (c • v) w = c * momentum p v w := by
  rw [momentum_is_metric, momentum_is_metric]
  simp only [metric, radial, angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem force_smul (p v w : Plane) (c : ℝ) :
    force p (c • v) w = c ^ 2 * force p v w := by
  rw [force_eq, force_eq]
  simp only [dot, radial, angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem scale_time_deriv (c t : ℝ) : HasDerivAt (fun s : ℝ => c * s) c t := by
  simpa using (hasDerivAt_id' t).const_mul c

theorem scaled_is_geodesic (c t : ℝ) (ht : c * t < 1) :
    scaledPosition c t ∈ annulus ∧
      metric (scaledPosition c t) (scaledVelocity c t) (scaledVelocity c t) = 0 ∧
      HasDerivAt (scaledPosition c) (scaledVelocity c t) t ∧
      ∃ a, HasDerivAt (scaledVelocity c) a t ∧
        isAffineAcceleration (scaledPosition c t) (scaledVelocity c t) a := by
  have hpos : HasDerivAt (scaledPosition c) (scaledVelocity c t) t :=
    (position_deriv (c * t) ht).scomp t (scale_time_deriv c t)
  have hvel : HasDerivAt (scaledVelocity c) (c • (c • acceleration (c * t))) t :=
    ((velocity_deriv (c * t) ht).scomp t (scale_time_deriv c t)).const_smul c
  refine ⟨on_annulus (c * t), ?_, hpos, _, hvel, ?_⟩
  · have he :
        metric (position (c * t)) (c • velocity (c * t)) (c • velocity (c * t)) =
          c ^ 2 * metric (position (c * t)) (velocity (c * t)) (velocity (c * t)) := by
      simp only [metric, radial, angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    simpa only [scaledPosition, scaledVelocity, he, actual_null, mul_zero]
  · apply (kinetic_iff_affine hpos hvel).mp
    intro w
    have h := ((kinetic_equation (c * t) ht w).comp t (scale_time_deriv c t)).const_mul c
    simpa only [scaledPosition, scaledVelocity, momentum_smul, force_smul,
      Function.comp_def, pow_two, mul_assoc, mul_comm, mul_left_comm] using h

theorem scaled_escaping (K : Set (Plane × Plane)) (hK : IsCompact K) (c : ℝ)
    (hc : c ≠ 0) :
    ∃ t, c * t < 1 ∧ (scaledPosition c t, scaledVelocity c t) ∉ K := by
  let B : Plane × Plane → Plane × Plane := fun z => (z.1, c⁻¹ • z.2)
  have hB : Continuous B := by
    unfold B
    fun_prop
  obtain ⟨u, hu, hnot⟩ := escaping (B '' K) (hK.image hB)
  let t := c⁻¹ * u
  have ht : c * t = u := by simp [t, ← mul_assoc, mul_inv_cancel₀ hc]
  refine ⟨t, ?_, fun h => ?_⟩
  · rw [ht]
    exact hu.2
  · apply hnot
    refine ⟨(scaledPosition c t, scaledVelocity c t), h, ?_⟩
    simp [B, scaledPosition, scaledVelocity, ht, smul_smul, inv_mul_cancel₀ hc]

theorem no_compact_affine_model :
    ¬ ∃ K : Set (Plane × Plane), IsCompact K ∧ hasRayRepresentatives K ∧ affineInvariant K := by
  rintro ⟨K, hK, hray, hflow⟩
  have hv : velocity 0 ≠ 0 := by
    norm_num [velocity, speed, angle]
  obtain ⟨c, hc, hstart⟩ := hray (position 0) (on_annulus 0) (velocity 0) hv (actual_null 0)
  let I : Set ℝ := {t | c * t < 1}
  have h0 : 0 ∈ I := by simp [I]
  have hI : Convex ℝ I := by
    intro x hx y hy a b ha hb hab
    change c * x < 1 at hx
    change c * y < 1 at hy
    change c * (a * x + b * y) < 1
    have he : c * (a * x + b * y) = a * (c * x) + b * (c * y) := by ring
    rw [he]
    by_cases h : a = 0
    · simp [h] at hab
      simpa [h, hab] using hy
    · have h₁ := mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm h))
      have h₂ := mul_le_mul_of_nonneg_left hy.le hb
      nlinarith
  obtain ⟨t, ht, hfail⟩ := scaled_escaping K hK c hc
  refine hfail (hflow I (scaledPosition c) (scaledVelocity c) h0 hI ?_ ?_ t ht)
  · exact fun s hs => scaled_is_geodesic c s hs
  · simpa [scaledPosition, scaledVelocity] using hstart

def transverse (p : Plane) : Plane :=
  (-p.2 - (r2 p - 1) / 2 * p.1, p.1 - (r2 p - 1) / 2 * p.2)

theorem transverse_angular (p : Plane) : angular p (transverse p) = r2 p := by
  unfold angular transverse r2
  ring

theorem transverse_radial (p : Plane) : radial p (transverse p) = 0 := by
  rw [radial, transverse_angular]
  unfold transverse r2
  ring

theorem canonical_null_ray (p v : Plane) (hp : 0 < r2 p)
    (hn : metric p v v = 0) (ha : 0 < angular p v) :
    ∃! c : ℝ, 0 < c ∧ v = c • transverse p := by
  have hz : radial p v = 0 := by
    by_contra h
    have hn' : 2 * (angular p v * radial p v) = 0 := by
      unfold metric at hn
      linarith
    exact (mul_ne_zero (by norm_num) (mul_ne_zero ha.ne' h)) hn'
  let c := angular p v / r2 p
  have hc : angular p v = c * r2 p := by
    dsimp [c]
    field_simp
  refine ⟨c, ⟨div_pos ha hp, ?_⟩, ?_⟩
  · have hA : angular p v = angular p (c • transverse p) := by
      have hlin : angular p (c • transverse p) = c * angular p (transverse p) := by
        simp only [angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin, transverse_angular, ← hc]
    have hB : radial p v = radial p (c • transverse p) := by
      have hlin : radial p (c • transverse p) = c * radial p (transverse p) := by
        simp only [radial, angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin, transverse_radial, mul_zero, hz]
    apply Prod.ext
    · simp only [radial, angular, r2] at hA hB
      have he : r2 p * (v.1 - (c • transverse p).1) = 0 := by
        unfold r2
        linear_combination p.1 * hB - (p.2 + p.1 * ((p.1 ^ 2 + p.2 ^ 2 - 1) / 2)) * hA
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')
    · simp only [radial, angular, r2] at hA hB
      have he : r2 p * (v.2 - (c • transverse p).2) = 0 := by
        unfold r2
        linear_combination p.2 * hB + (p.1 - p.2 * ((p.1 ^ 2 + p.2 ^ 2 - 1) / 2)) * hA
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')
  · rintro c' ⟨_, hv⟩
    have hcomp : angular p v = c' * r2 p := by
      conv_lhs => rw [hv]
      rw [← transverse_angular p]
      simp only [angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact mul_right_cancel₀ hp.ne' (hcomp.symm.trans hc)

def planarDivergence (X : Plane → Plane) (p : Plane) : ℝ :=
  deriv (fun x => (X (x, p.2)).1) p.1 + deriv (fun y => (X (p.1, y)).2) p.2

private theorem transverse_first_partial (p : Plane) (hp : r2 p = 1) :
    HasDerivAt (fun x => (transverse (x, p.2)).1) (-(p.1 ^ 2)) p.1 := by
  have hx := hasDerivAt_id' p.1
  have hs := (((hx.pow 2).add_const (p.2 ^ 2)).sub_const 1).div_const 2
  have hm := (hs.fun_mul hx).fun_neg
  have heq : (-(((2 : ℕ) : ℝ) * p.1 ^ (2 - 1) * 1 / 2 * p.1 +
      ((p.1 ^ 2 + p.2 ^ 2 - 1) / 2) * 1)) = -(p.1 ^ 2) := by
    change p.1 ^ 2 + p.2 ^ 2 = 1 at hp
    norm_num
    nlinarith
  change HasDerivAt (fun x => -p.2 - (x ^ 2 + p.2 ^ 2 - 1) / 2 * x) _ _
  have hfun : (fun x : ℝ => -p.2 + -((x ^ 2 + p.2 ^ 2 - 1) / 2 * x)) =
      fun x => -p.2 - (x ^ 2 + p.2 ^ 2 - 1) / 2 * x := by
    funext x
    ring
  have hm' := hm.const_add (-p.2)
  change HasDerivAt (fun x => -p.2 + -((x ^ 2 + p.2 ^ 2 - 1) / 2 * x))
    (-(((2 : ℕ) : ℝ) * p.1 ^ (2 - 1) * 1 / 2 * p.1 +
      ((p.1 ^ 2 + p.2 ^ 2 - 1) / 2) * 1)) p.1 at hm'
  rwa [heq, hfun] at hm'

private theorem transverse_second_partial (p : Plane) (hp : r2 p = 1) :
    HasDerivAt (fun y => (transverse (p.1, y)).2) (-(p.2 ^ 2)) p.2 := by
  have hy := hasDerivAt_id' p.2
  have hs := (((hy.pow 2).const_add (p.1 ^ 2)).sub_const 1).div_const 2
  have hm := (hs.fun_mul hy).fun_neg
  have heq : (-(((2 : ℕ) : ℝ) * p.2 ^ (2 - 1) * 1 / 2 * p.2 +
      ((p.1 ^ 2 + p.2 ^ 2 - 1) / 2) * 1)) = -(p.2 ^ 2) := by
    change p.1 ^ 2 + p.2 ^ 2 = 1 at hp
    norm_num
    nlinarith
  change HasDerivAt (fun y => p.1 - (p.1 ^ 2 + y ^ 2 - 1) / 2 * y) _ _
  have hfun : (fun y : ℝ => p.1 + -((p.1 ^ 2 + y ^ 2 - 1) / 2 * y)) =
      fun y => p.1 - (p.1 ^ 2 + y ^ 2 - 1) / 2 * y := by
    funext y
    ring
  have hm' := hm.const_add p.1
  change HasDerivAt (fun y => p.1 + -((p.1 ^ 2 + y ^ 2 - 1) / 2 * y))
    (-(((2 : ℕ) : ℝ) * p.2 ^ (2 - 1) * 1 / 2 * p.2 +
      ((p.1 ^ 2 + p.2 ^ 2 - 1) / 2) * 1)) p.2 at hm'
  rwa [heq, hfun] at hm'

theorem divergence_on_circle (F : Plane → ℝ) (p : Plane) (hp : r2 p = 1)
    (hF : DifferentiableAt ℝ F p) :
    planarDivergence (fun q => F q • transverse q) p =
      fderiv ℝ F p (-p.2, p.1) - F p := by
  let L := fderiv ℝ F p
  have hxLine : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)
  have hyLine : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' p.2)
  have hxF := hF.hasFDerivAt.comp_hasDerivAt p.1 hxLine
  have hyF := hF.hasFDerivAt.comp_hasDerivAt p.2 hyLine
  have hx := hxF.fun_mul (transverse_first_partial p hp)
  have hy := hyF.fun_mul (transverse_second_partial p hp)
  have hxDer := hx.deriv
  have hyDer := hy.deriv
  change deriv (fun x => F (x, p.2) * (transverse (x, p.2)).1) p.1 =
    L (1, 0) * (transverse p).1 + F p * (-(p.1 ^ 2)) at hxDer
  change deriv (fun y => F (p.1, y) * (transverse (p.1, y)).2) p.2 =
    L (0, 1) * (transverse p).2 + F p * (-(p.2 ^ 2)) at hyDer
  have hsplit : L (-p.2, p.1) = -p.2 * L (1, 0) + p.1 * L (0, 1) := by
    have he : ((-p.2, p.1) : Plane) = (-p.2) • ((1, 0) : Plane) +
        p.1 • ((0, 1) : Plane) := by ext <;> simp
    calc
      _ = L ((-p.2) • ((1, 0) : Plane) + p.1 • ((0, 1) : Plane)) := congrArg L he
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold planarDivergence
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hxDer, hyDer, show fderiv ℝ F p = L by rfl, hsplit]
  simp only [transverse, hp]
  change p.1 ^ 2 + p.2 ^ 2 = 1 at hp
  linear_combination -F p * hp

def unitPath (x : ℝ) : Plane := (Real.cos x, Real.sin x)

theorem no_positive_invariant_density (F : Plane → ℝ)
    (hF : ∀ p, r2 p = 1 → DifferentiableAt ℝ F p)
    (hpos : ∀ p, r2 p = 1 → 0 < F p)
    (hdiv : ∀ p, r2 p = 1 → planarDivergence (fun q => F q • transverse q) p = 0) :
    False := by
  let G : ℝ → ℝ := fun t => F (unitPath t)
  have hunit (t : ℝ) : r2 (unitPath t) = 1 := by
    simpa [r2, unitPath, add_comm] using Real.sin_sq_add_cos_sq t
  have hG (t : ℝ) : HasDerivAt G (G t) t := by
    have hp : HasDerivAt unitPath (-(unitPath t).2, (unitPath t).1) t :=
      (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
    have hder := (hF (unitPath t) (hunit t)).hasFDerivAt.comp_hasDerivAt t hp
    have hzero := hdiv (unitPath t) (hunit t)
    rw [divergence_on_circle F (unitPath t) (hunit t) (hF _ (hunit t))] at hzero
    have he := sub_eq_zero.mp hzero
    rw [he] at hder
    exact hder
  have hmono : StrictMono G := strictMono_of_deriv_pos (fun t => by
    rw [(hG t).deriv]
    exact hpos (unitPath t) (hunit t))
  have hl := hmono (show (0 : ℝ) < 2 * Real.pi from by positivity)
  have heq : unitPath (2 * Real.pi) = unitPath 0 := by
    simpa only [zero_add] using
      (show unitPath (0 + 2 * Real.pi) = unitPath 0 by
        simp [unitPath, Real.cos_add_two_pi, Real.sin_add_two_pi])
  change F (unitPath 0) < F (unitPath (2 * Real.pi)) at hl
  rw [heq] at hl
  exact (lt_irrefl _) hl


theorem innerAnnulus_open : IsOpen innerAnnulus := by
  have hr : Continuous r2 := by unfold r2; fun_prop
  exact (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)

theorem circle_mem_inner (p : Plane) (hp : r2 p = 1) : p ∈ innerAnnulus := by
  change (1 : ℝ) / 4 < r2 p ∧ r2 p < 4
  rw [hp]
  norm_num

theorem positive_ray_scalar (p v : Plane) (hp : 0 < r2 p)
    (hn : metric p v v = 0) (ha : 0 < angular p v) :
    v = (angular p v / r2 p) • transverse p := by
  obtain ⟨c, ⟨_, hv⟩, _⟩ := canonical_null_ray p v hp hn ha
  have he : angular p v = c * r2 p := by
    conv_lhs => rw [hv]
    rw [← transverse_angular p]
    simp only [angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rwa [← (div_eq_iff hp.ne').2 he] at hv

theorem divergence_eventually_eq {X Y : Plane → Plane} {p : Plane}
    (h : X =ᶠ[nhds p] Y) : planarDivergence X p = planarDivergence Y p := by
  have hx : Continuous (fun x : ℝ => (x, p.2)) := by fun_prop
  have hy : Continuous (fun y : ℝ => (p.1, y)) := by fun_prop
  have hx' := h.comp_tendsto (show Filter.Tendsto (fun x : ℝ => (x, p.2)) (nhds p.1)
      (nhds p) from hx.continuousAt)
  have hy' := h.comp_tendsto (show Filter.Tendsto (fun y : ℝ => (p.1, y)) (nhds p.2)
      (nhds p) from hy.continuousAt)
  exact congrArg₂ (· + ·) (hx'.fun_comp Prod.fst).deriv_eq (hy'.fun_comp Prod.snd).deriv_eq

def infinitesimallyPreservesArea (ρ : Plane → ℝ) (U : Plane → Plane) : Prop :=
  ∀ p ∈ innerAnnulus, planarDivergence (fun q => ρ q • U q) p = 0

theorem no_normalized_volume :
    ¬ ∃ U : Plane → Plane, ∃ ρ : Plane → ℝ,
      DifferentiableOn ℝ U innerAnnulus ∧ DifferentiableOn ℝ ρ innerAnnulus ∧
      (∀ p ∈ innerAnnulus, 0 < ρ p) ∧ representsPositiveNullField U ∧
      infinitesimallyPreservesArea ρ U := by
  rintro ⟨U, ρ, hU, hρ, hpos, hNull, hdiv⟩
  let F : Plane → ℝ := fun p => ρ p * (angular p (U p) / r2 p)
  have hr (p : Plane) (hp : p ∈ innerAnnulus) : 0 < r2 p := by
    have hl : (1 : ℝ) / 4 < r2 p := hp.1
    linarith
  apply no_positive_invariant_density F
  · intro p hp
    have hnp := innerAnnulus_open.mem_nhds (circle_mem_inner p hp)
    have hUd := (hU p (circle_mem_inner p hp)).differentiableAt hnp
    have hρd := (hρ p (circle_mem_inner p hp)).differentiableAt hnp
    have ha : DifferentiableAt ℝ (fun q => angular q (U q)) p := by
      unfold angular
      fun_prop
    have hrd : DifferentiableAt ℝ r2 p := by unfold r2; fun_prop
    have hz : r2 p ≠ 0 := (hr p (circle_mem_inner p hp)).ne'
    have hi : DifferentiableAt ℝ (fun q => (r2 q)⁻¹) p := by
      fun_prop (disch := assumption)
    change DifferentiableAt ℝ (fun q : Plane => ρ q * (angular q (U q) / r2 q)) p
    simp only [div_eq_mul_inv]
    exact hρd.mul (ha.mul hi)
  · intro p hp
    have hm := circle_mem_inner p hp
    exact mul_pos (hpos p hm) (div_pos (hNull p hm).2 (hr p hm))
  · intro p hp
    have hm := circle_mem_inner p hp
    have he : (fun q => F q • transverse q) =ᶠ[nhds p] fun q => ρ q • U q := by
      filter_upwards [innerAnnulus_open.mem_nhds hm] with q hq
      have hval := positive_ray_scalar q (U q) (hr q hq) (hNull q hq).1 (hNull q hq).2
      change F q • transverse q = _
      unfold F
      rw [← smul_smul, ← hval]
    rw [divergence_eventually_eq he]
    exact hdiv p hm



theorem contractArea_eval (X : Plane → Plane) (p : Plane) (v : Fin 1 → Plane) :
    contractArea X p v = angular (X p) (v 0) := by
  rfl

def standardBasis : Fin 2 → Plane := ![(1, 0), (0, 1)]

theorem extDeriv_contractArea (X : Plane → Plane) (p : Plane)
    (hX : DifferentiableAt ℝ X p) :
    extDeriv (contractArea X) p standardBasis = planarDivergence X p := by
  have hform : DifferentiableAt ℝ (contractArea X) p :=
    contractAreaLinear.differentiableAt.comp p hX
  rw [extDeriv_apply hform, Fin.sum_univ_two]
  simp only [contractArea_eval, standardBasis, Fin.removeNth, angular]
  have hxLine : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)
  have hyLine : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' p.2)
  have hx : DifferentiableAt ℝ (fun q : Plane => (X q).1) p := hX.fst
  have hy : DifferentiableAt ℝ (fun q : Plane => (X q).2) p := hX.snd
  have hxDer := (hx.hasFDerivAt.comp_hasDerivAt p.1 hxLine).deriv
  have hyDer := (hy.hasFDerivAt.comp_hasDerivAt p.2 hyLine).deriv
  simp [planarDivergence, Fin.succAbove]
  exact congrArg₂ (· + ·) hxDer.symm hyDer.symm

theorem no_volume_form_on_normalized_branch :
    ¬ ∃ U : Plane → Plane, ∃ ρ : Plane → ℝ,
      DifferentiableOn ℝ U innerAnnulus ∧ DifferentiableOn ℝ ρ innerAnnulus ∧
      (∀ p ∈ innerAnnulus, 0 < ρ p) ∧ representsPositiveNullField U ∧
      (∀ p ∈ innerAnnulus, extDeriv (contractArea (fun q => ρ q • U q)) p = 0) := by
  rintro ⟨U, ρ, hU, hρ, hp, hnull, hpreserve⟩
  apply no_normalized_volume
  refine ⟨U, ρ, hU, hρ, hp, hnull, ?_⟩
  intro p hp'
  have hn := innerAnnulus_open.mem_nhds hp'
  have hx : DifferentiableAt ℝ (fun q => ρ q • U q) p :=
    ((hρ p hp').differentiableAt hn).smul ((hU p hp').differentiableAt hn)
  rw [← extDeriv_contractArea _ _ hx, hpreserve _ hp']
  rfl

theorem assemble : type_of% @OMA.S_mo_210741.main := by
  refine ⟨annulus_compact, ?_, metric_smooth, lorentzian_sign, no_compact_affine_model,
    no_volume_form_on_normalized_branch⟩
  intro p hp
  obtain ⟨s, ε, hε, hs⟩ := sector_cover p hp
  exact ⟨s, ε, hε, hs, sector_open s ε, chart_target_open, chart_smooth s,
    unchart_smooth s ε, fun q hq => chart_maps s ε q hq,
    fun q hq => unchart_maps s ε hε q hq, fun q hq => chart_left_inv s ε hε q hq,
    fun q hq => chart_right_inv s ε hε q hq, annulus_chart_membership s,
    canonical_chart_tangent s ε hε p hs⟩

end OMA.P_mo_210741

theorem OMA.solution : type_of% @OMA.S_mo_210741.main :=
  OMA.P_mo_210741.assemble
