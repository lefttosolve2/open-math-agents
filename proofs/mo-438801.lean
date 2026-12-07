import OMAStatements.S_mo_438801


open Filter
open scoped Topology

noncomputable section

namespace Slot4.MO438801

def distanceSq (a x y : ℝ) : ℝ := (x - a)^2 + y^2

def potential (a x y : ℝ) : ℝ := ((distanceSq a x y)^2)⁻¹

def gradient (a x y : ℝ) : ℝ × ℝ :=
  (deriv (fun s => potential a s y) x, deriv (potential a x) y)

def gradNorm (a x y : ℝ) : ℝ :=
  Real.sqrt ((gradient a x y).1^2 + (gradient a x y).2^2)

def pWeight (a x y : ℝ) : ℝ := gradNorm a x y ^ ((6 : ℝ)/5 - 2)

def pFlux (a x y : ℝ) : ℝ × ℝ :=
  (pWeight a x y * (gradient a x y).1, pWeight a x y * (gradient a x y).2)

def divergence (a x y : ℝ) : ℝ :=
  deriv (fun s => (pFlux a s y).1) x + deriv (fun s => (pFlux a x s).2) y

theorem distanceSq_pos {a x y : ℝ} (h : x ≠ a ∨ y ≠ 0) : 0 < distanceSq a x y := by
  unfold distanceSq
  rcases h with h | h
  · have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    positivity
  · have hp := sq_pos_of_ne_zero h
    positivity

private theorem distanceSq_deriv_x (a x y : ℝ) :
    HasDerivAt (fun s => distanceSq a s y) (2 * (x-a)) x := by
  unfold distanceSq
  convert (((hasDerivAt_id x).sub_const a).pow 2).add_const (y^2) using 1 <;> (first | rfl | (simp only [id_eq]; ring))

private theorem distanceSq_deriv_y (a x y : ℝ) :
    HasDerivAt (distanceSq a x) (2 * y) y := by
  unfold distanceSq
  convert ((hasDerivAt_id y).pow 2).const_add ((x-a)^2) using 1 <;> (first | rfl | (simp only [id_eq]; ring))

theorem gradient_eq (a x y : ℝ) (hd : 0 < distanceSq a x y) :
    gradient a x y = (-4*(x-a)/(distanceSq a x y)^3, -4*y/(distanceSq a x y)^3) := by
  apply Prod.ext
  · change deriv (fun s => ((distanceSq a s y)^2)⁻¹) x = _
    have hh : deriv (fun s => ((distanceSq a s y)^2)⁻¹) x = _ :=
      (((distanceSq_deriv_x a x y).pow 2).inv (pow_ne_zero 2 hd.ne')).deriv
    rw [hh]
    simp only [Pi.pow_apply]
    field_simp [hd.ne'] <;> ring
  · change deriv (fun s => ((distanceSq a x s)^2)⁻¹) y = _
    have hh : deriv (fun s => ((distanceSq a x s)^2)⁻¹) y = _ :=
      (((distanceSq_deriv_y a x y).pow 2).inv (pow_ne_zero 2 hd.ne')).deriv
    rw [hh]
    simp only [Pi.pow_apply]
    field_simp [hd.ne'] <;> ring

theorem gradNorm_eq (a x y : ℝ) (hd : 0 < distanceSq a x y) :
    gradNorm a x y = 4 * distanceSq a x y ^ (-(5:ℝ)/2) := by
  unfold gradNorm
  rw [gradient_eq _ _ _ hd]
  change Real.sqrt ((-4*(x-a)/(distanceSq a x y)^3)^2 + (-4*y/(distanceSq a x y)^3)^2) = _
  have hnonneg : 0 ≤ 4 * Real.sqrt (distanceSq a x y) / (distanceSq a x y)^3 := by positivity
  have hsq : (4 * Real.sqrt (distanceSq a x y) / (distanceSq a x y)^3)^2 =
      (-4*(x-a)/(distanceSq a x y)^3)^2 + (-4*y/(distanceSq a x y)^3)^2 := by
    simp only [div_pow, mul_pow, Real.sq_sqrt hd.le]
    rw [show distanceSq a x y = (x-a)^2+y^2 from rfl]
    ring
  rw [← hsq, Real.sqrt_sq hnonneg, Real.sqrt_eq_rpow, div_eq_mul_inv, mul_assoc,
    ← Real.rpow_natCast (distanceSq a x y) 3, ← Real.rpow_neg hd.le,
    ← Real.rpow_add hd]
  norm_num

theorem pWeight_eq (a x y : ℝ) (hd : 0 < distanceSq a x y) :
    pWeight a x y = (4:ℝ)^((6:ℝ)/5-2) * (distanceSq a x y)^2 := by
  unfold pWeight
  rw [gradNorm_eq _ _ _ hd, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hd.le _),
    ← Real.rpow_mul hd.le]
  norm_num

theorem pFlux_eq (a x y : ℝ) (hd : 0 < distanceSq a x y) :
    pFlux a x y =
      ((-4*(4:ℝ)^((6:ℝ)/5-2)) * ((x-a)/distanceSq a x y),
      (-4*(4:ℝ)^((6:ℝ)/5-2)) * (y/distanceSq a x y)) := by
  unfold pFlux
  rw [pWeight_eq _ _ _ hd, gradient_eq _ _ _ hd]
  apply Prod.ext <;> dsimp <;> field_simp [hd.ne']

theorem divergence_eq_zero (a x y : ℝ) (hd : 0 < distanceSq a x y) :
    divergence a x y = 0 := by
  let C := -4*(4:ℝ)^((6:ℝ)/5-2)
  have hopenx : IsOpen {s : ℝ | 0 < distanceSq a s y} := by
    apply isOpen_lt continuous_const
    unfold distanceSq
    fun_prop
  have hopeny : IsOpen {s : ℝ | 0 < distanceSq a x s} := by
    apply isOpen_lt continuous_const
    unfold distanceSq
    fun_prop
  have hx : (fun s => (pFlux a s y).1) =ᶠ[𝓝 x] (fun s => C*((s-a)/distanceSq a s y)) := by
    filter_upwards [hopenx.mem_nhds hd] with s hs
    exact congrArg Prod.fst (pFlux_eq a s y hs)
  have hy : (fun s => (pFlux a x s).2) =ᶠ[𝓝 y] (fun s => C*(s/distanceSq a x s)) := by
    filter_upwards [hopeny.mem_nhds hd] with s hs
    exact congrArg Prod.snd (pFlux_eq a x s hs)
  have hxd : deriv (fun s => C*((s-a)/distanceSq a s y)) x = _ :=
    ((((hasDerivAt_id x).sub_const a).div (distanceSq_deriv_x a x y) hd.ne').const_mul C).deriv
  have hyd : deriv (fun s => C*(s/distanceSq a x s)) y = _ :=
    (((hasDerivAt_id y).div (distanceSq_deriv_y a x y) hd.ne').const_mul C).deriv
  unfold divergence
  rw [hx.deriv_eq, hy.deriv_eq, hxd, hyd]
  simp only [id_eq, distanceSq]
  ring

theorem distanceSq_pos_on_unitDisk (a x y : ℝ) (ha : 1 < a) (hxy : x^2 + y^2 ≤ 1) :
    0 < distanceSq a x y := by
  apply distanceSq_pos
  left
  intro hxa
  rw [hxa] at hxy
  nlinarith [sq_nonneg y, sq_nonneg (a-1)]

theorem potential_smooth_at (a x y : ℝ) (hd : 0 < distanceSq a x y) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => potential a p.1 p.2) (x,y) := by
  have h : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (distanceSq a p.1 p.2)^2) := by
    unfold distanceSq
    fun_prop
  exact h.contDiffAt.inv (pow_ne_zero 2 hd.ne')


theorem potential_smooth_near_disk (a : ℝ) :
    ContDiffOn ℝ 2 (fun z : ℝ × ℝ => potential a z.1 z.2) {z | z.1 < a} := by
  intro z hz
  have hd : 0 < distanceSq a z.1 z.2 := distanceSq_pos (Or.inl (ne_of_lt hz))
  exact ((potential_smooth_at a z.1 z.2 hd).of_le le_top).contDiffWithinAt

theorem gradient_eq_fderiv_basis (a x y : ℝ) (hd : 0 < distanceSq a x y) :
    gradient a x y =
      (fderiv ℝ (fun z : ℝ × ℝ => potential a z.1 z.2) (x,y) (1,0),
       fderiv ℝ (fun z : ℝ × ℝ => potential a z.1 z.2) (x,y) (0,1)) := by
  have h := ((potential_smooth_at a x y hd).differentiableAt (by simp)).hasFDerivAt
  have hx : HasDerivAt (fun s : ℝ => (s,y)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hy : HasDerivAt (fun s : ℝ => (x,s)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  apply Prod.ext
  · change deriv (fun s => potential a s y) x = _
    exact (h.comp_hasDerivAt x hx).deriv
  · change deriv (fun s => potential a x s) y = _
    exact (h.comp_hasDerivAt y hy).deriv


theorem distanceSq_eq_on_circle (a t : ℝ) :
    distanceSq a (Real.cos t) (Real.sin t) = 1+a^2-2*a*Real.cos t := by
  unfold distanceSq
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem distanceSq_deriv_on_circle (a t : ℝ) :
    HasDerivAt (fun s => distanceSq a (Real.cos s) (Real.sin s))
      (2*a*Real.sin t) t := by
  unfold distanceSq
  convert ((((Real.hasDerivAt_cos t).sub_const a).pow 2).add
    ((Real.hasDerivAt_sin t).pow 2)) using 1 <;> (first | rfl | ring)

theorem circleDerivative_eq_explicit (a t : ℝ) (hd : 0 < distanceSq a (Real.cos t) (Real.sin t)) :
    deriv (fun s => potential a (Real.cos s) (Real.sin s)) t =
      -4*a*Real.sin t/(distanceSq a (Real.cos t) (Real.sin t))^3 := by
  have hh : deriv (fun s => potential a (Real.cos s) (Real.sin s)) t = _ :=
    (((distanceSq_deriv_on_circle a t).pow 2).inv (pow_ne_zero 2 hd.ne')).deriv
  rw [hh]
  simp only [Pi.pow_apply]
  field_simp [hd.ne'] <;> ring

theorem circleDerivative_eq_tangent (a t : ℝ) (hd : 0 < distanceSq a (Real.cos t) (Real.sin t)) :
    deriv (fun s => potential a (Real.cos s) (Real.sin s)) t =
      -(gradient a (Real.cos t) (Real.sin t)).1 * Real.sin t +
      (gradient a (Real.cos t) (Real.sin t)).2 * Real.cos t := by
  rw [circleDerivative_eq_explicit a t hd, gradient_eq _ _ _ hd]
  dsimp
  field_simp [hd.ne'] <;> ring

theorem circleDerivative_sq_le_gradNorm_sq (a t : ℝ)
    (hd : 0 < distanceSq a (Real.cos t) (Real.sin t)) :
    (deriv (fun s => potential a (Real.cos s) (Real.sin s)) t)^2 ≤
      (gradNorm a (Real.cos t) (Real.sin t))^2 := by
  rw [circleDerivative_eq_tangent a t hd]
  unfold gradNorm
  rw [Real.sq_sqrt (by positivity)]
  let G := gradient a (Real.cos t) (Real.sin t)
  change (-G.1 * Real.sin t + G.2 * Real.cos t)^2 ≤ G.1^2+G.2^2
  have h : (G.1*Real.cos t+G.2*Real.sin t)^2 +
      (-G.1*Real.sin t+G.2*Real.cos t)^2 = G.1^2+G.2^2 := by
    linear_combination (G.1^2+G.2^2) * Real.sin_sq_add_cos_sq t
  linarith [sq_nonneg (G.1*Real.cos t+G.2*Real.sin t)]


theorem gradNorm_sq_eq (a x y : ℝ) (hd : 0 < distanceSq a x y) :
    (gradNorm a x y)^2 = 16 / (distanceSq a x y)^5 := by
  unfold gradNorm
  rw [Real.sq_sqrt (by positivity), gradient_eq _ _ _ hd]
  dsimp
  field_simp [hd.ne']
  unfold distanceSq
  ring

theorem circle_weightedDerivative_le (a t : ℝ)
    (hd : 0 < distanceSq a (Real.cos t) (Real.sin t)) :
    (deriv (fun s => potential a (Real.cos s) (Real.sin s)) t)^2 *
        pWeight a (Real.cos t) (Real.sin t) ≤
      (4:ℝ)^((6:ℝ)/5-2) * (16/(distanceSq a (Real.cos t) (Real.sin t))^3) := by
  have h := mul_le_mul_of_nonneg_right
    (circleDerivative_sq_le_gradNorm_sq a t hd)
    (show 0 ≤ pWeight a (Real.cos t) (Real.sin t) by
      rw [pWeight_eq _ _ _ hd]
      positivity)
  refine h.trans_eq ?_
  rw [pWeight_eq _ _ _ hd, gradNorm_sq_eq _ _ _ hd]
  field_simp [hd.ne']


end Slot4.MO438801


open MeasureTheory Set Filter Real
open scoped Topology

namespace Slot4.MO438801

noncomputable section

def circleD (e t : ℝ) : ℝ :=
  e ^ 2 + 2 * (1 + e) * (1 - Real.cos t)

def trace (e t : ℝ) : ℝ := ((circleD e t) ^ 2)⁻¹

def circleMean (e : ℝ) : ℝ :=
  (∫ t in -Real.pi..Real.pi, trace e t) / (2 * Real.pi)

def scaledLeft (e : ℝ) : ℝ :=
  e ^ 6 * ∫ t in -Real.pi..Real.pi, (trace e t - circleMean e) ^ 2 * circleD e t ^ 2

def scaledUpper (e : ℝ) : ℝ :=
  ∫ t in -Real.pi..Real.pi, (16 : ℝ) * (e ^ 6 / circleD e t ^ 3)

private theorem circleD_lower {e : ℝ} (he : 0 < e) (t : ℝ) :
    e ^ 2 ≤ circleD e t := by
  unfold circleD
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.2 (Real.cos_le_one t)))

private theorem circleD_pos {e : ℝ} (he : 0 < e) (t : ℝ) :
    0 < circleD e t := lt_of_lt_of_le (by positivity) (circleD_lower he t)

private theorem circleD_cont (e : ℝ) : Continuous (circleD e) := by
  unfold circleD
  fun_prop

private theorem trace_cont {e : ℝ} (he : 0 < e) : Continuous (trace e) := by
  unfold trace
  exact ((circleD_cont e).pow 2).inv₀ (fun t => pow_ne_zero _ (circleD_pos he t).ne')

private theorem arc_integral_le {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {a b c d : ℝ} (hab : a ≤ b) (_hbc : b ≤ c) (hcd : c ≤ d) :
    (∫ t in b..c, f t) ≤ ∫ t in a..d, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a c) (hf.intervalIntegrable c d),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)]
  linarith [intervalIntegral.integral_nonneg_of_forall (μ := volume) hab hn,
    intervalIntegral.integral_nonneg_of_forall (μ := volume) hcd hn]

private def meanConstant : ℝ := 1 / (18 * Real.pi)

private theorem meanConstant_pos : 0 < meanConstant := by
  unfold meanConstant
  positivity

private theorem near_trace_bound {e t : ℝ} (he : 0 < e) (hle : e ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) e) :
    (9 * e ^ 4)⁻¹ ≤ trace e t := by
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht' : t ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
  have hD : circleD e t ≤ 3 * e ^ 2 := by
    unfold circleD
    have h1 := mul_le_mul_of_nonneg_left
      (show 1 - Real.cos t ≤ t ^ 2 / 2 by linarith) (show 0 ≤ 2 * (1 + e) by positivity)
    have h2 := mul_le_mul_of_nonneg_left ht' (show 0 ≤ 1 + e by positivity)
    have h3 := mul_le_mul_of_nonneg_right hle (sq_nonneg e)
    nlinarith
  unfold trace
  apply inv_anti₀ (pow_pos (circleD_pos he t) 2)
  nlinarith [mul_nonneg (show 0 ≤ 3 * e ^ 2 - circleD e t by linarith)
    (show 0 ≤ 3 * e ^ 2 + circleD e t by linarith [circleD_pos he t])]

private theorem mean_lower {e : ℝ} (he : 0 < e) (hle : e ≤ 1) :
    meanConstant / e ^ 3 ≤ circleMean e := by
  have hh : e ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hr : e * (9 * e ^ 4)⁻¹ ≤ ∫ t in (0 : ℝ)..e, trace e t := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) he.le
      ((continuous_const (y := (9 * e ^ 4)⁻¹)).intervalIntegrable 0 e)
      ((trace_cont he).intervalIntegrable 0 e) (fun t ht => near_trace_bound he hle ht)
    rw [intervalIntegral.integral_const] at hm
    simpa only [sub_zero, smul_eq_mul] using hm
  have hm := hr.trans <| arc_integral_le (a := -Real.pi) (trace_cont he)
    (fun t => by unfold trace; positivity) (by linarith [Real.pi_pos]) he.le hh
  have hpio : 0 < 2 * Real.pi := by positivity
  apply (le_div_iff₀ hpio).2
  have he0 := he.ne'
  have hp0 := Real.pi_ne_zero
  calc
    meanConstant / e ^ 3 * (2 * Real.pi) = e * (9 * e ^ 4)⁻¹ := by
      unfold meanConstant
      field_simp <;> norm_num
    _ ≤ _ := hm

private theorem far_D {e t : ℝ} (he : 0 < e) (ht : t ∈ Icc (Real.pi / 2) Real.pi) :
    2 ≤ circleD e t := by
  have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])
  unfold circleD
  nlinarith [mul_nonneg he.le (neg_nonneg.2 hcos), sq_nonneg e]

private theorem scaledLeft_lower {e : ℝ} (he : 0 < e) (hle : e ≤ 1)
    (hk : 1 ≤ circleMean e) :
    Real.pi / 2 * meanConstant ^ 2 ≤ scaledLeft e := by
  have hcont : Continuous (fun t => (trace e t - circleMean e) ^ 2 * circleD e t ^ 2) := by
    exact (((trace_cont he).sub continuous_const).pow 2).mul ((circleD_cont e).pow 2)
  have hinter : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hfar : (Real.pi / 2) * circleMean e ^ 2 ≤
      ∫ t in Real.pi / 2..Real.pi, (trace e t - circleMean e) ^ 2 * circleD e t ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hinter
      ((continuous_const (y := circleMean e ^ 2)).intervalIntegrable (Real.pi / 2) Real.pi)
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)
      (fun t ht => show circleMean e ^ 2 ≤
          (trace e t - circleMean e) ^ 2 * circleD e t ^ 2 by
        have hD := far_D he ht
        have hT : trace e t ≤ 1 / 4 := by
          unfold trace
          exact (inv_anti₀ (by norm_num : (0 : ℝ) < 4) (by nlinarith)).trans_eq (by norm_num)
        have hh : circleMean e / 2 ≤ circleMean e - trace e t := by linarith
        have hh' : (circleMean e / 2) ^ 2 ≤ (trace e t - circleMean e) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 hh)
            (show 0 ≤ circleMean e - trace e t + circleMean e / 2 by linarith)]
        calc
          circleMean e ^ 2 = (circleMean e / 2) ^ 2 * 4 := by ring
          _ ≤ (trace e t - circleMean e) ^ 2 * circleD e t ^ 2 :=
            mul_le_mul hh' (by nlinarith) (by norm_num) (by positivity))
    convert hm using 1
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hall := hfar.trans <| arc_integral_le (a := -Real.pi) hcont
    (fun t => by positivity) (by linarith [Real.pi_pos]) hinter le_rfl
  have he3 : 0 < e ^ 3 := by positivity
  have hmk := (div_le_iff₀ he3).1 (mean_lower he hle)
  have hsq : meanConstant ^ 2 ≤ (circleMean e * e ^ 3) ^ 2 := by
    exact pow_le_pow_left₀ meanConstant_pos.le hmk 2
  unfold scaledLeft
  calc
    Real.pi / 2 * meanConstant ^ 2 ≤ Real.pi / 2 * (circleMean e * e ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = e ^ 6 * ((Real.pi / 2) * circleMean e ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hall (by positivity)

private theorem upper_tendsto : Tendsto scaledUpper (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hF :
      Tendsto (fun e : ℝ => ∫ t in -Real.pi..Real.pi, (16 : ℝ) * (e ^ 6 / circleD e t ^ 3))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _t : ℝ in -Real.pi..Real.pi, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 16) ?_ ?_ (continuous_const.intervalIntegrable _ _) ?_
    · filter_upwards [self_mem_nhdsWithin] with e he
      have he' : 0 < e := he
      have hcont := (continuous_const (y := e ^ 6)).div ((circleD_cont e).pow 3)
        (fun t => pow_ne_zero _ (circleD_pos he' t).ne')
      exact ((continuous_const (y := (16 : ℝ))).mul hcont).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with e he
      have he' : 0 < e := he
      refine Eventually.of_forall (fun t _ => ?_)
      have h := pow_le_pow_left₀ (sq_nonneg e) (circleD_lower he' t) 3
      have hd : 0 < circleD e t ^ 3 := pow_pos (circleD_pos he' t) 3
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (div_nonneg (by positivity) hd.le))]
      have h1 : e ^ 6 / circleD e t ^ 3 ≤ 1 := by
        apply (div_le_iff₀ hd).2
        convert h using 1 <;> ring
      linarith
    · have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
        change volume {t : ℝ | ¬ t ≠ 0} = 0
        simp
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hmem
      have hcos : Real.cos t ≠ 1 := by
        intro hh
        exact ht ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hmem.1, Real.pi_pos])
          (by linarith [hmem.2, Real.pi_pos])).1 hh)
      have hd : circleD 0 t ≠ 0 := by
        unfold circleD
        intro hh
        exact hcos (by linarith)
      have hc : ContinuousAt (fun e : ℝ => circleD e t) 0 := by
        unfold circleD
        fun_prop
      have hv : ContinuousAt (fun e : ℝ => 16 * (e ^ 6 / circleD e t ^ 3)) 0 :=
        continuousAt_const.mul ((continuousAt_id.pow 6).div (hc.pow 3) (pow_ne_zero _ hd))
      have hz : Tendsto (fun e : ℝ => 16 * (e ^ 6 / circleD e t ^ 3))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hv.tendsto.mono_left nhdsWithin_le_nhds
      exact hz
  unfold scaledUpper
  simpa only [intervalIntegral.integral_zero] using hF

theorem unbounded_circle_ratio (C : ℝ) (_hC : 0 ≤ C) :
    ∃ e ∈ Ioc (0 : ℝ) 1, C * scaledUpper e < scaledLeft e := by
  let K := Real.pi / 2 * meanConstant ^ 2
  have hK : 0 < K := by
    dsimp [K]
    have := meanConstant_pos
    positivity
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), C * scaledUpper e < K := by
    have hconst : Tendsto (fun _ : ℝ => C) (𝓝[>] (0 : ℝ)) (𝓝 C) := tendsto_const_nhds
    have hh : Tendsto (fun e => C * scaledUpper e) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hconst.mul upper_tendsto
    exact hh.eventually (gt_mem_nhds (by simpa using hK))
  have he3 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e ^ 3 < meanConstant := by
    exact ((continuous_pow 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using meanConstant_pos))
  have h1 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < 1 := by
    exact nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, hp, hc, hpow, hle⟩ := (hpos.and
    (hsmall.and (he3.and h1))).exists
  have he : 0 < e := hp
  have hk : 1 ≤ circleMean e := by
    apply le_trans _ (mean_lower he hle.le)
    apply (le_div_iff₀ (by positivity : 0 < e ^ 3)).2
    simpa using hpow.le
  exact ⟨e, ⟨he, hle.le⟩, hc.trans_le (scaledLeft_lower he hle.le hk)⟩

end

end Slot4.MO438801


open MeasureTheory Set Metric Complex
open scoped Real Interval

namespace Slot4.MO438801

abbrev UnitCircle := Metric.sphere (0 : ℂ) 1

noncomputable def unitAngle (t : ℝ) : UnitCircle :=
  ⟨circleMap 0 1 t, Metric.mem_sphere.2 (by simp [dist_eq_norm])⟩

theorem unitAngle_re (t : ℝ) : (unitAngle t : ℂ).re = Real.cos t := by
  change (circleMap 0 1 t).re = Real.cos t
  simpa only [one_mul] using circleMap_zero_re 1 t

theorem unitAngle_im (t : ℝ) : (unitAngle t : ℂ).im = Real.sin t := by
  change (circleMap 0 1 t).im = Real.sin t
  simpa only [one_mul] using circleMap_zero_im 1 t

theorem unitAngle_ambient_speed (t : ℝ) :
    ‖deriv (fun θ => (unitAngle θ : ℂ)) t‖ = 1 := by
  change ‖deriv (circleMap 0 1) t‖ = 1
  rw [deriv_circleMap]
  simp

theorem unitAngle_injOn : (Ioc (-Real.pi) Real.pi).InjOn unitAngle := by
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hlen : |(-Real.pi) - Real.pi| ≤ 2 * Real.pi := by
    rw [abs_of_nonpos (by linarith [Real.pi_pos] : -Real.pi - Real.pi ≤ 0)]
    linarith
  have h := injOn_circleMap_of_abs_sub_le (c := (0 : ℂ)) (R := (1 : ℝ))
    (by norm_num) hlen
  rw [uIoc_of_le hab] at h
  intro x hx y hy hxy
  exact h hx hy (congrArg Subtype.val hxy)

theorem unitAngle_covers : unitAngle '' Ioc (-Real.pi) Real.pi = univ := by
  have hc : (circleMap (0 : ℂ) (1 : ℝ)) '' Ioc (-Real.pi) Real.pi =
      Metric.sphere (0 : ℂ) 1 := by
    have h := (periodic_circleMap (0 : ℂ) (1 : ℝ)).image_Ioc Real.two_pi_pos (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, range_circleMap, abs_one] at h
    exact h
  apply eq_univ_of_forall
  intro z
  obtain ⟨t, ht, htz⟩ := hc.ge z.property
  exact ⟨t, ht, Subtype.ext htz⟩

theorem unitAngle_continuous : Continuous unitAngle :=
  (continuous_circleMap 0 1).subtype_mk _

/-- Arc length on the unit circle obtained by one traversal of its unit-speed parametrization. -/
noncomputable def unitArcLength : Measure UnitCircle :=
  Measure.map unitAngle (volume.restrict (Ioc (-Real.pi) Real.pi))

theorem integral_unitArcLength (f : UnitCircle → ℝ) (hf : Continuous f) :
    (∫ z, f z ∂unitArcLength) = ∫ t in -Real.pi..Real.pi, f (unitAngle t) := by
  unfold unitArcLength
  rw [integral_map_of_stronglyMeasurable unitAngle_continuous.measurable hf.stronglyMeasurable,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

theorem unitArcLength_total :
    (∫ _z, (1 : ℝ) ∂unitArcLength) = 2 * Real.pi := by
  rw [integral_unitArcLength _ continuous_const]
  simp [two_mul]

theorem unitAngle_velocity (t : ℝ) :
    deriv (fun θ => (unitAngle θ : ℂ)) t = (unitAngle t : ℂ) * Complex.I := by
  exact deriv_circleMap 0 1 t

theorem unitCircle_re (t : ℝ) : (circleMap 0 1 t).re = Real.cos t := unitAngle_re t

theorem unitCircle_im (t : ℝ) : (circleMap 0 1 t).im = Real.sin t := unitAngle_im t

theorem unitCircle_speed (t : ℝ) : ‖deriv (circleMap 0 1) t‖ = 1 := unitAngle_ambient_speed t

theorem unitCircle_range :
    (circleMap (0 : ℂ) (1 : ℝ)) '' Ioc (-Real.pi) Real.pi = Metric.sphere (0 : ℂ) 1 := by
  have h := (periodic_circleMap (0 : ℂ) (1 : ℝ)).image_Ioc Real.two_pi_pos (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, range_circleMap, abs_one] at h
  exact h

/-- Arclength on the ambient complex plane, supported on its unit circle. -/
noncomputable def sphereArcLength : Measure ℂ :=
  Measure.map (circleMap 0 1) (volume.restrict (Ioc (-Real.pi) Real.pi))

theorem integral_sphereArcLength (f : ℂ → ℝ)
    (hf : AEStronglyMeasurable f sphereArcLength) :
    (∫ z, f z ∂sphereArcLength) = ∫ t in -Real.pi..Real.pi, f (circleMap 0 1 t) := by
  unfold sphereArcLength at hf ⊢
  rw [integral_map (measurable_circleMap 0 1).aemeasurable hf,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

end Slot4.MO438801

open MeasureTheory Set Filter Real
open scoped Topology

namespace Slot4.MO438801

noncomputable section

open OMA.S_mo_438801

theorem surfaceIntegral_eq_sphereArcLength (f : ℂ → ℝ)
    (hf : AEStronglyMeasurable f sphereArcLength) :
    surfaceIntegral f = ∫ z, f z ∂sphereArcLength := by
  rw [integral_sphereArcLength f hf]
  simp only [surfaceIntegral, unitCircle_speed, mul_one]

theorem cartesian_disk_eq_complex (z : ℂ) :
    z.re ^ 2 + z.im ^ 2 ≤ 1 ↔ z ∈ Metric.closedBall (0 : ℂ) 1 := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [← hn, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    by_contra! hn'
    nlinarith [mul_pos (sub_pos.2 hn') (show 0 < ‖z‖ + 1 by positivity)]
  · intro h
    simpa using pow_le_pow_left₀ (norm_nonneg z) h 2

private theorem disk_member {a x y : ℝ} (ha : 1 < a) (h : x ^ 2 + y ^ 2 ≤ 1) :
    x < a := by
  have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hx' : x ≤ 1 := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.2 hn) (show 0 < x + 1 by linarith)]
  exact hx'.trans_lt ha

private theorem radial_isPHarmonic {e : ℝ} (he : 0 < e) :
    isPHarmonicNearDisk (potential (1 + e)) := by
  let a : ℝ := 1 + e
  refine ⟨{z : ℝ × ℝ | z.1 < a}, isOpen_lt continuous_fst continuous_const,
    fun x y h => disk_member (by dsimp [a]; linarith) h, ?_, ?_⟩
  · intro z hz
    exact (potential_smooth_at a z.1 z.2 (distanceSq_pos (Or.inl (ne_of_lt hz)))).contDiffWithinAt
  · intro x y hxy
    exact divergence_eq_zero a x y (distanceSq_pos (Or.inl (ne_of_lt hxy)))

private theorem circleSq {e : ℝ} (t : ℝ) :
    distanceSq (1 + e) (Real.cos t) (Real.sin t) = circleD e t := by
  rw [distanceSq_eq_on_circle]
  unfold circleD
  ring

private theorem potential_trace (e t : ℝ) :
    potential (1 + e) (Real.cos t) (Real.sin t) = trace e t := by
  unfold potential trace
  rw [circleSq]

private theorem mean_eq (e : ℝ) :
    unweightedMean (potential (1 + e)) = circleMean e := by
  simp only [unweightedMean, surfaceIntegral, unitCircle_re, unitCircle_im, unitCircle_speed,
    mul_one, potential_trace, circleMean]

private def weightFactor : ℝ := (4 : ℝ) ^ ((6 : ℝ) / 5 - 2)

private theorem weightFactor_pos : 0 < weightFactor := by unfold weightFactor; positivity

private theorem weight_circle {e : ℝ} (he : 0 < e) (t : ℝ) :
    weight (potential (1 + e)) (Real.cos t) (Real.sin t) =
      weightFactor * circleD e t ^ 2 := by
  have hd : 0 < distanceSq (1 + e) (Real.cos t) (Real.sin t) := by
    rw [circleSq]
    exact circleD_pos he t
  change pWeight (1 + e) (Real.cos t) (Real.sin t) = _
  rw [pWeight_eq _ _ _ hd, circleSq]
  rfl

private theorem derivative_circle {e : ℝ} (he : 0 < e) (t : ℝ) :
    tangentDerivative (potential (1 + e)) (circleMap (0 : ℂ) 1 t) =
      -4 * (1 + e) * Real.sin t / circleD e t ^ 3 := by
  have hd : 0 < distanceSq (1 + e) (Real.cos t) (Real.sin t) := by
    rw [circleSq]
    exact circleD_pos he t
  simp only [tangentDerivative, unitCircle_re, unitCircle_im]
  change -(gradient (1 + e) (Real.cos t) (Real.sin t)).1 * Real.sin t +
    (gradient (1 + e) (Real.cos t) (Real.sin t)).2 * Real.cos t = _
  rw [← circleDerivative_eq_tangent (1 + e) t hd, circleDerivative_eq_explicit (1 + e) t hd,
    circleSq]

private theorem deviation_eq_scaled {e : ℝ} (he : 0 < e) :
    e ^ 6 * weightedDeviation (potential (1 + e)) = weightFactor * scaledLeft e := by
  simp only [weightedDeviation, surfaceIntegral, unitCircle_re, unitCircle_im, unitCircle_speed,
    mul_one, potential_trace, mean_eq, weight_circle he, scaledLeft]
  have heq (t : ℝ) :
      (trace e t - circleMean e) ^ 2 * (weightFactor * circleD e t ^ 2) =
      weightFactor * ((trace e t - circleMean e) ^ 2 * circleD e t ^ 2) := by ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem derivative_bound {e : ℝ} (he : 0 < e) (t : ℝ) :
    (-4 * (1 + e) * Real.sin t / circleD e t ^ 3) ^ 2 * circleD e t ^ 2 ≤
      16 / circleD e t ^ 3 := by
  have hd : 0 < distanceSq (1 + e) (Real.cos t) (Real.sin t) := by
    rw [circleSq]
    exact circleD_pos he t
  have h := circleDerivative_sq_le_gradNorm_sq (1 + e) t hd
  rw [circleDerivative_eq_explicit (1 + e) t hd, gradNorm_sq_eq _ _ _ hd, circleSq] at h
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg (circleD e t))).trans_eq ?_
  field_simp [(circleD_pos he t).ne']

private theorem energy_le_scaled {e : ℝ} (he : 0 < e) :
    e ^ 6 * weightedEnergy (potential (1 + e)) ≤ weightFactor * scaledUpper e := by
  let f : ℝ → ℝ := fun t => (-4 * (1 + e) * Real.sin t / circleD e t ^ 3) ^ 2 * circleD e t ^ 2
  let g : ℝ → ℝ := fun t => (16 : ℝ) / circleD e t ^ 3
  have hD := circleD_cont e
  have hDn : ∀ t, circleD e t ^ 3 ≠ 0 := fun t => pow_ne_zero _ (circleD_pos he t).ne'
  have hsin : Continuous (fun t => -4 * (1 + e) * Real.sin t) := by fun_prop
  have hf : Continuous f := ((hsin.div (hD.pow 3) hDn).pow 2).mul (hD.pow 2)
  have hg : Continuous g := continuous_const.div (hD.pow 3) hDn
  have hin := intervalIntegral.integral_mono_on (μ := volume)
    (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun t _ => derivative_bound he t)
  have hE : weightedEnergy (potential (1 + e)) =
    weightFactor * ∫ t in -Real.pi..Real.pi, f t := by
    simp only [weightedEnergy, surfaceIntegral, unitCircle_speed, mul_one, derivative_circle he,
      unitCircle_re, unitCircle_im, weight_circle he]
    have heq (t : ℝ) :
        (-4 * (1 + e) * Real.sin t / circleD e t ^ 3) ^ 2 * (weightFactor * circleD e t ^ 2) =
          weightFactor * f t := by dsimp [f]; ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul]
  have hU : scaledUpper e = e ^ 6 * ∫ t in -Real.pi..Real.pi, g t := by
    rw [← intervalIntegral.integral_const_mul]
    unfold scaledUpper
    congr 1
    funext t
    dsimp [g]
    ring
  rw [hE, hU]
  calc
    _ = (e ^ 6 * weightFactor) * ∫ t in -Real.pi..Real.pi, f t := by ring
    _ ≤ (e ^ 6 * weightFactor) * ∫ t in -Real.pi..Real.pi, g t :=
      mul_le_mul_of_nonneg_left hin (mul_nonneg (pow_nonneg he.le 6) weightFactor_pos.le)
    _ = _ := by ring

end

end Slot4.MO438801

open OMA.S_mo_438801 Slot4.MO438801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438801.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨e, he, hbad⟩ := unbounded_circle_ratio C hC
  have hbase := h (potential (1 + e)) (radial_isPHarmonic he.1)
  have hg := mul_le_mul_of_nonneg_left hbase (pow_nonneg he.1.le 6)
  have hE := mul_le_mul_of_nonneg_left (energy_le_scaled he.1) hC
  have hL := deviation_eq_scaled he.1
  have hscaled : weightFactor * scaledLeft e ≤ weightFactor * (C * scaledUpper e) := calc
    _ = e ^ 6 * weightedDeviation (potential (1 + e)) := hL.symm
    _ ≤ e ^ 6 * (C * weightedEnergy (potential (1 + e))) := hg
    _ = C * (e ^ 6 * weightedEnergy (potential (1 + e))) := by ring
    _ ≤ C * (weightFactor * scaledUpper e) := hE
    _ = _ := by ring
  exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left hbad weightFactor_pos)
