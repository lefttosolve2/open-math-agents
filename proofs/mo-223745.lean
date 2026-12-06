import OMAStatements.S_mo_223745

/-!
Take a smooth bump of unit mass at the origin. The observation function combines
half that bump with two wider translated copies having masses −2 and 3/2.
Disjoint support and planar rescaling give the required inner products exactly.
The Gaussian semigroup evaluates the heat-flow functional as pairwise averages
of (1−s) exp(−s). At times 1/16, 1 and 16 the limits as the bumps concentrate
have strict signs +, −, +. The signs persist for smooth data.

Continuity in inverse time yields the large-time coefficient for general initial
data and gives a spatial sufficient condition for the existence of a zero.
-/
section
noncomputable section
open Real Set Filter Topology

namespace OMA.S_mo_223745



def atomicTrace (t : ℝ) := 5/4 - 2*profile (1/(16*t)) + 3/2*profile (1/t)

theorem profile_le_one {s : ℝ} (hs : 0 ≤ s) : profile s ≤ 1 := by
  unfold profile
  calc
    (1-s)*exp (-s) ≤ 1*exp (-s) := by gcongr; linarith
    _ ≤ 1 := by simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)

theorem profile_lower {s : ℝ} (hs : s ≤ 1) : (1-s)^2 ≤ profile s := by
  have h := Real.add_one_le_exp (-s)
  unfold profile
  rw [pow_two]
  gcongr
  linarith

theorem trace_early : 0 < atomicTrace (1/16) := by
  have h₁ := Real.add_one_le_exp (8:ℝ)
  have h₂ : exp (16:ℝ) = exp 8 * exp 8 := by norm_num [← Real.exp_add]
  have h₃ : 81 ≤ exp (16:ℝ) := by rw [h₂]; nlinarith [sq_nonneg (exp (8:ℝ)-9)]
  norm_num [atomicTrace,profile, Real.exp_neg]
  have e := exp_pos (16:ℝ)
  field_simp
  linarith

theorem trace_middle : atomicTrace 1 < 0 := by
  have h := profile_lower (s:=1/16) (by norm_num)
  norm_num [atomicTrace, show profile 1 = 0 by norm_num [profile]] at *
  linarith

theorem trace_late : 0 < atomicTrace 16 := by
  have a := profile_lower (s:=1/16) (by norm_num)
  have b := profile_le_one (s:=1/256) (by norm_num)
  norm_num [atomicTrace] at *
  linarith

/-- Strict signs persist for small positive smoothing radii. -/
theorem smoothed_two_crossings {F : ℝ → ℝ → ℝ}
    (limF : ∀ t > 0, Tendsto (fun r ↦ F r t) (𝓝[>] 0) (𝓝 (atomicTrace t)))
    (continuousF : ∀ r > 0, ContinuousOn (F r) (Ioi 0)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ t₁ ∈ Ioo (1/16:ℝ) 1, ∃ t₂ ∈ Ioo (1:ℝ) 16,
      F r t₁ = 0 ∧ F r t₂ = 0 := by
  filter_upwards [self_mem_nhdsWithin, (limF (1/16) (by norm_num)).eventually_const_lt trace_early,
    (limF 1 (by norm_num)).eventually_lt_const trace_middle,
    (limF 16 (by norm_num)).eventually_const_lt trace_late] with r hr he hm hl
  have h := continuousF r hr
  obtain ⟨a,ha,za⟩ := intermediate_value_Ioo' (by norm_num : (1/16:ℝ) ≤ 1)
    (h.mono (fun x hx ↦ lt_of_lt_of_le (by norm_num) hx.1)) (show 0 ∈ Ioo (F r 1) (F r (1/16)) from ⟨hm,he⟩)
  obtain ⟨b,hb,zb⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 16)
    (h.mono (fun x hx ↦ lt_of_lt_of_le (by norm_num) hx.1)) (show 0 ∈ Ioo (F r 1) (F r 16) from ⟨hm,hl⟩)
  exact ⟨a,ha,b,hb,za,zb⟩

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace OMA.S_mo_223745



/-- A point in the packet centered at (d,0), minus a point in the initial packet. -/
def rad (d k r : ℝ) (z : Plane × Plane) : ℝ :=
  (d+r*(k*z.1.1-z.2.1))^2 + (r*(k*z.1.2-z.2.2))^2

theorem norm_profile {s : ℝ} (hs : 0 ≤ s) : ‖profile s‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_,profile_le_one hs⟩
  have h := Real.add_one_le_exp s
  unfold profile
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos s)]
  linarith

def packet (μ : Measure (Plane × Plane)) (d k r t : ℝ) : ℝ :=
  ∫ z, profile (rad d k r z / (4*t)) ∂μ

theorem packet_cont (μ : Measure (Plane × Plane)) [IsProbabilityMeasure μ]
    (d k : ℝ) (x : ℝ × ℝ) (ht : 0 < x.2) :
    ContinuousAt (fun y : ℝ × ℝ ↦ packet μ d k y.1 y.2) x := by
  unfold packet
  apply continuousAt_of_dominated (bound:=fun _ ↦ 1)
  · filter_upwards with y using Continuous.aestronglyMeasurable (by unfold profile rad; fun_prop)
  · filter_upwards [continuous_snd.continuousAt.eventually_const_lt ht] with y hy
    exact ae_of_all _ fun z ↦ norm_profile (div_nonneg (by unfold rad; positivity) (by positivity))
  · exact integrable_const _
  · apply ae_of_all
    intro z
    unfold profile rad
    fun_prop (disch := positivity)

theorem packet_zero (μ : Measure (Plane × Plane)) [IsProbabilityMeasure μ] (d k t : ℝ) :
    packet μ d k 0 t = profile (d^2/(4*t)) := by simp [packet,rad]

def packetTrace (μ : Measure (Plane × Plane)) (r t : ℝ) :=
  3/2 * packet μ 0 1 r t - 2 * packet μ (1/2) 5 r t
  + 3/2 * packet μ 2 5 r t - 1/4 * packet μ 0 1 r (2*t)

theorem packetTrace_cont (μ : Measure (Plane × Plane)) [IsProbabilityMeasure μ]
    (x : ℝ × ℝ) (ht : 0 < x.2) :
    ContinuousAt (fun y : ℝ × ℝ ↦ packetTrace μ y.1 y.2) x := by
  unfold packetTrace
  have h (d k : ℝ) := packet_cont μ d k x ht
  have h' : ContinuousAt (fun y : ℝ × ℝ ↦ packet μ 0 1 y.1 (2*y.2)) x :=
    (packet_cont μ 0 1 (x.1,2*x.2) (by dsimp; positivity)).comp (f := fun y : ℝ × ℝ ↦ (y.1,2*y.2))
      (show ContinuousAt (fun y : ℝ × ℝ ↦ (y.1,2*y.2)) x by fun_prop)
  exact (((continuousAt_const.mul (h 0 1)).sub
    (continuousAt_const.mul (h (1/2) 5))).add (continuousAt_const.mul (h 2 5))).sub
      (continuousAt_const.mul h')

theorem packetTrace_zero (μ : Measure (Plane × Plane)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) : packetTrace μ 0 t = atomicTrace t := by
  simp only [packetTrace,atomicTrace,packet_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
  rw [show profile 0 = 1 by norm_num [profile]]
  rw [show (1/2:ℝ)^2/(4*t) = 1/(16*t) by field_simp; ring,
    show (2:ℝ)^2/(4*t) = 1/t by field_simp; ring]
  ring

theorem packet_zeros (μ : Measure (Plane × Plane)) [IsProbabilityMeasure μ] :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ t₁ ∈ Ioo (1/16:ℝ) 1, ∃ t₂ ∈ Ioo (1:ℝ) 16,
      packetTrace μ r t₁ = 0 ∧ packetTrace μ r t₂ = 0 := by
  apply smoothed_two_crossings
  · intro t ht
    rw [← packetTrace_zero μ ht]
    exact ((packetTrace_cont μ (0,t) ht).comp (f := fun s : ℝ ↦ (s,t))
      (show ContinuousAt (fun s : ℝ ↦ (s,t)) 0 by fun_prop)).continuousWithinAt
  · intro r _ t ht
    exact ((packetTrace_cont μ (r,t) ht).comp (f := fun v : ℝ ↦ (r,v))
      (show ContinuousAt (fun v : ℝ ↦ (r,v)) t by fun_prop)).continuousWithinAt

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745

def bump : ContDiffBump (0 : Plane) := ⟨1/2,1,by norm_num,by norm_num⟩
def rho : Plane → ℝ := bump.normed volume
def center (d : ℝ) : Plane := (d,0)
def place (d s : ℝ) (x : Plane) : Plane := center d + s • x
def unplace (d s : ℝ) (x : Plane) : Plane := s⁻¹ • (x-center d)
def density (d s : ℝ) (x : Plane) := (s^2)⁻¹ * rho (unplace d s x)

theorem rho_smooth : ContDiff ℝ (⊤ : ℕ∞) rho := bump.contDiff_normed
theorem rho_compact : HasCompactSupport rho := bump.hasCompactSupport_normed
theorem rho_mass : ∫ x, rho x = 1 := bump.integral_normed
theorem rho_nonneg (x : Plane) : 0 ≤ rho x := bump.nonneg_normed x

theorem density_smooth (d s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (density d s) := by
  unfold density unplace
  exact contDiff_const.mul (rho_smooth.comp (by fun_prop))

theorem density_ball {d s : ℝ} (hs : 0 < s) {x : Plane} (hx : density d s x ≠ 0) :
    ‖x-center d‖ < s := by
  have hn : rho (unplace d s x) ≠ 0 := (mul_ne_zero_iff.mp hx).2
  have hn' : unplace d s x ∈ Function.support (bump.normed volume) := hn
  rw [bump.support_normed_eq,Metric.mem_ball,dist_zero_right] at hn'
  change ‖s⁻¹ • (x-center d)‖ < 1 at hn'
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div] at hn'
  simpa using (div_lt_iff₀ hs).mp hn'

theorem density_compact (d : ℝ) {s : ℝ} (hs : 0 < s) : HasCompactSupport (density d s) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (center d) s)
  exact fun x hx ↦ (show dist x (center d) < s from by
    simpa [dist_eq_norm] using density_ball hs hx).le

theorem density_nonneg (d s : ℝ) (x : Plane) : 0 ≤ density d s x :=
  mul_nonneg (by positivity) (rho_nonneg _)

theorem coord_integral (f : Plane → ℝ) (d : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x, f (unplace d s x) = s^2 * ∫ x, f x := by
  rw [show (fun x ↦ f (unplace d s x)) = (fun x ↦ (fun y : Plane ↦ f (s⁻¹ • y)) (x-center d)) from rfl,
    integral_sub_right_eq_self (fun y : Plane ↦ f (s⁻¹ • y)) (center d), Measure.integral_comp_inv_smul_of_nonneg volume f hs.le]
  simp [Plane,Module.finrank_prod,smul_eq_mul]

theorem place_unplace (d : ℝ) {s : ℝ} (hs : 0 < s) (x : Plane) :
    place d s (unplace d s x) = x := by
  simp [place,unplace,smul_smul,hs.ne',add_comm]

theorem unplace_place (d : ℝ) {s : ℝ} (hs : 0 < s) (x : Plane) :
    unplace d s (place d s x) = x := by
  simp [place,unplace,smul_smul,hs.ne',add_comm]

theorem density_integral (d : ℝ) {s : ℝ} (hs : 0 < s) (f : Plane → ℝ) :
    ∫ x, density d s x * f x = ∫ y, rho y * f (place d s y) := by
  calc
    _ = (s^2)⁻¹ * ∫ x, (fun y ↦ rho y * f (place d s y)) (unplace d s x) := by
      rw [← integral_const_mul]
      congr 1
      ext x
      simp [density,place_unplace d hs,mul_assoc]
    _ = _ := by rw [coord_integral (fun y ↦ rho y * f (place d s y)) d hs]; field_simp

theorem density_mass (d : ℝ) {s : ℝ} (hs : 0 < s) : ∫ x, density d s x = 1 := by
  simpa [rho_mass] using density_integral d hs (fun _ ↦ 1)

theorem density_energy (d : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x, (density d s x)^2 = (s^2)⁻¹ * ∫ x, (rho x)^2 := by
  simpa [pow_two, density, unplace_place d hs, mul_left_comm,
    ← integral_const_mul] using density_integral d hs (density d s)

theorem rho_energy_pos : 0 < ∫ x, (rho x)^2 := by
  have hn : rho 0 ≠ 0 := by
    change 0 ∈ Function.support (bump.normed volume)
    rw [bump.support_normed_eq,Metric.mem_ball,dist_self]
    exact bump.rOut_pos
  have hc := rho_smooth.continuous.pow 2
  apply integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (by simpa [pow_two] using rho_compact.mul_left (f := rho)))
    (fun x ↦ sq_nonneg _) (pow_ne_zero 2 hn)

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745

def initial (r : ℝ) := density 0 r
def observation (r : ℝ) (x : Plane) :=
  (1/2)*density 0 r x - 2 * density (1/2) (5*r) x + (3/2)*density 2 (5*r) x

theorem observation_smooth (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (observation r) :=
  ((contDiff_const.mul (density_smooth 0 r)).sub (contDiff_const.mul
    (density_smooth (1/2) (5*r)))).add (contDiff_const.mul (density_smooth 2 (5*r)))

theorem observation_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (observation r) := by
  have hs : 0 < 5*r := by positivity
  apply HasCompactSupport.add
  · exact (HasCompactSupport.mul_left (f:=fun _ ↦ (1/2:ℝ)) (density_compact 0 hr)).sub
      (HasCompactSupport.mul_left (f:=fun _ ↦ (2:ℝ)) (density_compact (1/2) hs))
  · exact HasCompactSupport.mul_left (f:=fun _ ↦ (3/2:ℝ)) (density_compact 2 hs)

theorem density_int (d : ℝ) {s : ℝ} (hs : 0 < s) : Integrable (density d s) :=
  (density_smooth d s).continuous.integrable_of_hasCompactSupport (density_compact d hs)

theorem density_sq_int (d : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x ↦ (density d s x)^2) :=
  ((density_smooth d s).continuous.pow 2).integrable_of_hasCompactSupport
    (by simpa [pow_two] using (density_compact d hs).mul_left (f:=density d s))

theorem observation_zero_mean {r : ℝ} (hr : 0 < r) : ∫ x, observation r x = 0 := by
  have hs : 0 < 5*r := by positivity
  have a := (density_int 0 hr).const_mul (1/2)
  have b := (density_int (1/2) hs).const_mul 2
  have c := (density_int 2 hs).const_mul (3/2)
  unfold observation
  rw [integral_add (f:=fun x ↦ (1/2)*density 0 r x - 2*density (1/2) (5*r) x) (a.sub b) c]
  simp only [integral_sub a b,
    integral_const_mul,density_mass _ hr,density_mass _ hs]
  norm_num

theorem separate {d e s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : d+s ≤ e-t)
    (x : Plane) : density d s x * density e t x = 0 := by
  by_contra hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  have ha' := lt_of_le_of_lt (norm_fst_le (x-center d)) (density_ball hs ha)
  have hb' := lt_of_le_of_lt (norm_fst_le (x-center e)) (density_ball ht hb)
  change |x.1-d| < s at ha'
  change |x.1-e| < t at hb'
  obtain ⟨_,ha''⟩ := abs_lt.mp ha'
  obtain ⟨hb'',_⟩ := abs_lt.mp hb'
  linarith

theorem disjoint_three {r : ℝ} (hr : 0 < r) (hsmall : r < 1/16) (x : Plane) :
    density 0 r x * density (1/2) (5*r) x = 0 ∧
    density 0 r x * density 2 (5*r) x = 0 ∧
    density (1/2) (5*r) x * density 2 (5*r) x = 0 :=
  ⟨separate hr (by positivity) (by linarith) x,
   separate hr (by positivity) (by linarith) x,
   separate (by positivity) (by positivity) (by linarith) x⟩

theorem mixed_energy {r : ℝ} (hr : 0 < r) (hsmall : r < 1/16) :
    ∫ x, observation r x * initial r x = 1/2 * (r^2)⁻¹ * ∫ x, (rho x)^2 := by
  have eq (x : Plane) : observation r x * initial r x = 1/2 * (density 0 r x)^2 := by
    obtain ⟨p,q,_⟩ := disjoint_three hr hsmall x
    unfold observation initial
    linarith only [p,q]
  simp only [eq,integral_const_mul,density_energy _ hr]
  ring

theorem observation_energy {r : ℝ} (hr : 0 < r) (hsmall : r < 1/16) :
    ∫ x, (observation r x)^2 = 1/2 * (r^2)⁻¹ * ∫ x, (rho x)^2 := by
  have hs : 0 < 5*r := by positivity
  have eq (x : Plane) : (observation r x)^2 =
      1/4 * (density 0 r x)^2 + 4 * (density (1/2) (5*r) x)^2 +
      9/4 * (density 2 (5*r) x)^2 := by
    obtain ⟨p,q,v⟩ := disjoint_three hr hsmall x
    unfold observation
    linarith only [p,q,v]
  have a := (density_sq_int 0 hr).const_mul (1/4)
  have b := (density_sq_int (1/2) hs).const_mul 4
  have c := (density_sq_int 2 hs).const_mul (9/4)
  simp only [eq]
  rw [integral_add (f:= fun x ↦ 1/4*(density 0 r x)^2 + 4*(density (1/2) (5*r) x)^2) (a.add b) c]
  simp only [integral_add a b,integral_const_mul,
    density_energy _ hr,density_energy _ hs]
  field_simp
  <;> ring

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745


def gauss (c : ℝ) (x : Plane) := exp (-c*square x)

def heatDt (t : ℝ) (x : Plane) := -(4*π*t^2)⁻¹ * profile (square x/(4*t))

theorem gauss_factor (c : ℝ) (x : Plane) :
    gauss c x = exp (-c*x.1^2)*exp (-c*x.2^2) := by
  rw [gauss,square,← Real.exp_add]
  congr 1
  ring

theorem gauss_int {c : ℝ} (hc : 0 < c) : Integrable (gauss c) := by
  simp only [show gauss c = fun x ↦ exp (-c*x.1^2)*exp (-c*x.2^2) from funext (gauss_factor c)]
  exact (integrable_exp_neg_mul_sq hc).mul_prod (integrable_exp_neg_mul_sq hc)

theorem gauss_mass {c : ℝ} (hc : 0 < c) : ∫ x, gauss c x = π / c := by
  have h := integral_prod_mul (μ:= (volume : Measure ℝ)) (ν:=(volume : Measure ℝ))
    (fun x : ℝ ↦ exp (-c*x^2)) (fun x : ℝ ↦ exp (-c*x^2))
  simp only [gauss_factor]
  rw [show (∫ x : Plane, exp (-c*x.1^2)*exp (-c*x.2^2)) = _ from h,
    integral_gaussian,← pow_two,Real.sq_sqrt (by positivity)]

theorem heatK_gauss (t : ℝ) (x : Plane) : heatK t x = (4*π*t)⁻¹ * gauss (1/(4*t)) x := by
  unfold heatK gauss
  congr 2
  ring

theorem heatK_int {t : ℝ} (ht : 0 < t) : Integrable (heatK t) := by
  simp only [show heatK t = _ from funext (heatK_gauss t)]
  exact (gauss_int (by positivity : 0 < 1/(4*t))).const_mul _

theorem heatK_mass {t : ℝ} (ht : 0 < t) : ∫ x, heatK t x = 1 := by
  simp only [heatK_gauss,integral_const_mul,gauss_mass (by positivity : 0 < 1/(4*t))]
  field_simp [pi_ne_zero]

theorem heatK_pos {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < heatK t x := by unfold heatK; positivity

theorem heatK_le {t : ℝ} (ht : 0 < t) (x : Plane) : heatK t x ≤ (4*π*t)⁻¹ := by
  unfold heatK
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold square; positivity)) (by positivity)

theorem heatDt_bound {t : ℝ} (ht : 0 < t) (x : Plane) :
    ‖heatDt t x‖ ≤ (4*π*t^2)⁻¹ := by
  have h := norm_profile (div_nonneg (show 0 ≤ square x by unfold square; positivity)
    (by positivity : 0 ≤ 4*t))
  unfold heatDt
  rw [norm_mul,norm_neg, Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (4*π*t^2)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) h

theorem heatK_deriv {t : ℝ} (ht : 0 < t) (x : Plane) :
    HasDerivAt (fun s ↦ heatK s x) (heatDt t x) t := by
  have hd := ((((hasDerivAt_id t).const_mul (4*π)).inv (by simpa using
      (show (4*π)*t ≠ 0 by positivity)))).mul
    (((hasDerivAt_const t (-(square x))).div ((hasDerivAt_id t).const_mul 4)
      (by simpa using (show 4*t ≠ 0 by positivity))).exp)
  convert hd using 1 <;> try rfl
  unfold heatDt profile
  simp only [id_eq,Pi.inv_apply,Pi.div_apply,Pi.mul_apply,neg_div]
  field_simp [ht.ne',pi_ne_zero]
  ring

def midpoint (t s : ℝ) (y z : Plane) : Plane :=
  ((s*y.1+t*z.1)/(t+s),(s*y.2+t*z.2)/(t+s))

theorem square_complete {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y z : Plane) :
    -(square (x-y))/(4*t) + -(square (x-z))/(4*s) =
    -((t+s)/(4*t*s))*square (x-midpoint t s y z) - square (y-z)/(4*(t+s)) := by
  unfold midpoint square
  simp only [Prod.fst_sub,Prod.snd_sub]
  field_simp [ht.ne',hs.ne',(add_pos ht hs).ne']
  ring

theorem heatK_pair {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (y z : Plane) :
    ∫ x, heatK t (x-y) * heatK s (x-z) = heatK (t+s) (y-z) := by
  have hc : 0 < (t+s)/(4*t*s) := by positivity
  have e (x : Plane) : heatK t (x-y) * heatK s (x-z) =
      ((4*π*t)⁻¹*(4*π*s)⁻¹*exp (-(square (y-z))/(4*(t+s)))) *
      gauss ((t+s)/(4*t*s)) (x-midpoint t s y z) := by
    unfold heatK gauss
    rw [show ∀ a b c d : ℝ, (a*b)*(c*d) = a*c*(b*d) by intros; ring,
      ← Real.exp_add,square_complete ht hs,sub_eq_add_neg,Real.exp_add]
    rw [neg_div]
    ring
  simp only [e,integral_const_mul,integral_sub_right_eq_self,gauss_mass hc]
  unfold heatK
  field_simp [ht.ne',hs.ne',(add_pos ht hs).ne',pi_ne_zero]

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745

theorem heatK_cont_space (t : ℝ) : Continuous (heatK t) := by unfold heatK square; fun_prop
theorem heatDt_cont_space (t : ℝ) : Continuous (heatDt t) := by unfold heatDt profile square; fun_prop

theorem heatK_weighted_deriv {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (w : A → ℝ) (hw : Integrable w μ) (δ : A → Plane) (hδ : Measurable δ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ z, w z * heatK s (δ z) ∂μ)
      (∫ z, w z * heatDt t (δ z) ∂μ) t := by
  have hl : 0 < t/2 := by linarith
  have mK (s : ℝ) := hw.aestronglyMeasurable.mul (((heatK_cont_space s).measurable.comp hδ).aestronglyMeasurable)
  have mD (s : ℝ) := hw.aestronglyMeasurable.mul (((heatDt_cont_space s).measurable.comp hδ).aestronglyMeasurable)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun v z ↦ w z * heatK v (δ z)) (F':=fun v z ↦ w z * heatDt v (δ z))
    (bound:=fun z ↦ ‖w z‖*(4*π*(t/2)^2)⁻¹)
    (Ioi_mem_nhds (show t/2 < t by linarith))
    (Eventually.of_forall mK) _ (mD t) _ (hw.norm.mul_const _)
    (ae_of_all _ fun z s hs ↦ (heatK_deriv (lt_trans hl hs) (δ z)).const_mul (w z))).2
  · apply (hw.norm.mul_const (4*π*t)⁻¹).mono' (mK t)
    exact ae_of_all _ fun z ↦ by
      change ‖w z * heatK t (δ z)‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs (heatK _ _),abs_of_pos (heatK_pos ht _)]
      exact mul_le_mul_of_nonneg_left (heatK_le ht _) (norm_nonneg _)
  · apply ae_of_all
    intro z s hs
    have hs' : t/2 < s := hs
    have hp : 0 < s := hl.trans hs'
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (heatDt_bound hp _).trans ?_
    apply inv_anti₀ (by positivity : 0 < 4*π*(t/2)^2)
    gcongr

theorem heatK_pair_Dt {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (y z : Plane) :
    ∫ x, heatK t (x-y) * heatDt s (x-z) = heatDt (t+s) (y-z) := by
  have H := heatK_weighted_deriv volume (fun x ↦ heatK t (x-y))
    ((heatK_int ht).comp_sub_right y) (fun x ↦ x-z) (by fun_prop) hs
  have G : HasDerivAt (fun r ↦ heatK (t+r) (y-z)) (heatDt (t+s) (y-z)) s := by
    simpa [Function.comp_def] using (heatK_deriv (add_pos ht hs) (y-z)).comp s ((hasDerivAt_id s).const_add t)
  apply H.unique
  apply G.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with r hr using heatK_pair ht hr y z

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745

def evolve (μ : Measure Plane) (t : ℝ) (x : Plane) := ∫ y, heatK t (x-y) ∂μ
def velocity (μ : Measure Plane) (t : ℝ) (x : Plane) := ∫ y, heatDt t (x-y) ∂μ

theorem evolve_deriv (μ : Measure Plane) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) (x : Plane) :
    HasDerivAt (fun s ↦ evolve μ s x) (velocity μ t x) t := by
  simpa [evolve,velocity] using heatK_weighted_deriv μ (fun _ ↦ 1) (integrable_const 1)
    (fun y ↦ x-y) (by fun_prop) ht

theorem correlation_integrable (μ : Measure Plane) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ evolve μ t x * velocity μ t x) ∧
    ∫ x, evolve μ t x * velocity μ t x =
      ∫ v : Plane × Plane, heatDt (2*t) (v.1-v.2) ∂μ.prod μ := by
  let F (v : Plane × (Plane × Plane)) := heatK t (v.1-v.2.1) * heatDt t (v.1-v.2.2)
  let B (v : Plane × (Plane × Plane)) := heatK t (v.1-v.2.1) * (4*π*t^2)⁻¹
  have hF : Continuous F := (heatK_cont_space t |>.comp (by fun_prop)).mul
    (heatDt_cont_space t |>.comp (by fun_prop))
  have hB : Continuous B := (heatK_cont_space t |>.comp (by fun_prop)).mul continuous_const
  have hBi : Integrable B (volume.prod (μ.prod μ)) := by
    apply (integrable_prod_iff' hB.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun z ↦ ((heatK_int ht).comp_sub_right z.1).mul_const _
    · have eq (v : Plane × Plane) : (∫ x, ‖B (x,v)‖) = (4*π*t^2)⁻¹ := by
        simp only [B,norm_mul,Real.norm_eq_abs,abs_of_pos (heatK_pos ht _),
          abs_of_pos (show 0 < (4*π*t^2)⁻¹ by positivity), integral_mul_const,
          integral_sub_right_eq_self,heatK_mass ht,one_mul]
      simp only [eq]
      exact integrable_const _
  have hFi : Integrable F (volume.prod (μ.prod μ)) := by
    apply hBi.mono' hF.aestronglyMeasurable
    apply ae_of_all
    intro v
    dsimp [F,B]
    rw [abs_mul,abs_of_pos (heatK_pos ht _)]
    exact mul_le_mul_of_nonneg_left (heatDt_bound ht _) (heatK_pos ht _).le
  have h1 (x : Plane) : ∫ z : Plane × Plane, F (x,z) ∂μ.prod μ = evolve μ t x * velocity μ t x :=
    integral_prod_mul (fun y ↦ heatK t (x-y)) (fun z ↦ heatDt t (x-z))
  have h2 (v : Plane × Plane) : ∫ x, F (x,v) = heatDt (2*t) (v.1-v.2) := by
    simpa only [two_mul] using heatK_pair_Dt ht ht v.1 v.2
  constructor
  · simpa only [h1] using hFi.integral_prod_left
  calc
    _ = ∫ x, ∫ z : Plane × Plane, F (x,z) ∂μ.prod μ := by simp only [h1]
    _ = ∫ z, F z ∂volume.prod (μ.prod μ) := (integral_prod F hFi).symm
    _ = ∫ v : Plane × Plane, ∫ x, F (x,v) ∂volume ∂μ.prod μ := integral_prod_symm F hFi
    _ = _ := by simp only [h2]

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745

def baseMeasure : Measure Plane := volume.withDensity (fun x ↦ ENNReal.ofReal (rho x))
instance baseProbability : IsProbabilityMeasure baseMeasure := by
  constructor
  change (volume.withDensity (fun x ↦ ENNReal.ofReal (rho x))) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (rho_smooth.continuous.integrable_of_hasCompactSupport rho_compact)
      (ae_of_all _ rho_nonneg),rho_mass,ENNReal.ofReal_one]

theorem integral_base (f : Plane → ℝ) : ∫ x, f x ∂baseMeasure = ∫ x, rho x*f x := by
  rw [baseMeasure, integral_withDensity_eq_integral_toReal_smul
    (rho_smooth.continuous.measurable.ennreal_ofReal) (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (rho_nonneg _),smul_eq_mul]

def cloud (d s : ℝ) := baseMeasure.map (place d s)
theorem place_cont (d s : ℝ) : Continuous (place d s) := by unfold place; fun_prop
instance cloudProbability (d s : ℝ) : IsProbabilityMeasure (cloud d s) :=
  Measure.isProbabilityMeasure_map ((place_cont d s).measurable.aemeasurable)

theorem integral_cloud (d : ℝ) {s : ℝ} (hs : 0 < s) {f : Plane → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂cloud d s = ∫ x, density d s x * f x := by
  rw [cloud,integral_map (place_cont d s).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_base,density_integral d hs]

theorem heatDt_pair_cloud (d : ℝ) {k r t : ℝ} (ht : 0 < t) :
    ∫ v : Plane × Plane, heatDt t (v.1-v.2) ∂(cloud d (k*r)).prod (cloud 0 r) =
    -(4*π*t^2)⁻¹ * packet (baseMeasure.prod baseMeasure) d k r t := by
  rw [cloud,cloud,Measure.map_prod_map _ _ (place_cont _ _).measurable (place_cont _ _).measurable]
  have hd : Measurable (fun v : Plane × Plane ↦ heatDt t (v.1-v.2)) :=
    (heatDt_cont_space t).measurable.comp (by fun_prop)
  rw [integral_map ((place_cont _ _).measurable.prodMap (place_cont _ _).measurable).aemeasurable
    hd.aestronglyMeasurable]
  unfold packet
  rw [← integral_const_mul]
  congr 1
  ext z
  change heatDt t (place d (k*r) z.1 - place 0 r z.2) = _
  unfold heatDt
  congr 3
  unfold square place rad center
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring

theorem velocity_cont (μ : Measure Plane) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Continuous (velocity μ t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold velocity
  apply continuousAt_of_dominated (bound:=fun _ ↦ (4*π*t^2)⁻¹)
  · filter_upwards with a using ((heatDt_cont_space t).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards with a using ae_of_all _ (fun z ↦ heatDt_bound ht (a-z))
  · exact integrable_const _
  · exact ae_of_all _ fun z ↦ ((heatDt_cont_space t).comp (continuous_id.sub continuous_const)).continuousAt

theorem velocity_against (d : ℝ) {k r t : ℝ} (hk : 0 < k) (hr : 0 < r) (ht : 0 < t) :
    ∫ x, density d (k*r) x * velocity (cloud 0 r) t x =
    -(4*π*t^2)⁻¹ * packet (baseMeasure.prod baseMeasure) d k r t := by
  rw [← integral_cloud d (mul_pos hk hr) (velocity_cont _ ht).measurable, ← heatDt_pair_cloud d ht]
  unfold velocity
  apply (integral_prod (fun v : Plane × Plane ↦ heatDt t (v.1-v.2)) _).symm
  apply (integrable_const ((4*π*t^2)⁻¹)).mono'
    (((heatDt_cont_space t).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
  exact ae_of_all _ fun z ↦ heatDt_bound ht (z.1-z.2)

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745





theorem temperature_initial {r : ℝ} (hr : 0 < r) (s : ℝ) (x : Plane) :
    temperature (initial r) s x = evolve (cloud 0 r) s x := by
  exact (integral_cloud 0 hr ((heatK_cont_space s).measurable.comp (by fun_prop))).symm

theorem initial_deriv {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : Plane) :
    deriv (fun s ↦ temperature (initial r) s x) t = velocity (cloud 0 r) t x := by
  simp only [temperature_initial hr]
  exact (evolve_deriv _ ht x).deriv

theorem density_velocity_int (d : ℝ) {s : ℝ} (hs : 0 < s) (μ : Measure Plane)
    [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ density d s x * velocity μ t x) :=
  ((density_smooth d s).continuous.mul (velocity_cont μ ht)).integrable_of_hasCompactSupport
    ((density_compact d hs).mul_right (f' := velocity μ t))

theorem observation_pair {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∫ x, observation r x * velocity (cloud 0 r) t x =
    1/2 * (∫ x, density 0 r x * velocity (cloud 0 r) t x)
    - 2 * (∫ x, density (1/2) (5*r) x * velocity (cloud 0 r) t x)
    + 3/2 * (∫ x, density 2 (5*r) x * velocity (cloud 0 r) t x) := by
  let V := velocity (cloud 0 r) t
  have hs : 0 < 5*r := by positivity
  have a := (density_velocity_int 0 hr (cloud 0 r) ht).const_mul (1/2)
  have b := (density_velocity_int (1/2) hs (cloud 0 r) ht).const_mul 2
  have c := (density_velocity_int 2 hs (cloud 0 r) ht).const_mul (3/2)
  have eq (x : Plane) : observation r x * V x =
      (1/2)*(density 0 r x*V x) - 2*(density (1/2) (5*r) x*V x)
       + (3/2)*(density 2 (5*r) x*V x) := by unfold observation; ring
  change (∫ x, observation r x * V x) = _
  simp only [eq]
  rw [integral_add (f:=fun x ↦ (1/2)*(density 0 r x*V x)-2*(density (1/2) (5*r) x*V x))
    (a.sub b) c]
  simp only [V,integral_sub a b,integral_const_mul]

theorem diagnostic_scaled {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    4*π*t^2 * diagnostic (initial r) (observation r) t =
    packetTrace (baseMeasure.prod baseMeasure) r t := by
  let μ := cloud 0 r
  have h := correlation_integrable μ ht
  have hh := heatDt_pair_cloud 0 (k:=1) (r:=r) (t:=2*t) (by positivity)
  simp only [one_mul] at hh
  have a := velocity_against 0 (k:=1) (by norm_num) hr ht
  simp only [one_mul] at a
  have b := velocity_against (1/2) (k:=5) (by norm_num) hr ht
  have c := velocity_against 2 (k:=5) (by norm_num) hr ht
  simp only [diagnostic,initial_deriv hr ht]
  simp only [temperature_initial hr,sub_mul]
  dsimp [μ] at h
  simp only [initial]
  rw [integral_sub h.1 (density_velocity_int 0 hr (cloud 0 r) ht),h.2,hh,
    observation_pair hr ht]
  change 4*π*t^2 * (( _ - ∫ x, density 0 r x * velocity (cloud 0 r) t x) - _) = _
  rw [a,b,c]
  unfold packetTrace
  field_simp [pi_ne_zero,ht.ne']
  <;> ring

theorem exact_counterexample : ∃ u a : Plane → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ (∀ x, 0 ≤ u x) ∧
    ContDiff ℝ (⊤ : ℕ∞) a ∧ HasCompactSupport a ∧ (∫ x, a x) = 0 ∧
    (0 < ∫ x, (a x)^2) ∧ (∫ x, a x * u x) = (∫ x, (a x)^2) ∧
    ∃ t₁ ∈ Ioo (1/16:ℝ) 1, ∃ t₂ ∈ Ioo (1:ℝ) 16,
      diagnostic u a t₁ = 0 ∧ diagnostic u a t₂ = 0 := by
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1/16 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/16))
  have ev := (packet_zeros (baseMeasure.prod baseMeasure)).and (pos.and small)
  obtain ⟨r,⟨a,ha,b,hb,za,zb⟩,hr,hs⟩ := ev.exists
  have hr' : 0 < r := hr
  have hs' : r < 1/16 := hs
  have e := observation_energy hr' hs'
  refine ⟨initial r,observation r,density_smooth 0 r,density_compact 0 hr',
    density_nonneg 0 r,observation_smooth r,observation_compact hr',observation_zero_mean hr',
    ?_,(mixed_energy hr' hs').trans e.symm,a,ha,b,hb,?_,?_⟩
  · rw [e]; have hp := rho_energy_pos; positivity
  · have hap : 0 < a := by linarith [ha.1]
    have eq := (diagnostic_scaled hr' hap).trans za
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)
  · have hbp : 0 < b := by linarith [hb.1]
    have eq := (diagnostic_scaled hr' hbp).trans zb
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745

def sourceMeasure (u : Plane → ℝ) : Measure Plane :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (u x))

theorem source_finite {u : Plane → ℝ} (hu : Integrable u) (hn : ∀ x, 0 ≤ u x) :
    IsFiniteMeasure (sourceMeasure u) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ hn)]
  exact ENNReal.ofReal_ne_top

theorem source_mass {u : Plane → ℝ} (hu : Integrable u) (hn : ∀ x, 0 ≤ u x) :
    (sourceMeasure u).real univ = ∫ x, u x := by
  rw [Measure.real,sourceMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ hn),ENNReal.toReal_ofReal (integral_nonneg hn)]

theorem temperature_source {u : Plane → ℝ} (hu : Measurable u) (hn : ∀ x, 0 ≤ u x)
    (t : ℝ) (x : Plane) : temperature u t x = evolve (sourceMeasure u) t x := by
  rw [evolve,sourceMeasure,integral_withDensity_eq_integral_toReal_smul
    hu.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [temperature,ENNReal.toReal_ofReal (hn _),smul_eq_mul]

def interaction (c t : ℝ) (x y : Plane) := profile (square (x-y)/(c*t))
def response (μ : Measure Plane) (t : ℝ) (x : Plane) := ∫ y, interaction 4 t x y ∂μ
def weighted (μ : Measure Plane) (w : Plane → ℝ) (t : ℝ) := ∫ x, w x * response μ t x
def selfPair (μ : Measure Plane) (t : ℝ) := ∫ v : Plane × Plane, interaction 8 t v.1 v.2 ∂μ.prod μ

theorem bound_interaction {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x y : Plane) :
    ‖interaction c t x y‖ ≤ 1 := norm_profile (div_nonneg (by unfold square; positivity) (by positivity))

theorem velocity_response (μ : Measure Plane) (t : ℝ) (x : Plane) :
    velocity μ t x = -(4*π*t^2)⁻¹ * response μ t x := by
  unfold velocity heatDt response interaction
  rw [integral_const_mul]

theorem velocity_abs (μ : Measure Plane) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) (x : Plane) :
    ‖velocity μ t x‖ ≤ (4*π*t^2)⁻¹ * μ.real univ := by
  unfold velocity
  simpa [mul_comm] using norm_integral_le_of_norm_le_const
    (μ:=μ) (f:=fun y ↦ heatDt t (x-y)) (ae_of_all _ fun y ↦ heatDt_bound ht (x-y))

theorem weighted_vel_integrable (μ : Measure Plane) [IsFiniteMeasure μ]
    {w : Plane → ℝ} (hw : Integrable w) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ w x * velocity μ t x) := by
  apply (hw.norm.mul_const ((4*π*t^2)⁻¹ * μ.real univ)).mono'
    (hw.aestronglyMeasurable.mul (velocity_cont μ ht).aestronglyMeasurable)
  apply ae_of_all
  intro x
  change ‖w x * velocity μ t x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (velocity_abs μ ht x) (norm_nonneg _)

theorem weighted_vel (μ : Measure Plane) (w : Plane → ℝ) (t : ℝ) :
    ∫ x, w x * velocity μ t x = -(4*π*t^2)⁻¹ * weighted μ w t := by
  simp only [velocity_response,weighted,← integral_const_mul]
  congr 1
  ext x
  ring

theorem source_diagnostic {u a : Plane → ℝ} (hu : Integrable u) (hm : Measurable u)
    (hn : ∀ x, 0 ≤ u x) (ha : Integrable a) {t : ℝ} (ht : 0 < t) :
    4*π*t^2 * diagnostic u a t =
    weighted (sourceMeasure u) u t + weighted (sourceMeasure u) a t - 1/4*selfPair (sourceMeasure u) t := by
  let μ := sourceMeasure u
  letI : IsFiniteMeasure μ := source_finite hu hn
  have de (x : Plane) : deriv (fun s ↦ temperature u s x) t = velocity μ t x := by
    simp only [temperature_source hm hn]
    exact (evolve_deriv μ ht x).deriv
  have h := correlation_integrable μ ht
  have sq : (∫ v : Plane × Plane, heatDt (2*t) (v.1-v.2) ∂μ.prod μ) =
       -(4*π*(2*t)^2)⁻¹ * selfPair μ t := by
    simp only [heatDt,integral_const_mul,selfPair,interaction,show 4*(2*t)=8*t by ring]
  unfold diagnostic
  simp only [de]
  simp only [temperature_source hm hn,sub_mul]
  change 4*π*t^2*((∫ x, evolve μ t x*velocity μ t x - u x*velocity μ t x) -
    ∫ x, a x*velocity μ t x) = _
  rw [integral_sub h.1 (weighted_vel_integrable μ hu ht),h.2,sq,weighted_vel,weighted_vel]
  change _ = weighted μ u t + weighted μ a t - 1/4*selfPair μ t
  field_simp [pi_ne_zero,ht.ne']
  <;> ring

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745

def shape (b : ℝ) (x y : Plane) := profile (max b 0 * square (x-y))
def rateResponse (μ : Measure Plane) (b : ℝ) (x : Plane) := ∫ y, shape b x y ∂μ
def rateWeighted (μ : Measure Plane) (w : Plane → ℝ) (b : ℝ) :=
  ∫ x, w x * rateResponse μ b x
def rateSelf (μ : Measure Plane) (b : ℝ) := ∫ v : Plane × Plane, shape b v.1 v.2 ∂μ.prod μ
def rateTrace (μ : Measure Plane) (u a : Plane → ℝ) (b : ℝ) :=
  rateWeighted μ u (b/4) + rateWeighted μ a (b/4) - 1/4 * rateSelf μ (b/8)

theorem shape_bound (b : ℝ) (x y : Plane) : ‖shape b x y‖ ≤ 1 :=
  norm_profile (mul_nonneg (le_max_right _ _) (by unfold square; positivity))

theorem rateResponse_bound (μ : Measure Plane) [IsFiniteMeasure μ] (b : ℝ) (x : Plane) :
    ‖rateResponse μ b x‖ ≤ μ.real univ := by
  simpa [rateResponse] using norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun y ↦ shape b x y)
    (ae_of_all _ fun y ↦ shape_bound b x y)

theorem rateResponse_cont (μ : Measure Plane) [IsFiniteMeasure μ] :
    Continuous (fun v : ℝ × Plane ↦ rateResponse μ v.1 v.2) := by
  unfold rateResponse
  apply continuous_of_dominated (bound:=fun _ ↦ 1)
  · intro v
    exact Continuous.aestronglyMeasurable (by unfold shape profile square; fun_prop)
  · intro v
    exact ae_of_all _ fun y ↦ shape_bound v.1 v.2 y
  · exact integrable_const _
  · apply ae_of_all
    intro y
    unfold shape profile square
    fun_prop

theorem rateWeighted_cont (μ : Measure Plane) [IsFiniteMeasure μ] {w : Plane → ℝ}
    (hw : Integrable w) : Continuous (rateWeighted μ w) := by
  unfold rateWeighted
  apply continuous_of_dominated (bound:=fun x ↦ ‖w x‖ * μ.real univ)
  · intro b
    exact hw.aestronglyMeasurable.mul
      (((rateResponse_cont μ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · intro b
    apply ae_of_all
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (rateResponse_bound μ b x) (norm_nonneg _)
  · exact hw.norm.mul_const _
  · exact ae_of_all _ fun x ↦ continuous_const.mul
      ((rateResponse_cont μ).comp (continuous_id.prodMk continuous_const))

theorem rateSelf_cont (μ : Measure Plane) [IsFiniteMeasure μ] : Continuous (rateSelf μ) := by
  unfold rateSelf
  apply continuous_of_dominated (bound:=fun _ ↦ 1)
  · intro b
    exact Continuous.aestronglyMeasurable (by unfold shape profile square; fun_prop)
  · exact fun b ↦ ae_of_all _ fun v ↦ shape_bound b v.1 v.2
  · exact integrable_const _
  · exact ae_of_all _ fun v ↦ by unfold shape profile square; fun_prop

theorem rateTrace_cont (μ : Measure Plane) [IsFiniteMeasure μ] {u a : Plane → ℝ}
    (hu : Integrable u) (ha : Integrable a) : Continuous (rateTrace μ u a) := by
  unfold rateTrace
  exact (((rateWeighted_cont μ hu).comp (continuous_id.div_const _)).add
    ((rateWeighted_cont μ ha).comp (continuous_id.div_const _))).sub
    (continuous_const.mul ((rateSelf_cont μ).comp (continuous_id.div_const _)))

theorem rateTrace_zero (μ : Measure Plane) [IsFiniteMeasure μ] (u a : Plane → ℝ) :
    rateTrace μ u a 0 = (∫ x, u x)*μ.real univ + (∫ x, a x)*μ.real univ -
      1/4*(μ.real univ)^2 := by
  simp [rateTrace,rateWeighted,rateResponse,rateSelf,shape,profile,integral_mul_const,
    Measure.real,← Set.univ_prod_univ,pow_two]

theorem interaction_as_shape {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x y : Plane) :
    interaction c t x y = shape (t⁻¹/c) x y := by
  unfold interaction shape
  rw [max_eq_left (by positivity)]
  congr 1
  field_simp

theorem scaled_as_rate {u a : Plane → ℝ} (hu : Integrable u) (hm : Measurable u)
    (hn : ∀ x, 0 ≤ u x) (ha : Integrable a) {t : ℝ} (ht : 0 < t) :
    4*π*t^2 * diagnostic u a t = rateTrace (sourceMeasure u) u a t⁻¹ := by
  rw [source_diagnostic hu hm hn ha ht]
  simp only [rateTrace,rateWeighted,weighted,response,rateResponse,selfPair,rateSelf,
    interaction_as_shape (by norm_num : 0 < (4:ℝ)) ht,interaction_as_shape (by norm_num : 0 < (8:ℝ)) ht]

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745

theorem scaled_limit {u a : Plane → ℝ} (hu : Integrable u) (hm : Measurable u)
    (hn : ∀ x, 0 ≤ u x) (ha : Integrable a) (hz : ∫ x, a x = 0) :
    Tendsto (fun t ↦ 4*π*t^2*diagnostic u a t) atTop (𝓝 (3/4*(∫ x, u x)^2)) := by
  let μ := sourceMeasure u
  letI : IsFiniteMeasure μ := source_finite hu hn
  have he : rateTrace μ u a 0 = 3/4*(∫ x, u x)^2 := by
    rw [rateTrace_zero,source_mass hu hn,hz]
    ring
  rw [← he]
  apply ((rateTrace_cont μ hu ha).continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (scaled_as_rate hu hm hn ha ht).symm

theorem decay {u a : Plane → ℝ} (hu : Integrable u) (hm : Measurable u)
    (hn : ∀ x, 0 ≤ u x) (ha : Integrable a) (hz : ∫ x, a x = 0) :
    Tendsto (diagnostic u a) atTop (𝓝 0) := by
  have hd : Tendsto (fun t : ℝ ↦ 4*π*t^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by positivity)
  apply ((scaled_limit hu hm hn ha hz).div_atTop hd).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change 4*π*t^2*diagnostic u a t/(4*π*t^2) = diagnostic u a t
  field_simp [pi_ne_zero,ht.ne']

theorem self_bound (μ : Measure Plane) [IsFiniteMeasure μ] (b : ℝ) :
    |rateSelf μ b| ≤ (μ.real univ)^2 := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ.prod μ) (f:=fun v : Plane × Plane ↦ shape b v.1 v.2)
    (ae_of_all _ fun v ↦ shape_bound b v.1 v.2)
  simpa [rateSelf,Measure.real,← Set.univ_prod_univ,pow_two] using h

/-- A sufficient test on the initial functions, involving only fixed spatial kernels. -/
theorem exists_zero_of_spatial_test {u a : Plane → ℝ} (hu : Integrable u) (hm : Measurable u)
    (hn : ∀ x, 0 ≤ u x) (ha : Integrable a) (hz : ∫ x, a x = 0) (mass : 0 < ∫ x, u x)
    (test : rateWeighted (sourceMeasure u) u (1/4) + rateWeighted (sourceMeasure u) a (1/4)
      < -(∫ x, u x)^2 / 4) : ∃ t > 1, diagnostic u a t = 0 := by
  let μ := sourceMeasure u
  letI : IsFiniteMeasure μ := source_finite hu hn
  have sm : μ.real univ = ∫ x, u x := source_mass hu hn
  have he : 0 < rateTrace μ u a 0 := by
    rw [rateTrace_zero,sm,hz]
    nlinarith [sq_pos_of_pos mass]
  have hm1 : rateTrace μ u a 1 < 0 := by
    have hs := (abs_le.mp (self_bound μ (1/8))).1
    rw [sm] at hs
    change rateWeighted μ u (1/4) + rateWeighted μ a (1/4) < _ at test
    unfold rateTrace
    linarith
  obtain ⟨z,hz',hzr⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1)
      (rateTrace_cont μ hu ha).continuousOn (show 0 ∈ Ioo (rateTrace μ u a 1) (rateTrace μ u a 0) from ⟨hm1,he⟩)
  have ht : 0 < z⁻¹ := inv_pos.mpr hz'.1
  refine ⟨z⁻¹, (one_lt_inv₀ hz'.1).mpr hz'.2, ?_⟩
  have h := scaled_as_rate hu hm hn ha ht
  rw [inv_inv] at h
  exact (mul_eq_zero.mp (h.trans hzr)).resolve_left (by positivity)

end OMA.S_mo_223745
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_223745





theorem space_response {u : Plane → ℝ} (hm : Measurable u) (hn : ∀ x, 0 ≤ u x) (x : Plane) :
    rateResponse (sourceMeasure u) (1/4) x = spatialAverage u x := by
  rw [rateResponse,sourceMeasure,integral_withDensity_eq_integral_toReal_smul
    hm.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [spatialAverage,ENNReal.toReal_ofReal (hn _),smul_eq_mul,shape,
    max_eq_left (by norm_num : (0:ℝ) ≤ 1/4)]
  congr 1
  ext y
  congr 2
  ring


end OMA.S_mo_223745
end

open Real Set MeasureTheory Filter Topology Function
open OMA.S_mo_223745 in
theorem OMA.solution : type_of% @OMA.S_mo_223745.main := by
  refine ⟨exact_counterexample,?_⟩
  intro u a su cu hn sa ca hz
  have hu : Integrable u := su.continuous.integrable_of_hasCompactSupport cu
  have ha : Integrable a := sa.continuous.integrable_of_hasCompactSupport ca
  refine ⟨scaled_limit hu su.continuous.measurable hn ha hz,decay hu su.continuous.measurable hn ha hz,?_⟩
  intro mass test
  apply exists_zero_of_spatial_test hu su.continuous.measurable hn ha hz mass
  simpa only [spatialTest,rateWeighted,space_response su.continuous.measurable hn] using test
