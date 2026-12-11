import OMAStatements.S_mo_476529
import Mathlib

-- Credit: @brennanmceachran
-- The shifted-product inequality and its application to convolution were derived
-- for this problem. The passage from finite Gaussian envelopes to general
-- densities follows @ilpoli's idea and @para1lel's Lean reduction.


section
namespace GaussianEnvelope
/-- Derivative of the local comparison weight in the rate variables. -/
noncomputable def cost (a b : ℝ) : ℝ := a^2 * b^2 / (a+b)

noncomputable def costD (a b da db : ℝ) : ℝ :=
  da * (b^2 - b^4/(a+b)^2) + db * (a^2 - a^4/(a+b)^2)

theorem cost_hasDerivAt {a b : ℝ → ℝ} {x u v : ℝ}
    (ha : HasDerivAt a u x) (hb : HasDerivAt b v x) (h : a x+b x ≠ 0) :
    HasDerivAt (fun s => cost (a s) (b s)) (costD (a x) (b x) u v) x := by
  have he := (((ha.pow 2).mul (hb.pow 2)).div (ha.add hb) h)
  apply he.congr_deriv
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, costD]
  field_simp [h]
  <;> ring

theorem point_rate {a b da db : ℝ} (ha : 0 < a+b) (hda : da ≤ 0) (hdb : db ≤ 0) :
    (a+b) * cost a b - costD a b da db ≤ (a^2-da)*(b^2-db) := by
  have h₁ : 0 ≤ -da*(b^4/(a+b)^2) := mul_nonneg (neg_nonneg.mpr hda) (by positivity)
  have h₂ : 0 ≤ -db*(a^4/(a+b)^2) := mul_nonneg (neg_nonneg.mpr hdb) (by positivity)
  have h₃ : 0 ≤ da*db := mul_nonneg_of_nonpos_of_nonpos hda hdb
  have he : (a+b)*cost a b = a^2*b^2 := by unfold cost; field_simp
  rw [he]; unfold costD
  nlinarith only [h₁,h₂,h₃]

theorem point_square {a b : ℝ} (h : 0 < a+b) (t : ℝ) :
    0 ≤ cost a b - 2*t*a*b + t^2*(a+b) := by
  unfold cost
  apply (le_of_mul_le_mul_left _ h)
  field_simp
  nlinarith only [sq_nonneg (a*b-t*(a+b))]

end GaussianEnvelope
end

section
open MeasureTheory Set Filter Topology

namespace GaussianEnvelope

/-- Integrated comparison for the shifted profile product m=fg and its two rates.
The hypotheses on J and K expose precisely the two moments needed downstream. -/
theorem shifted_quadratic (m a b da db J K : ℝ → ℝ) (t : ℝ)
    (hm : ∀ x ≥ 0, HasDerivAt m (-(a x+b x)*m x) x)
    (ha : ∀ x ≥ 0, HasDerivAt a (da x) x) (hb : ∀ x ≥ 0, HasDerivAt b (db x) x)
    (hmpos : ∀ x ≥ 0, 0 ≤ m x) (hab : ∀ x ≥ 0, 0 < a x+b x)
    (hda : ∀ x ≥ 0, da x ≤ 0) (hdb : ∀ x ≥ 0, db x ≤ 0)
    (hJ : ∀ x ≥ 0, J x = x*m x*((a x)^2-da x)*((b x)^2-db x))
    (hK : ∀ x ≥ 0, K x = m x*a x*b x)
    (hJi : IntegrableOn J (Ioi 0)) (hKi : IntegrableOn K (Ioi 0))
    (hlim : Tendsto (fun x => t^2*m x - x*m x*cost (a x) (b x)) atTop (𝓝 0)) :
    0 ≤ (∫ x in Ioi 0, J x) - 2*t*(∫ x in Ioi 0, K x) + t^2*m 0 := by
  let P := fun x : ℝ => t^2*m x - x*m x*cost (a x) (b x)
  let V := fun x : ℝ =>
    t^2*(-(a x+b x)*m x) -
      ((1*m x+x*(-(a x+b x)*m x))*cost (a x) (b x) +
        x*m x*costD (a x) (b x) (da x) (db x))
  have hP (x : ℝ) (hx : 0 ≤ x) : HasDerivAt P (V x) x := by
    exact ((hm x hx).const_mul _).sub (((hasDerivAt_id x).mul (hm x hx)).mul
      (cost_hasDerivAt (ha x hx) (hb x hx) (hab x hx).ne'))
  have hV (x : ℝ) (hx : 0 ≤ x) : V x ≤ J x-2*t*K x := by
    rw [hJ x hx,hK x hx]
    have h₁ := mul_nonneg (hmpos x hx) (point_square (hab x hx) t)
    have h₂ := mul_le_mul_of_nonneg_left (point_rate (hab x hx) (hda x hx) (hdb x hx))
      (mul_nonneg hx (hmpos x hx))
    dsimp only [V]; linarith only [show 0 ≤ m x * (cost (a x) (b x) - 2*t*a x*b x + t^2*(a x+b x)) by exact h₁, h₂]
  have hi : IntegrableOn (fun x => J x-2*t*K x) (Ioi 0) := hJi.sub (hKi.const_mul _)
  have finite (T : ℝ) (hT : 0 ≤ T) :
      P T - P 0 ≤ ∫ x in (0 : ℝ)..T, J x - 2*t*K x := by
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT
      (fun x hx => (hP x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hP x hx.1.le).hasDerivWithinAt)
    · exact ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (hi.mono_set Ioc_subset_Ioi_self))
    · exact fun x hx => hV x hx.1.le

  have hlim' : Tendsto (fun T => P T-P 0) atTop (𝓝 (0-P 0)) := hlim.sub_const _
  have hl := le_of_tendsto_of_tendsto hlim'
      (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
      ((eventually_ge_atTop (0 : ℝ)).mono (fun T hT => finite T hT))
  rw [integral_sub hJi (hKi.const_mul _), integral_const_mul] at hl
  simp only [P, zero_mul, sub_zero, zero_sub] at hl
  linarith
end GaussianEnvelope
end

section
open MeasureTheory Set Filter Topology
namespace GaussianEnvelope

noncomputable def slice (F G : ℝ → ℝ) (x s y : ℝ) := F (y^2+s) * G ((x-y)^2+s)
noncomputable def mass (F G : ℝ → ℝ) (x s : ℝ) := ∫ y, slice F G x s y
noncomputable def flux (F G' : ℝ → ℝ) (x s : ℝ) :=
  ∫ y, 2*(x-y)*slice F G' x s y

theorem slice_transfer {F F' G G' : ℝ → ℝ} (x s : ℝ)
    (hf : ∀ t, HasDerivAt F (F' t) t) (hg : ∀ t, HasDerivAt G (G' t) t)
    (hi : Integrable (slice F G x s))
    (hl : Integrable (fun y => 2*y*slice F' G x s y))
    (hr : Integrable (fun y => 2*(x-y)*slice F G' x s y)) :
    (∫ y, 2*y*slice F' G x s y) = flux F G' x s := by
  have der (y : ℝ) : HasDerivAt (slice F G x s)
      (2*y*slice F' G x s y-2*(x-y)*slice F G' x s y) y := by
    have hp := (hf (y^2+s)).comp y (((hasDerivAt_id y).pow 2).add_const s)
    have hq := (hg ((x-y)^2+s)).comp y ((((hasDerivAt_id y).const_sub x).pow 2).add_const s)
    apply (hp.mul hq).congr_deriv
    simp [slice, Function.comp_def]
    <;> ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable der (hl.sub hr) hi
  rw [integral_sub hl hr] at h
  exact sub_eq_zero.mp h

theorem flux_shift {F F' G' G'' : ℝ → ℝ} (x s : ℝ)
    (hf : ∀ t, HasDerivAt F (F' t) t) (hg : ∀ t, HasDerivAt G' (G'' t) t)
    (hi : Integrable (slice F G' x s))
    (hl : Integrable (fun y => 2*y*slice F' G' x s y))
    (hr : Integrable (fun y => 2*(x-y)*slice F G'' x s y))
    (hz : Integrable (fun y => 2*(x-y)*slice F' G' x s y)) :
    (∫ y, 2*(x-y)*slice F' G' x s y + 2*(x-y)*slice F G'' x s y)
      = 2*x*mass F' G' x s := by
  rw [integral_add hz hr]
  change _ + flux F G'' x s = _
  rw [← slice_transfer x s hf hg hi hl hr, ← integral_add hz hl]
  unfold mass
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

end GaussianEnvelope
end

section
open MeasureTheory Set Filter Topology

namespace GaussianEnvelope
/-- Integrating the shift derivative gives the radial primitive identity. -/
theorem flux_eq_shift_integral {F F' G' : ℝ → ℝ} (x : ℝ)
    (hs : ∀ s ≥ 0, HasDerivAt (flux F G' x) (2*x*mass F' G' x s) s)
    (hi : IntegrableOn (mass F' G' x) (Ioi 0))
    (ht : Tendsto (flux F G' x) atTop (𝓝 0)) :
    flux F G' x 0 = -(2*x) * ∫ s in Ioi 0, mass F' G' x s := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) hs (hi.const_mul _) ht
  rw [integral_const_mul] at h
  linarith

/-- Translating the base of the tail integral puts its lower limit at the shift. -/
theorem flux_eq_tail {F' G' : ℝ → ℝ} {J : ℝ → ℝ} (x s : ℝ)
    (hs : ∀ u ≥ s, HasDerivAt J (2*x*mass F' G' x u) u)
    (hi : IntegrableOn (mass F' G' x) (Ioi s))
    (ht : Tendsto J atTop (𝓝 0)) :
    J s = -(2*x) * ∫ u in Ioi s, mass F' G' x u := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) hs (hi.const_mul _) ht
  rw [integral_const_mul] at h
  linarith

end GaussianEnvelope
end

section
open Real MeasureTheory Set Filter Topology
namespace GaussianEnvelope

structure Ray where
  D : ℕ → ℝ → ℝ
  rate : ℝ
  pos : 0 < rate
  diff : ∀ i t, HasDerivAt (D i) (D (i+1) t) t
  bound : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ -1, |D i t| ≤ C * exp (-rate*t)

theorem Ray.cont (P : Ray) (i : ℕ) : Continuous (P.D i) :=
  continuous_iff_continuousAt.mpr (fun x => (P.diff i x).continuousAt)

theorem Ray.weighted (P : Ray) (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y s : ℝ, -1 ≤ s →
    (1+|y|)*|P.D i (y^2+s)| ≤ C*exp (-(P.rate/2)*y^2)*exp (-P.rate*s) := by
  obtain ⟨K,hK,h⟩ := P.bound i
  have hr := P.pos
  let L := 2 + 1 / P.rate
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L*K, mul_nonneg hL hK, ?_⟩
  intro y s hs
  have hu : 1+|y| ≤ L*exp (P.rate/2*y^2) := by
    have hy : |y| ≤ (P.rate*y^2 + 1/P.rate)/2 := by
      field_simp
      nlinarith only [sq_nonneg (P.rate*|y|-1), sq_abs y, hr]
    have he := Real.add_one_le_exp (P.rate/2*y^2)
    have h1 : 1 ≤ exp (P.rate/2*y^2) := Real.one_le_exp (by positivity)
    dsimp [L]
    nlinarith only [hy,he,h1, (by positivity : 0 ≤ 1/P.rate), mul_nonneg (by positivity : 0 ≤ 1/P.rate) (sub_nonneg.mpr h1)]
  calc
    _ ≤ (L*exp (P.rate/2*y^2)) * (K*exp (-P.rate*(y^2+s))) :=
      mul_le_mul hu (h _ (by nlinarith [sq_nonneg y])) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show -P.rate*(y^2+s) = -(P.rate/2)*y^2 + (-P.rate*s) + -(P.rate/2*y^2) by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_neg]
      field_simp

end GaussianEnvelope
end

section
open MeasureTheory Real Set Filter Topology
namespace GaussianEnvelope

noncomputable def major (P : Ray) (y : ℝ) := exp (-(P.rate/2)*y^2)
theorem major_int (P : Ray) : Integrable (major P) :=
  integrable_exp_neg_mul_sq (half_pos P.pos)

theorem kernel_bound (P Q : Ray) (i j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x s y : ℝ, -1 ≤ s →
    (1+|y|)*(1+|x-y|)*|slice (P.D i) (Q.D j) x s y| ≤
      C * major P y * exp (-(P.rate+Q.rate)*s) := by
  obtain ⟨K,hK,hp⟩ := P.weighted i
  obtain ⟨L,hL,hq⟩ := Q.weighted j
  refine ⟨K*L,mul_nonneg hK hL,?_⟩
  intro x s y hs
  have h₁ := hp y s hs
  have h₂ := hq (x-y) s hs
  have hsmall : exp (-(Q.rate/2)*(x-y)^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [Q.pos]) (sq_nonneg _))
  have h₃ := mul_le_mul_of_nonneg_left hsmall hL
  have ht := mul_le_mul h₁ (le_trans h₂ (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le))
    (mul_nonneg (by positivity) (abs_nonneg _)) (by positivity)
  rw [mul_one] at ht
  unfold slice; rw [abs_mul]
  unfold major
  rw [show -(P.rate+Q.rate)*s = -P.rate*s + -Q.rate*s by ring, exp_add]
  linarith only [ht]

theorem kernel_controls (P Q : Ray) (i j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x s y : ℝ, -1 ≤ s →
      let v := slice (P.D i) (Q.D j) x s y
      let B := C*major P y*exp (-(P.rate+Q.rate)*s)
      |v| ≤ B ∧ |2*y*v| ≤ B ∧ |2*(x-y)*v| ≤ B := by
  obtain ⟨C,hC,h⟩ := kernel_bound P Q i j
  refine ⟨2*C,by positivity,?_⟩
  intro x s y hs
  dsimp only
  have hh := h x s y hs
  set v := slice (P.D i) (Q.D j) x s y
  change (1+|y|)*(1+|x-y|)*|v| ≤ _ at hh
  have h₁ := mul_nonneg (abs_nonneg y) (abs_nonneg v)
  have h₂ := mul_nonneg (abs_nonneg (x-y)) (abs_nonneg v)
  have h₃ := mul_nonneg (abs_nonneg y) h₂
  simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · nlinarith only [hh,h₁,h₂,h₃,abs_nonneg v]
  constructor <;> nlinarith only [hh,h₁,h₂,h₃,abs_nonneg v]

theorem slice_cont (P Q : Ray) (i j : ℕ) (x s : ℝ) :
    Continuous (slice (P.D i) (Q.D j) x s) := by
  unfold slice
  exact ((P.cont i).comp (by fun_prop)).mul ((Q.cont j).comp (by fun_prop))

end GaussianEnvelope
end

section
open MeasureTheory Real Set Filter Topology
namespace GaussianEnvelope

theorem uniform_controls (P Q : Ray) (i j : ℕ) : ∃ C ≥ (0:ℝ),
    ∀ x s y : ℝ, -1 ≤ s →
      let v := slice (P.D i) (Q.D j) x s y
      |v| ≤ C*major P y ∧ |2*y*v| ≤ C*major P y ∧ |2*(x-y)*v| ≤ C*major P y := by
  obtain ⟨C,hC,h⟩ := kernel_controls P Q i j
  refine ⟨C*exp (P.rate+Q.rate),by positivity,?_⟩
  intro x s y hs
  obtain ⟨h₁,h₂,h₃⟩ := h x s y hs
  have he : exp (-(P.rate+Q.rate)*s) ≤ exp (P.rate+Q.rate) := by
    apply exp_le_exp.mpr
    nlinarith only [mul_nonneg (add_nonneg P.pos.le Q.pos.le) (show 0 ≤ 1+s by linarith)]
  have hh : C*major P y*exp (-(P.rate+Q.rate)*s) ≤ C*exp (P.rate+Q.rate)*major P y := by
    calc
      _ ≤ C*major P y*exp (P.rate+Q.rate) := mul_le_mul_of_nonneg_left he
        (mul_nonneg hC (exp_pos _).le)
      _ = _ := by ring
  exact ⟨h₁.trans hh,h₂.trans hh,h₃.trans hh⟩

theorem all_integrable (P Q : Ray) (i j : ℕ) (x s : ℝ) (hs : -1 ≤ s) :
    let v := slice (P.D i) (Q.D j) x s
    Integrable v ∧ Integrable (fun y => 2*y*v y) ∧
      Integrable (fun y => 2*(x-y)*v y) := by
  obtain ⟨C,hC,h⟩ := uniform_controls P Q i j
  have hi := (major_int P).const_mul C
  have hc := slice_cont P Q i j x s
  exact ⟨hi.mono' hc.aestronglyMeasurable (ae_of_all _ (fun y => (h x s y hs).1)),
    hi.mono' (by fun_prop) (ae_of_all _ (fun y => (h x s y hs).2.1)),
    hi.mono' (by fun_prop) (ae_of_all _ (fun y => (h x s y hs).2.2))⟩

theorem spatial_derivative (P Q : Ray) (i j : ℕ) (x s : ℝ) (hs : -1 ≤ s) :
    HasDerivAt (fun u => mass (P.D i) (Q.D j) u s)
      (flux (P.D i) (Q.D (j+1)) x s) x := by
  obtain ⟨C,hC,h⟩ := uniform_controls P Q i (j+1)
  let v := fun u y => 2*(u-y)*slice (P.D i) (Q.D (j+1)) u s y
  have der (u y : ℝ) : HasDerivAt (fun w => slice (P.D i) (Q.D j) w s y) (v u y) u := by
    have dg := (Q.diff j ((u-y)^2+s)).comp u ((((hasDerivAt_id u).sub_const y).pow 2).add_const s)
    apply (dg.const_mul (P.D i (y^2+s))).congr_deriv
    simp [v,slice]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (F' := v) univ_mem
    (Eventually.of_forall (fun u => (slice_cont P Q i j u s).aestronglyMeasurable))
    (all_integrable P Q i j x s hs).1
    (all_integrable P Q i (j+1) x s hs).2.2.aestronglyMeasurable
    (ae_of_all _ (fun y u _ => (h u s y hs).2.2)) ((major_int P).const_mul C)
    (ae_of_all _ (fun y u _ => der u y))).2

end GaussianEnvelope
end

section
open MeasureTheory Set Filter Topology Real
namespace GaussianEnvelope

theorem shift_derivative (P Q : Ray) (i j : ℕ) (x s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (flux (P.D i) (Q.D (j+1)) x)
      (2*x*mass (P.D (i+1)) (Q.D (j+1)) x s) s := by
  obtain ⟨C,hC,h₁⟩ := uniform_controls P Q (i+1) (j+1)
  obtain ⟨B,hB,h₂⟩ := uniform_controls P Q i (j+2)
  let V := fun u y => 2*(x-y)*slice (P.D (i+1)) (Q.D (j+1)) x u y +
    2*(x-y)*slice (P.D i) (Q.D (j+2)) x u y
  let F := fun u y => 2*(x-y)*slice (P.D i) (Q.D (j+1)) x u y
  have der (y u : ℝ) : HasDerivAt (fun w => F w y) (V u y) u := by
    have hp := (P.diff i (y^2+u)).comp u ((hasDerivAt_id u).const_add (y^2))
    have hq := (Q.diff (j+1) ((x-y)^2+u)).comp u ((hasDerivAt_id u).const_add ((x-y)^2))
    apply ((hp.mul hq).const_mul (2*(x-y))).congr_deriv
    simp [F,V,slice,Function.comp_def]; ring
  have hdom (y u : ℝ) (hu : -1 ≤ u) : ‖V u y‖ ≤ (C+B)*major P y := by
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (h₁ x u y hu).2.2 (h₂ x u y hu).2.2
      _ = _ := by ring
  have hs' : -1 ≤ s := by linarith
  have meas (u : ℝ) (hu : -1 ≤ u) := (all_integrable P Q i (j+1) x u hu).2.2.aestronglyMeasurable
  have meas' := ((all_integrable P Q (i+1) (j+1) x s hs').2.2.add
    (all_integrable P Q i (j+2) x s hs').2.2).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := V)
    (Ioi_mem_nhds (show (-1:ℝ)<s by linarith))
    ((eventually_gt_nhds (show (-1:ℝ)<s by linarith)).mono (fun u hu => meas u hu.le))
    (all_integrable P Q i (j+1) x s hs').2.2 meas'
    (ae_of_all _ (fun y u hu => hdom y u hu.le)) ((major_int P).const_mul (C+B))
    (ae_of_all _ (fun y u _ => der y u))).2
  apply h.congr_deriv
  exact flux_shift x s (P.diff i) (Q.diff (j+1))
    (all_integrable P Q i (j+1) x s hs').1
    (all_integrable P Q (i+1) (j+1) x s hs').2.1
    (all_integrable P Q i (j+2) x s hs').2.2
    (all_integrable P Q (i+1) (j+1) x s hs').2.2

end GaussianEnvelope
end

section
open MeasureTheory Real Set Filter Topology
namespace GaussianEnvelope

theorem tail_bound (P Q : Ray) (i j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ x s : ℝ, 0 ≤ s →
      |mass (P.D i) (Q.D j) x s| ≤ C*exp (-(P.rate+Q.rate)*s) ∧
      |flux (P.D i) (Q.D j) x s| ≤ C*exp (-(P.rate+Q.rate)*s) := by
  obtain ⟨C,hC,h⟩ := kernel_controls P Q i j
  refine ⟨C*(∫ y, major P y),mul_nonneg hC (integral_nonneg (fun y => (exp_pos _).le)),?_⟩
  intro x s hs
  let e := exp (-(P.rate+Q.rate)*s)
  have hi := ((major_int P).const_mul C).mul_const e
  have h₁ := norm_integral_le_of_norm_le (f := slice (P.D i) (Q.D j) x s) hi (ae_of_all _ (fun y => (h x s y (by linarith)).1))
  have h₂ := norm_integral_le_of_norm_le (f := fun y => 2*(x-y)*slice (P.D i) (Q.D j) x s y) hi (ae_of_all _ (fun y => (h x s y (by linarith)).2.2))
  simpa only [mass,flux,Real.norm_eq_abs,integral_mul_const, integral_const_mul,e] using And.intro h₁ h₂

theorem tail_zero {J : ℝ → ℝ} {C r : ℝ} (hr : 0 < r)
    (h : ∀ s ≥ 0, |J s| ≤ C*exp (-r*s)) :
    Tendsto J atTop (𝓝 0) ∧ Tendsto (fun s => s*J s) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun s : ℝ => exp (-r*s)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) r hr
  have h₁ : Tendsto (fun s : ℝ => s*exp (-r*s)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) r hr
  constructor
  · apply squeeze_zero_norm' _ (by simpa only [mul_zero] using h₀.const_mul C)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact h s hs
  · apply squeeze_zero_norm' _ (by simpa only [mul_zero] using h₁.const_mul C)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hs]
    calc
      _ ≤ s*(C*exp (-r*s)) := mul_le_mul_of_nonneg_left (h s hs) hs
      _ = _ := by ring

end GaussianEnvelope
end

section
open Real Set Filter Topology
namespace GaussianEnvelope

theorem log_convex_squared_radius {h k l : ℝ → ℝ}
    (hp : ∀ x > 0, 0 < h x)
    (hh : ∀ x > 0, HasDerivAt h (-(2*x)*k x) x)
    (hk : ∀ x > 0, HasDerivAt k (-(2*x)*l x) x)
    (hq : ∀ x > 0, ∀ t : ℝ, 0 ≤ l x - 2*t*k x + t^2*h x) :
    ConvexOn ℝ (Ioi 0) (fun u => log (h (sqrt u))) := by
  let H := fun u => h (sqrt u)
  let K := fun u => k (sqrt u)
  let L := fun u => l (sqrt u)
  have dH (u : ℝ) (hu : 0 < u) : HasDerivAt H (-K u) u := by
    apply ((hh _ (sqrt_pos.2 hu)).comp u (hasDerivAt_sqrt hu.ne')).congr_deriv
    dsimp [K]; field_simp [(sqrt_pos.2 hu).ne']
  have dK (u : ℝ) (hu : 0 < u) : HasDerivAt K (-L u) u := by
    apply ((hk _ (sqrt_pos.2 hu)).comp u (hasDerivAt_sqrt hu.ne')).congr_deriv
    dsimp [L]; field_simp [(sqrt_pos.2 hu).ne']
  have posH (u : ℝ) (hu : 0 < u) : 0 < H u := hp _ (sqrt_pos.2 hu)
  have dlog (u : ℝ) (hu : 0 < u) := (dH u hu).log (posH u hu).ne'
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi _)
      (f' := fun u => -K u / H u)
      (f'' := fun u => ((- -L u)*H u - (-K u)*(-K u))/(H u)^2)
  · exact fun u hu => (dlog u hu).continuousAt.continuousWithinAt
  · intro u hu; rw [interior_Ioi] at hu; exact (dlog u hu).hasDerivWithinAt
  · intro u hu; rw [interior_Ioi] at hu
    exact ((dK u hu).neg.div (dH u hu) (posH u hu).ne').hasDerivWithinAt
  · intro u hu; rw [interior_Ioi] at hu
    have h := hq _ (sqrt_pos.2 hu) (K u/H u)
    change 0 ≤ L u - 2*(K u/H u)*K u + (K u/H u)^2*H u at h
    have hp' := posH u hu
    field_simp [hp'.ne'] at h
    apply div_nonneg _ (sq_nonneg _)
    nlinarith only [h, hp', mul_self_pos.mpr hp'.ne']

end GaussianEnvelope
end

section
open MeasureTheory Set Filter Topology
namespace GaussianEnvelope

theorem integrated_energy (U V W : ℝ → ℝ) (t : ℝ)
    (hU : Integrable U) (hV : Integrable V) (hW : Integrable W)
    (h : ∀ y, 0 ≤ W y - 2*t*V y + t^2*U y) :
    0 ≤ (∫ y, W y)-2*t*(∫ y, V y)+t^2*(∫ y, U y) := by
  have hn : 0 ≤ ∫ y : ℝ, W y - 2*t*V y + t^2*U y := integral_nonneg (fun y => h y)
  have hWV : Integrable (fun y => W y - 2*t*V y) := hW.sub (hV.const_mul _)
  rwa [integral_add hWV (hU.const_mul (t^2)),
    integral_sub hW (hV.const_mul (2*t)), integral_const_mul, integral_const_mul] at hn

theorem central_integral {J K : ℝ → ℝ}
    (hj : ∀ s ≥ 0, HasDerivAt J (K s) s)
    (hJ : IntegrableOn J (Ioi 0))
    (hK : IntegrableOn (fun s => s*K s) (Ioi 0))
    (ht : Tendsto (fun s => s*J s) atTop (𝓝 0)) :
    (∫ s in Ioi 0, J s) = -(∫ s in Ioi 0, s*K s) := by
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun t => t*J t) (J s+s*K s) s := by
    apply ((hasDerivAt_id s).mul (hj s hs)).congr_deriv
    simp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) hd (hJ.add hK) ht
  rw [integral_add hJ hK] at h
  simpa using (eq_neg_of_add_eq_zero_left (by simpa using h) : (∫ s in Ioi 0, J s) = _)
end GaussianEnvelope
end

section
open MeasureTheory Real Set Filter Topology
namespace GaussianEnvelope

theorem measurable_slices (P Q : Ray) (i j : ℕ) (x : ℝ) :
    StronglyMeasurable (mass (P.D i) (Q.D j) x) ∧
    StronglyMeasurable (flux (P.D i) (Q.D j) x) := by
  have A : Continuous (fun z : ℝ × ℝ => slice (P.D i) (Q.D j) x z.1 z.2) := by
    unfold slice
    exact ((P.cont i).comp (by fun_prop)).mul ((Q.cont j).comp (by fun_prop))
  have B : Continuous (fun z : ℝ × ℝ => 2*(x-z.2)*slice (P.D i) (Q.D j) x z.1 z.2) :=
    (by fun_prop : Continuous (fun z : ℝ × ℝ => 2*(x-z.2))).mul A
  exact ⟨A.stronglyMeasurable.integral_prod_right', B.stronglyMeasurable.integral_prod_right'⟩

theorem moment_integrable (P Q : Ray) (i j : ℕ) (x : ℝ) :
    IntegrableOn (mass (P.D i) (Q.D j) x) (Ioi 0) ∧
    IntegrableOn (flux (P.D i) (Q.D j) x) (Ioi 0) ∧
    IntegrableOn (fun s => s*mass (P.D i) (Q.D j) x s) (Ioi 0) := by
  obtain ⟨C,_,h⟩ := tail_bound P Q i j
  have hr := add_pos P.pos Q.pos
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul C
  have hi' : IntegrableOn (fun s : ℝ => s*exp (-(P.rate+Q.rate)*s)) (Ioi 0) := by
    simpa only [rpow_one] using (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s:=1) (p:=1) (by norm_num) (by norm_num) hr)
  obtain ⟨hm,hf⟩ := measurable_slices P Q i j x
  refine ⟨hi.mono' hm.aestronglyMeasurable ?_,hi.mono' hf.aestronglyMeasurable ?_,
    (hi'.const_mul C).mono' (stronglyMeasurable_id.mul hm).aestronglyMeasurable ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (h x s hs.le).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (h x s hs.le).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hs.le]
    calc
      _ ≤ s*(C*exp (-(P.rate+Q.rate)*s)) := mul_le_mul_of_nonneg_left (h x s hs.le).1 hs.le
      _ = _ := by ring

noncomputable def momentOne (P Q : Ray) (x : ℝ) := ∫ s in Ioi 0, mass (P.D 1) (Q.D 1) x s
noncomputable def momentTwo (P Q : Ray) (x : ℝ) := ∫ s in Ioi 0, s*mass (P.D 2) (Q.D 2) x s

theorem first_moment_deriv (P Q : Ray) (x : ℝ) : HasDerivAt
    (fun u => mass (P.D 0) (Q.D 0) u 0) (-(2*x)*momentOne P Q x) x := by
  obtain ⟨C,_,h⟩ := tail_bound P Q 0 1
  have hz := (tail_zero (add_pos P.pos Q.pos) (fun s hs => (h x s hs).2)).1
  exact (spatial_derivative P Q 0 0 x 0 (by norm_num)).congr_deriv
    (flux_eq_shift_integral x (shift_derivative P Q 0 0 x) (moment_integrable P Q 1 1 x).1 hz)

theorem second_moment_deriv (P Q : Ray) (x : ℝ) :
    HasDerivAt (momentOne P Q) (-(2*x)*momentTwo P Q x) x := by
  obtain ⟨C,_,h⟩ := tail_bound P Q 1 2
  have hr := add_pos P.pos Q.pos
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul C
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=univ)
    (F := fun u s => mass (P.D 1) (Q.D 1) u s)
    (F' := fun u s => flux (P.D 1) (Q.D 2) u s) univ_mem
    (Eventually.of_forall fun u => (measurable_slices P Q 1 1 u).1.aestronglyMeasurable)
    (moment_integrable P Q 1 1 x).1 (measurable_slices P Q 1 2 x).2.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact fun u _ => (h u s hs.le).2)
    hi (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact fun u _ =>
      spatial_derivative P Q 1 1 u s (by linarith [mem_Ioi.mp hs]))).2
  apply hd.congr_deriv
  have hk := ((moment_integrable P Q 2 2 x).2.2.const_mul (2*x))
  have hk' : IntegrableOn (fun s => s*(2*x*mass (P.D 2) (Q.D 2) x s)) (Ioi 0) := by
    rw [show (fun s => s*(2*x*mass (P.D 2) (Q.D 2) x s)) =
        (fun s => (2*x)*(s*mass (P.D 2) (Q.D 2) x s)) by funext; ring]
    exact hk
  have hc := central_integral (shift_derivative P Q 1 1 x) (moment_integrable P Q 1 2 x).2.1
    hk' (tail_zero hr (fun s hs => (h x s hs).2)).2
  rw [hc, show (fun s => s*(2*x*mass (P.D 2) (Q.D 2) x s)) =
      (fun s => (2*x)*(s*mass (P.D 2) (Q.D 2) x s)) by funext; ring, integral_const_mul]
  unfold momentTwo; ring

end GaussianEnvelope
end

section
open MeasureTheory Real Set Filter Topology
namespace GaussianEnvelope

theorem joint_weighted (P Q : Ray) (i j : ℕ) (x : ℝ) (w : ℝ → ℝ)
    (hw : Continuous w) (hw0 : ∀ s ≥ 0, 0 ≤ w s)
    (hi : IntegrableOn (fun s => w s * exp (-(P.rate+Q.rate)*s)) (Ioi 0)) :
    Integrable (fun z : ℝ × ℝ => w z.1 * slice (P.D i) (Q.D j) x z.1 z.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  obtain ⟨C,_,h⟩ := kernel_controls P Q i j
  have hc : Continuous (fun z : ℝ × ℝ => slice (P.D i) (Q.D j) x z.1 z.2) := by
    unfold slice
    exact ((P.cont i).comp (by fun_prop)).mul ((Q.cont j).comp (by fun_prop))
  apply (hi.mul_prod ((major_int P).const_mul C)).mono'
    ((hw.comp continuous_fst).mul hc).aestronglyMeasurable
  have hs : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Ioi (0:ℝ))).prod volume, 0 < z.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using ae_of_all _ (fun _ => hs)
  filter_upwards [hs] with z hz
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 _ hz.le)]
  calc
    _ ≤ w z.1 * (C*major P z.2*exp (-(P.rate+Q.rate)*z.1)) :=
      mul_le_mul_of_nonneg_left (h x z.1 z.2 (by linarith)).1 (hw0 _ hz.le)
    _ = _ := by ring

theorem slice_weighted (P Q : Ray) (i j : ℕ) (x y : ℝ) (w : ℝ → ℝ)
    (hw : Continuous w) (hw0 : ∀ s ≥ 0, 0 ≤ w s)
    (hi : IntegrableOn (fun s => w s * exp (-(P.rate+Q.rate)*s)) (Ioi 0)) :
    IntegrableOn (fun s => w s * slice (P.D i) (Q.D j) x s y) (Ioi 0) := by
  obtain ⟨C,_,h⟩ := kernel_controls P Q i j
  have hc : Continuous (fun s => slice (P.D i) (Q.D j) x s y) := by
    unfold slice
    exact ((P.cont i).comp (by fun_prop)).mul ((Q.cont j).comp (by fun_prop))
  apply (hi.const_mul (C*major P y)).mono' (hw.mul hc).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 _ hs.le)]
  calc
    _ ≤ w s * (C*major P y*exp (-(P.rate+Q.rate)*s)) :=
      mul_le_mul_of_nonneg_left (h x s y (by linarith [hs.le])).1 (hw0 _ hs.le)
    _ = _ := by ring

end GaussianEnvelope
end

section
open MeasureTheory Real Set Filter Topology
namespace GaussianEnvelope

noncomputable def slope (P : Ray) (u : ℝ) := -P.D 1 u / P.D 0 u
noncomputable def slopeD (P : Ray) (u : ℝ) := ((P.D 1 u)^2 - P.D 2 u * P.D 0 u)/(P.D 0 u)^2

structure GoodRay extends Ray where
  val_pos : ∀ u ≥ 0, 0 < D 0 u
  slope_pos : ∀ u ≥ 0, 0 < slope toRay u
  log_conv : ∀ u ≥ 0, slopeD toRay u ≤ 0
  capped : ∃ B, ∀ u ≥ 0, slope toRay u ≤ B

theorem slope_deriv (P : GoodRay) (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (slope P.toRay) (slopeD P.toRay u) u := by
  apply (((P.diff 1 u).neg).div (P.diff 0 u) (P.val_pos u hu).ne').congr_deriv
  unfold slopeD
  simp only [Pi.neg_apply]
  ring

theorem cost_bounded {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : a ≤ A) (hB : b ≤ B) :
    |cost a b| ≤ A*B^2 := by
  have hp : 0 < a+b := add_pos ha hb
  unfold cost
  rw [abs_of_nonneg (by positivity)]
  apply le_trans (b := a*b^2)
  · apply (div_le_iff₀ hp).2
    nlinarith only [mul_nonneg (mul_nonneg ha.le (sq_nonneg b)) hb.le]
  · exact mul_le_mul hA (pow_le_pow_left₀ hb.le hB 2) (sq_nonneg _) (ha.le.trans hA)

theorem boundary_cost (P Q : GoodRay) (x y t : ℝ) :
    let m := fun s => slice (P.D 0) (Q.D 0) x s y
    let a := fun s => slope P.toRay (y^2+s)
    let b := fun s => slope Q.toRay ((x-y)^2+s)
    Tendsto (fun s => t^2*m s - s*m s*cost (a s) (b s)) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨C,hC,h⟩ := kernel_controls P.toRay Q.toRay 0 0
  obtain ⟨A,hA⟩ := P.capped
  obtain ⟨B,hB⟩ := Q.capped
  let m := fun s => slice (P.D 0) (Q.D 0) x s y
  let d := fun s => cost (slope P.toRay (y^2+s)) (slope Q.toRay ((x-y)^2+s))
  have hm (s : ℝ) (hs : 0 ≤ s) : |m s| ≤ C*major P.toRay y*exp (-(P.rate+Q.rate)*s) :=
    (h x s y (by linarith)).1
  have hd (s : ℝ) (hs : 0 ≤ s) : |d s| ≤ A*B^2 := by
    have hu : 0 ≤ y^2+s := by positivity
    have hv : 0 ≤ (x-y)^2+s := by positivity
    exact cost_bounded (P.slope_pos _ hu) (Q.slope_pos _ hv) (hA _ hu) (hB _ hv)
  have hmd (s : ℝ) (hs : 0 ≤ s) :
      |m s*d s| ≤ (C*major P.toRay y*(A*B^2))*exp (-(P.rate+Q.rate)*s) := by
    rw [abs_mul]
    calc
      _ ≤ (C*major P.toRay y*exp (-(P.rate+Q.rate)*s))*(A*B^2) :=
        mul_le_mul (hm s hs) (hd s hs) (abs_nonneg _) (mul_nonneg (mul_nonneg hC (exp_pos _).le) (exp_pos _).le)
      _ = _ := by ring
  have hr := add_pos P.pos Q.pos
  have hb := ((tail_zero hr hm).1.const_mul (t^2)).sub (tail_zero hr hmd).2
  simpa only [mul_zero,sub_zero,mul_assoc,m,d] using hb

end GaussianEnvelope
end

section
open MeasureTheory Real Set Filter Topology
namespace GaussianEnvelope

theorem unweight_exp {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (1:ℝ)*exp (-r*s)) (Ioi 0) := by
  simpa using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0

theorem weight_exp {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => s*exp (-r*s)) (Ioi 0) := by
  simpa only [rpow_one] using (integrableOn_rpow_mul_exp_neg_mul_rpow
    (s:=1) (p:=1) (by norm_num) (by norm_num) hr)

theorem local_energy (P Q : GoodRay) (x y t : ℝ) :
    0 ≤ (∫ s in Ioi 0, s*slice (P.D 2) (Q.D 2) x s y) -
      2*t*(∫ s in Ioi 0, slice (P.D 1) (Q.D 1) x s y) + t^2*slice (P.D 0) (Q.D 0) x 0 y := by
  let u := fun s : ℝ => y^2+s
  let v := fun s : ℝ => (x-y)^2+s
  let a := fun s => slope P.toRay (u s)
  let b := fun s => slope Q.toRay (v s)
  have hu (s : ℝ) (hs : 0 ≤ s) : 0 ≤ u s := add_nonneg (sq_nonneg _) hs
  have hv (s : ℝ) (hs : 0 ≤ s) : 0 ≤ v s := add_nonneg (sq_nonneg _) hs
  have du (s : ℝ) : HasDerivAt u 1 s := (hasDerivAt_id s).const_add _
  have dv (s : ℝ) : HasDerivAt v 1 s := (hasDerivAt_id s).const_add _
  apply shifted_quadratic (fun s => slice (P.D 0) (Q.D 0) x s y) a b
    (fun s => slopeD P.toRay (u s)) (fun s => slopeD Q.toRay (v s))
  · intro s hs
    apply (((P.diff 0 (u s)).comp s (du s)).mul ((Q.diff 0 (v s)).comp s (dv s))).congr_deriv
    change _ = -(-P.D 1 (u s)/P.D 0 (u s) + -Q.D 1 (v s)/Q.D 0 (v s))*(P.D 0 (u s)*Q.D 0 (v s))
    simp only [Function.comp_apply,mul_one]
    field_simp [(P.val_pos _ (hu s hs)).ne',(Q.val_pos _ (hv s hs)).ne'] <;> ring
  · intro s hs
    apply ((slope_deriv P _ (hu s hs)).comp s (du s)).congr_deriv
    exact mul_one _
  · intro s hs
    apply ((slope_deriv Q _ (hv s hs)).comp s (dv s)).congr_deriv
    exact mul_one _
  · exact fun s hs => mul_nonneg (P.val_pos _ (hu s hs)).le (Q.val_pos _ (hv s hs)).le
  · exact fun s hs => add_pos (P.slope_pos _ (hu s hs)) (Q.slope_pos _ (hv s hs))
  · exact fun s hs => P.log_conv _ (hu s hs)
  · exact fun s hs => Q.log_conv _ (hv s hs)
  · intro s hs
    change s*(P.D 2 (u s)*Q.D 2 (v s)) = s*(P.D 0 (u s)*Q.D 0 (v s))*(_-_)*(_-_)
    dsimp only [a,b,slope,slopeD]
    field_simp [(P.val_pos _ (hu s hs)).ne',(Q.val_pos _ (hv s hs)).ne'] <;> ring
  · intro s hs
    change P.D 1 (u s)*Q.D 1 (v s) = P.D 0 (u s)*Q.D 0 (v s)*a s*b s
    dsimp only [a,b,slope]
    field_simp [(P.val_pos _ (hu s hs)).ne',(Q.val_pos _ (hv s hs)).ne'] <;> ring
  · exact slice_weighted P.toRay Q.toRay 2 2 x y id continuous_id (fun _ hs => hs) (weight_exp (add_pos P.pos Q.pos))
  · simpa only [one_mul] using slice_weighted P.toRay Q.toRay 1 1 x y (fun _ => 1) continuous_const
      (fun _ _ => by norm_num) (unweight_exp (add_pos P.pos Q.pos))
  · exact boundary_cost P Q x y t

end GaussianEnvelope
end

section
open MeasureTheory Real Set Filter Topology
namespace GaussianEnvelope

theorem smooth_convolution (P Q : GoodRay) : ConvexOn ℝ (Ioi 0)
    (fun u => log (mass (P.D 0) (Q.D 0) (sqrt u) 0)) := by
  apply log_convex_squared_radius (h := fun x => mass (P.D 0) (Q.D 0) x 0) (k := momentOne P.toRay Q.toRay) (l := momentTwo P.toRay Q.toRay)
  · intro x _
    have hpos (y : ℝ) : 0 < slice (P.D 0) (Q.D 0) x 0 y :=
      mul_pos (P.val_pos _ (by positivity)) (Q.val_pos _ (by positivity))
    exact integral_pos_of_integrable_nonneg_nonzero (slice_cont P.toRay Q.toRay 0 0 x 0)
      (all_integrable P.toRay Q.toRay 0 0 x 0 (by norm_num)).1 (fun y => (hpos y).le) (hpos 0).ne'
  · exact fun x _ => first_moment_deriv P.toRay Q.toRay x
  · exact fun x _ => second_moment_deriv P.toRay Q.toRay x
  intro x _ t
  have hr := add_pos P.pos Q.pos
  have h₁ : Integrable (fun z : ℝ × ℝ => slice (P.D 1) (Q.D 1) x z.1 z.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
    simpa only [one_mul] using joint_weighted P.toRay Q.toRay 1 1 x (fun _ => 1) continuous_const
      (fun _ _ => by norm_num) (unweight_exp hr)
  have h₂ := joint_weighted P.toRay Q.toRay 2 2 x id continuous_id (fun _ hs => hs) (weight_exp hr)
  let V := fun y => ∫ s in Ioi 0, slice (P.D 1) (Q.D 1) x s y
  let W := fun y => ∫ s in Ioi 0, s*slice (P.D 2) (Q.D 2) x s y
  have he := integrated_energy (slice (P.D 0) (Q.D 0) x 0) V W t
    (all_integrable P.toRay Q.toRay 0 0 x 0 (by norm_num)).1 h₁.integral_prod_right
    h₂.integral_prod_right (local_energy P Q x · t)
  have e₁ : momentOne P.toRay Q.toRay x = ∫ y, V y :=
    integral_integral_swap (f := fun s y => slice (P.D 1) (Q.D 1) x s y) h₁
  have e₂ : momentTwo P.toRay Q.toRay x = ∫ y, W y := by
    rw [← integral_integral_swap (f := fun s y => s*slice (P.D 2) (Q.D 2) x s y) h₂]
    unfold momentTwo mass
    simp only [integral_const_mul]
  rw [e₁,e₂]
  exact he

end GaussianEnvelope
end

section
open Real
namespace GaussianEnvelope

/-- Polynomial expressions in the normalized exponential weights. -/
inductive WeightPoly (ι : Type*) where
  | C (c : ℝ)
  | X (i : ι)
  | add (p q : WeightPoly ι)
  | mul (p q : WeightPoly ι)

namespace WeightPoly
variable {ι : Type*}

noncomputable def eval (w : ι → ℝ) : WeightPoly ι → ℝ
  | C c => c
  | X i => w i
  | add p q => eval w p + eval w q
  | mul p q => eval w p * eval w q

def along (v : ι → WeightPoly ι) : WeightPoly ι → WeightPoly ι
  | C _ => C 0
  | X i => v i
  | add p q => add (along v p) (along v q)
  | mul p q => add (mul (along v p) q) (mul p (along v q))

theorem chain (p : WeightPoly ι) (v : ι → WeightPoly ι) (w : ℝ → ι → ℝ) (u : ℝ)
    (h : ∀ i, HasDerivAt (fun t => w t i) (eval (w u) (v i)) u) :
    HasDerivAt (fun t => eval (w t) p) (eval (w u) (along v p)) u := by
  induction p with
  | C c => exact hasDerivAt_const _ _
  | X i => exact h i
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

theorem bounded (p : WeightPoly ι) : ∃ A ≥ (0:ℝ), ∀ w : ι → ℝ,
    (∀ i, |w i| ≤ 1) → |eval w p| ≤ A := by
  induction p with
  | C c => exact ⟨|c|,abs_nonneg _,fun _ _ => le_rfl⟩
  | X i => exact ⟨1,by norm_num,fun _ h => h i⟩
  | add p q hp hq =>
    obtain ⟨A,hA,ha⟩ := hp
    obtain ⟨B,hB,hb⟩ := hq
    exact ⟨A+B,add_nonneg hA hB,fun w hw => (abs_add_le _ _).trans (add_le_add (ha w hw) (hb w hw))⟩
  | mul p q hp hq =>
    obtain ⟨A,hA,ha⟩ := hp
    obtain ⟨B,hB,hb⟩ := hq
    refine ⟨A*B,mul_nonneg hA hB,fun w hw => ?_⟩
    exact (abs_mul _ _).le.trans (mul_le_mul (ha w hw) (hb w hw) (abs_nonneg _) hA)

def derivativeFactors (rate : WeightPoly ι) (v : ι → WeightPoly ι) : ℕ → WeightPoly ι
  | 0 => C 1
  | n+1 => let p := derivativeFactors rate v n
           add (mul rate p) (along v p)

noncomputable def makeRay (w : ℝ → ι → ℝ) (v : ι → WeightPoly ι)
    (h : ℝ → ℝ) (rate : WeightPoly ι) (r : ℝ) (hr : 0 < r)
    (hw : ∀ u i, HasDerivAt (fun t => w t i) (eval (w u) (v i)) u)
    (hd : ∀ u, HasDerivAt h (h u*eval (w u) rate) u)
    (hw1 : ∀ u i, |w u i| ≤ 1)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ u ≥ -1, |h u| ≤ C * exp (-r*u)) : Ray where
  D n u := h u * eval (w u) (derivativeFactors rate v n)
  rate := r
  pos := hr
  diff n u := by
    apply ((hd u).mul (chain (derivativeFactors rate v n) v w u (hw u))).congr_deriv
    simp only [derivativeFactors,eval]
    ring
  bound n := by
    obtain ⟨A,hA,ha⟩ := bounded (derivativeFactors rate v n)
    refine ⟨C*A,mul_nonneg hC hA,fun u hu => ?_⟩
    rw [abs_mul]
    calc
      _ ≤ (C*exp (-r*u))*A := mul_le_mul (hB u hu) (ha (w u) (hw1 u)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
end WeightPoly
end GaussianEnvelope
end

section
open Real Finset
namespace GaussianEnvelope.Soft
variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def E (k : ℝ) (c a : ι → ℝ) (i : ι) (u : ℝ) := exp (k*(c i - a i*u))
noncomputable def S (k : ℝ) (c a : ι → ℝ) (u : ℝ) := ∑ i, E k c a i u
noncomputable def weight (k : ℝ) (c a : ι → ℝ) (u : ℝ) (i : ι) := E k c a i u / S k c a u
noncomputable def mean (k : ℝ) (c a : ι → ℝ) (u : ℝ) := ∑ i, a i * weight k c a u i
noncomputable def H (k : ℝ) (c a : ι → ℝ) (u : ℝ) := exp (log (S k c a u) / k)

theorem Spos (k : ℝ) (c a : ι → ℝ) (u : ℝ) : 0 < S k c a u :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem wpos (k : ℝ) (c a : ι → ℝ) (u : ℝ) (i : ι) : 0 < weight k c a u i :=
  div_pos (exp_pos _) (Spos k c a u)

theorem wsum (k : ℝ) (c a : ι → ℝ) (u : ℝ) : ∑ i, weight k c a u i = 1 := by
  simp only [weight,← Finset.sum_div]
  exact div_self (Spos k c a u).ne'

theorem wle (k : ℝ) (c a : ι → ℝ) (u : ℝ) (i : ι) : |weight k c a u i| ≤ 1 := by
  rw [abs_of_pos (wpos k c a u i), ← wsum k c a u]
  exact single_le_sum (fun j _ => (wpos k c a u j).le) (mem_univ i)

theorem dE (k : ℝ) (c a : ι → ℝ) (i : ι) (u : ℝ) :
    HasDerivAt (E k c a i) ((-k*a i)*E k c a i u) u := by
  apply ((((hasDerivAt_id u).const_mul (a i)).const_sub (c i)).const_mul k).exp.congr_deriv
  simp [E]; ring

theorem dS (k : ℝ) (c a : ι → ℝ) (u : ℝ) :
    HasDerivAt (S k c a) ((-k*mean k c a u)*S k c a u) u := by
  apply (HasDerivAt.fun_sum (u:=univ) (fun i _ => dE k c a i u)).congr_deriv
  unfold mean weight
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(Spos k c a u).ne'] <;> ring

theorem dweight (k : ℝ) (c a : ι → ℝ) (u : ℝ) (i : ι) :
    HasDerivAt (fun t => weight k c a t i)
      (k*weight k c a u i*(mean k c a u-a i)) u := by
  apply ((dE k c a i u).div (dS k c a u) (Spos k c a u).ne').congr_deriv
  unfold weight
  field_simp [(Spos k c a u).ne'] <;> ring

theorem dH (k : ℝ) (hk : k ≠ 0) (c a : ι → ℝ) (u : ℝ) :
    HasDerivAt (H k c a) (H k c a u*(-mean k c a u)) u := by
  apply ((((dS k c a u).log (Spos k c a u).ne').div_const k).exp).congr_deriv
  simp only [H,Pi.div_apply]
  field_simp [hk,(Spos k c a u).ne'] <;> ring

theorem dmean (k : ℝ) (c a : ι → ℝ) (u : ℝ) :
    HasDerivAt (mean k c a)
      (∑ i, a i*(k*weight k c a u i*(mean k c a u-a i))) u :=
  HasDerivAt.fun_sum (fun i _ => (dweight k c a u i).const_mul (a i))

theorem dmean_nonpos (k : ℝ) (hk : 0 ≤ k) (c a : ι → ℝ) (u : ℝ) :
    (∑ i, a i*(k*weight k c a u i*(mean k c a u-a i))) ≤ 0 := by
  let m := mean k c a u
  let w := weight k c a u
  have hm : ∑ i, a i*w i = m := rfl
  have hw : ∑ i, w i = 1 := wsum k c a u
  have hv : 0 ≤ ∑ i, k*w i*(a i-m)^2 :=
    sum_nonneg (fun i _ => mul_nonneg (mul_nonneg hk (wpos k c a u i).le) (sq_nonneg _))
  change ∑ i, a i*(k*w i*(m-a i)) ≤ 0
  have eqn : (∑ i, a i*(k*w i*(m-a i))) + (∑ i, k*w i*(a i-m)^2) =
      (k*m^2)*(∑ i, w i) - (k*m)*(∑ i, a i*w i) := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hm,hw] at eqn
  nlinarith only [eqn,hv]
end GaussianEnvelope.Soft
end

section
open Real Finset
namespace GaussianEnvelope.Soft
variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def L (c a : ι → ℝ) (u : ℝ) :=
  univ.sup' univ_nonempty (fun i => c i-a i*u)

theorem envelope_bounds (k : ℝ) (hk : 0 < k) (c a : ι → ℝ) (u : ℝ) :
    exp (L c a u) ≤ H k c a u ∧
    H k c a u ≤ exp (log (Fintype.card ι : ℝ)/k) * exp (L c a u) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have he (i : ι) : E k c a i u ≤ exp (k*L c a u) := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (le_sup' (fun j => c j-a j*u) (mem_univ i)) hk.le
  have hS : S k c a u ≤ (Fintype.card ι : ℝ) * exp (k*L c a u) := by
    unfold S
    exact (sum_le_sum (fun i _ => he i)).trans_eq (by simp)
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => c i-a i*u)
  have hm : exp (k*L c a u) ≤ S k c a u := by
    unfold L; rw [hi]
    exact single_le_sum (f:=fun j => E k c a j u) (fun j _ => (exp_pos _).le) (mem_univ i)
  have hlog := log_le_log (exp_pos _) hm
  have hlog' := log_le_log (Spos k c a u) hS
  rw [log_exp] at hlog
  rw [log_mul hcard.ne' (exp_pos _).ne',log_exp] at hlog'
  unfold H
  constructor
  · exact exp_le_exp.mpr ((le_div_iff₀ hk).mpr (by linarith))
  · rw [← exp_add]
    apply exp_le_exp.mpr
    apply (div_le_iff₀ hk).mpr
    field_simp [hk.ne']
    linarith

theorem exp_tail (c a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ r > (0:ℝ), ∃ B : ℝ, ∀ u ≥ -1, L c a u ≤ B - r*u := by
  let r := univ.inf' univ_nonempty a
  let B := univ.sup' univ_nonempty (fun i => c i+a i)
  have hr : 0 < r := (lt_inf'_iff _).mpr (fun i _ => ha i)
  refine ⟨r,hr,B,fun u hu => sup'_le _ _ (fun i _ => ?_)⟩
  have hlow : r ≤ a i := inf'_le _ (mem_univ i)
  have hhigh : c i+a i ≤ B := le_sup' (fun j => c j+a j) (mem_univ i)
  nlinarith only [hr,hhigh,mul_nonneg (sub_nonneg.mpr hlow) (show 0 ≤ u+1 by linarith)]

end GaussianEnvelope.Soft
end

section
open Real Finset
namespace GaussianEnvelope.Soft
variable {ι : Type*} [Fintype ι] [Nonempty ι]
open WeightPoly

private theorem linear_poly (a : ι → ℝ) (s : Finset ι) :
    ∃ p : WeightPoly ι, ∀ w : ι → ℝ, eval w p = ∑ i ∈ s, a i*w i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.C 0,fun _ => by simp [eval]⟩
  | insert i s hi ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨.add (.mul (.C (a i)) (.X i)) p,fun w => by simp [eval,hp,hi]⟩

theorem exists_goodRay (k : ℝ) (hk : 0 < k) (c a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ P : GoodRay, P.D 0 = H k c a := by
  classical
  obtain ⟨p,hp⟩ := linear_poly a univ
  let w := weight k c a
  have hpw (u : ℝ) : eval (w u) p = mean k c a u := hp _
  let rate : WeightPoly ι := .mul (.C (-1)) p
  let flow (i : ι) : WeightPoly ι := .mul (.mul (.C k) (.X i)) (.add p (.C (-a i)))
  have hflow (u : ℝ) (i : ι) : HasDerivAt (fun t => w t i) (eval (w u) (flow i)) u := by
    apply (dweight k c a u i).congr_deriv
    simp [flow,eval,hpw,w,sub_eq_add_neg,mean,hp]
  have hd (u : ℝ) : HasDerivAt (H k c a) (H k c a u*eval (w u) rate) u := by
    simpa only [rate,eval,hpw,neg_one_mul] using dH k hk.ne' c a u
  obtain ⟨r,hr,B,hB⟩ := exp_tail c a ha
  let C := exp (log (Fintype.card ι : ℝ)/k)*exp B
  have hsize (u : ℝ) (hu : -1 ≤ u) : |H k c a u| ≤ C*exp (-r*u) := by
    rw [abs_of_pos (show 0 < H k c a u from exp_pos _)]
    apply (envelope_bounds k hk c a u).2.trans
    calc
      _ ≤ exp (log (Fintype.card ι : ℝ)/k)*exp (B-r*u) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hB u hu)) (exp_pos _).le
      _ = _ := by dsimp only [C]; rw [show B-r*u = B + (-r*u) by ring,exp_add]; ring
  let P := makeRay w flow (H k c a) rate r hr hflow hd (wle k c a) C (by dsimp [C]; positivity) hsize
  have h0 : P.D 0 = H k c a := by
    funext u
    change H k c a u * 1 = _
    exact mul_one _
  have h1 (u : ℝ) : P.D 1 u = H k c a u*(-mean k c a u) := by
    have hh := P.diff 0 u
    rw [h0] at hh
    exact hh.unique (dH k hk.ne' c a u)
  have hs : slope P = mean k c a := by
    funext u
    rw [slope,h1,h0]
    have hn : H k c a u ≠ 0 := (exp_pos _).ne'
    field_simp [hn]
  have cap (u : ℝ) : mean k c a u ≤ univ.sup' univ_nonempty a := by
    unfold mean
    calc
      _ ≤ ∑ i, (univ.sup' univ_nonempty a)*w u i :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (le_sup' _ (mem_univ i)) (wpos k c a u i).le)
      _ = _ := by rw [← mul_sum,show ∑ i, w u i = 1 from wsum k c a u,mul_one]
  refine ⟨{toRay := P, val_pos := ?_, slope_pos := ?_, log_conv := ?_, capped := ?_},h0⟩
  · intro u _; rw [h0]; exact exp_pos _
  · intro u _; rw [hs]; exact sum_pos (fun i _ => mul_pos (ha i) (wpos k c a u i)) univ_nonempty
  · intro u _
    have pos : 0 < P.D 0 u := h0 ▸ exp_pos _
    have dq : HasDerivAt (slope P) (slopeD P u) u := by
      apply (((P.diff 1 u).neg).div (P.diff 0 u) pos.ne').congr_deriv
      unfold slopeD
      simp only [Pi.neg_apply]
      ring
    rw [hs] at dq
    rw [dq.unique (dmean k c a u)]
    exact dmean_nonpos k hk.le c a u
  · exact ⟨_,fun u _ => hs ▸ cap u⟩
end GaussianEnvelope.Soft
end

section
open Real Set Filter Topology MeasureTheory Finset
namespace GaussianEnvelope.Soft

/-- The same multiplicative approximation holds after integrating a positive density. -/
theorem log_integral_error {f g : ℝ → ℝ} (hf : Continuous f) (hg : Integrable g)
    (hp : ∀ y, 0 < f y) {e : ℝ} (hle : ∀ y, f y ≤ g y) (hge : ∀ y, g y ≤ exp e * f y) :
    log (∫ y, f y) ≤ log (∫ y, g y) ∧ log (∫ y, g y) ≤ log (∫ y, f y) + e := by
  have hi : Integrable f := hg.mono' hf.aestronglyMeasurable (ae_of_all _ fun y => by
    simpa only [Real.norm_of_nonneg (hp y).le] using hle y)
  have pos := integral_pos_of_integrable_nonneg_nonzero hf hi (fun y => (hp y).le) (hp 0).ne'
  have le₁ := integral_mono hi hg hle
  have le₂ := integral_mono hg (hi.const_mul (exp e)) hge
  rw [integral_const_mul] at le₂
  refine ⟨log_le_log pos le₁,?_⟩
  have hl := log_le_log (pos.trans_le le₁) le₂
  rwa [log_mul (exp_pos _).ne' pos.ne',log_exp,add_comm] at hl

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
noncomputable def envelope (c a : ι → ℝ) (u : ℝ) := exp (L c a u)
noncomputable def Z (p q : ℝ → ℝ) (u : ℝ) := log (mass p q (sqrt u) 0)

theorem cont_env (c a : ι → ℝ) : Continuous (envelope c a) := by
  apply continuous_exp.comp
  exact Continuous.finset_sup'_apply univ_nonempty
    (fun i _ => continuous_const.sub (continuous_const.mul continuous_id'))

theorem error (c a : ι → ℝ) (d b : κ → ℝ) (k : ℝ) (hk : 0 < k) (u : ℝ)
    (hi : Integrable (slice (H k c a) (H k d b) (sqrt u) 0)) :
    Z (envelope c a) (envelope d b) u ≤ Z (H k c a) (H k d b) u ∧
    Z (H k c a) (H k d b) u ≤ Z (envelope c a) (envelope d b) u +
      (log (Fintype.card ι : ℝ)+log (Fintype.card κ : ℝ))/k := by
  apply log_integral_error (g := slice (H k c a) (H k d b) (sqrt u) 0)
    (f := slice (envelope c a) (envelope d b) (sqrt u) 0) _ hi
  · intro y; exact mul_pos (exp_pos _) (exp_pos _)
  · intro y
    exact mul_le_mul (envelope_bounds k hk c a _).1 (envelope_bounds k hk d b _).1
      (exp_pos _).le (exp_pos _).le
  · intro y
    have hbnd := mul_le_mul (envelope_bounds k hk c a (y^2+0)).2
      (envelope_bounds k hk d b ((sqrt u-y)^2+0)).2 (exp_pos _).le
      (mul_nonneg (exp_pos _).le (exp_pos _).le)
    dsimp only [slice,envelope]
    rw [add_div,exp_add]
    exact hbnd.trans_eq (by ring)
  · unfold slice
    exact ((cont_env c a).comp (by fun_prop)).mul ((cont_env d b).comp (by fun_prop))

end GaussianEnvelope.Soft
end

section
open Real Set Filter Topology MeasureTheory
namespace GaussianEnvelope.Soft
variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

theorem finite_convolution (c a : ι → ℝ) (d b : κ → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ConvexOn ℝ (Ioi 0) (Z (envelope c a) (envelope d b)) := by
  let k (n : ℕ) : ℝ := n+1
  let A (n : ℕ) := H (k n) c a
  let B (n : ℕ) := H (k n) d b
  have close (n : ℕ) : ConvexOn ℝ (Ioi 0) (Z (A n) (B n)) ∧
      ∀ u, Z (envelope c a) (envelope d b) u ≤ Z (A n) (B n) u ∧
        Z (A n) (B n) u ≤ Z (envelope c a) (envelope d b) u +
          (log (Fintype.card ι : ℝ)+log (Fintype.card κ : ℝ))/k n := by
    have hpos : 0 < k n := by dsimp [k]; positivity
    obtain ⟨P,hP⟩ := exists_goodRay (k n) hpos c a ha
    obtain ⟨Q,hQ⟩ := exists_goodRay (k n) hpos d b hb
    constructor
    · change ConvexOn ℝ (Ioi 0) (fun u => log (mass (H (k n) c a) (H (k n) d b) (sqrt u) 0))
      rw [← hP,← hQ]
      exact smooth_convolution P Q
    · intro u
      apply error c a d b _ hpos
      rw [← hP,← hQ]
      exact (all_integrable P.toRay Q.toRay 0 0 (sqrt u) 0 (by norm_num)).1
  let C := log (Fintype.card ι : ℝ)+log (Fintype.card κ : ℝ)
  have hlim (u : ℝ) : Tendsto (fun n => Z (A n) (B n) u) atTop
      (𝓝 (Z (envelope c a) (envelope d b) u)) := by
    have he : Tendsto (fun n : ℕ => C/k n) atTop (𝓝 0) := by
      simpa only [Function.comp_def,k,Nat.cast_add,Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using he.const_add (Z (envelope c a) (envelope d b) u))
      (fun n => ((close n).2 u).1) (fun n => ((close n).2 u).2)
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy r s hr hs hrs
  exact le_of_tendsto_of_tendsto (hlim _)
    (((hlim x).const_mul r).add ((hlim y).const_mul s))
    (Eventually.of_forall fun n => (close n).1.2 hx hy hr hs hrs)

theorem finite_secants (m n : ℕ) (c a : Fin (m+1) → ℚ) (d b : Fin (n+1) → ℚ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    let P := fun x : ℝ => exp (Finset.univ.sup' Finset.univ_nonempty (fun i => (c i : ℝ)-(a i : ℝ)*x^2))
    let Q := fun x : ℝ => exp (Finset.univ.sup' Finset.univ_nonempty (fun i => (d i : ℝ)-(b i : ℝ)*x^2))
    let L := fun t : ℝ => log (∫ y, P y*Q (sqrt t-y))
    ∀ u v w : ℚ, 0 < u → u < v → v < w →
      ((w:ℝ)-u)*L v ≤ ((w:ℝ)-v)*L u+((v:ℝ)-u)*L w := by
  intro P Q L u v w hu huv hvw
  have hpos : (0:ℝ) < u := by exact_mod_cast hu
  have h₁ : (u:ℝ) < v := by exact_mod_cast huv
  have h₂ : (v:ℝ) < w := by exact_mod_cast hvw
  have hc := finite_convolution (fun i => (c i : ℝ)) (fun i => (a i : ℝ))
    (fun i => (d i : ℝ)) (fun i => (b i : ℝ))
    (fun i => by exact_mod_cast ha i) (fun i => by exact_mod_cast hb i)
  have h := hc.slope_mono_adjacent hpos (hpos.trans (h₁.trans h₂)) h₁ h₂
  simp only [Z,mass,slice,envelope,add_zero] at h
  change (L v-L u)/((v:ℝ)-u) ≤ (L w-L v)/((w:ℝ)-v) at h
  have h' := (div_le_div_iff₀ (sub_pos.mpr h₁) (sub_pos.mpr h₂)).mp h
  linarith
end GaussianEnvelope.Soft
end

section
open Set Filter Topology Finset
namespace GaussianEnvelope

/- Finite minorant exhaustion as proposed by @para1lel following @ilpoli.
   We select the right derivative using the one-sided slope bounds. -/
theorem support_line {F : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) F) {x : ℝ} (hx : 0 < x) :
    ∃ a b : ℝ, a*x+b = F x ∧ ∀ t ≥ 0, a*t+b ≤ F t := by
  have hxs : x ∈ interior (Ici (0:ℝ)) := by rwa [interior_Ici,Set.mem_Ioi]
  let a := derivWithin F (Ioi x) x
  refine ⟨a,F x-a*x,by ring,?_⟩
  intro t ht
  rcases lt_trichotomy t x with h | rfl | h
  · have hh := (hc.slope_le_leftDeriv_of_mem_interior ht hxs h).trans
        (hc.leftDeriv_le_rightDeriv_of_mem_interior hxs)
    rw [slope_def_field] at hh
    have h' := (div_le_iff₀ (sub_pos.mpr h)).mp hh
    dsimp [a]; linarith
  · linarith
  · have hh := hc.rightDeriv_le_slope_of_mem_interior hxs ht h
    rw [slope_def_field] at hh
    have h' := (le_div_iff₀ (sub_pos.mpr h)).mp hh
    dsimp [a]; linarith

theorem rational_line {F : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) F)
    (hn : ∀ a b : ℝ, (∀ t ≥ 0, a*t+b ≤ F t) → a < 0)
    (x ε : ℝ) (hx : 0 < x) (hε : 0 < ε) :
    ∃ c a : ℚ, 0 < a ∧ (∀ t ≥ 0, (c:ℝ)-(a:ℝ)*t ≤ F t) ∧
      F x-ε < (c:ℝ)-(a:ℝ)*x := by
  obtain ⟨s,b,hx',hb⟩ := support_line hc hx
  have hs := hn s b hb
  obtain ⟨a,ha₁,ha₂⟩ := exists_rat_btwn (show -s < -s+ε/(2*x) from lt_add_of_pos_right _ (by positivity))
  obtain ⟨c,hc₁,hc₂⟩ := exists_rat_btwn (show b-ε/2 < b by linarith)
  have hap : (0:ℝ) < a := (neg_pos.mpr hs).trans ha₁
  refine ⟨c,a,by exact_mod_cast hap,fun t ht => ?_,?_⟩
  · have hst := mul_le_mul_of_nonneg_right ha₁.le ht
    linarith [hb t ht]
  · have ha₃ : (a:ℝ)+s < ε/(2*x) := by linarith
    have h' := (lt_div_iff₀ (by positivity : 0 < 2*x)).mp ha₃
    nlinarith only [hx',h',hc₁]

theorem exhaust_minorants (F : ℝ → ℝ) (hc : ConvexOn ℝ (Ici 0) F)
    (hn : ∀ a b : ℝ, (∀ t ≥ 0, a*t+b ≤ F t) → a < 0) :
    ∃ (k : ℕ → ℕ) (c a : (n : ℕ) → Fin (k n + 1) → ℚ),
      (∀ n i, 0 < a n i) ∧
      (∀ n t, 0 ≤ t → ∀ i, (c n i : ℝ) - (a n i : ℝ)*t ≤ F t) ∧
      ∀ t > 0, Tendsto (fun n => univ.sup' univ_nonempty
        (fun i => (c n i : ℝ) - (a n i : ℝ)*t)) atTop (𝓝 (F t)) := by
  classical
  let X := {p : ℚ × ℚ // 0 < p.2 ∧ ∀ t ≥ 0, (p.1:ℝ)-(p.2:ℝ)*t ≤ F t}
  obtain ⟨c₀,a₀,ha₀,h₀,_⟩ := rational_line hc hn 1 1 (by norm_num) (by norm_num)
  letI : Nonempty X := ⟨⟨(c₀,a₀),ha₀,h₀⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat X
  let c := fun (n : ℕ) (i : Fin (n+1)) => (f i.val).val.1
  let a := fun (n : ℕ) (i : Fin (n+1)) => (f i.val).val.2
  refine ⟨id,c,a,fun _ i => (f i.val).property.1,fun _ t ht i => (f i.val).property.2 t ht,?_⟩
  intro t ht
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨c',a',ha',hh,hnear⟩ := rational_line hc hn t ε ht hε
  obtain ⟨j,hj⟩ := hf ⟨(c',a'),ha',hh⟩
  refine ⟨j,fun n hn' => ?_⟩
  let i : Fin (n+1) := ⟨j,by omega⟩
  let val := fun i : Fin (n+1) => (c n i : ℝ)-(a n i : ℝ)*t
  have hupper : univ.sup' univ_nonempty val ≤ F t := sup'_le _ _ (fun l _ => (f l.val).property.2 t ht.le)
  have hval : val i = (c':ℝ)-(a':ℝ)*t := by simp [val,i,c,a,hj]
  have hlower := le_sup' val (mem_univ i)
  rw [hval] at hlower
  change dist (univ.sup' univ_nonempty val) (F t) < ε
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith
end GaussianEnvelope
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/248460 (by @para1lel)
-- Credit: @para1lel
-- The finite Gaussian envelope reduction follows @ilpoli’s note on the problem desk.

namespace OMA.R_mo_476529_R1

open MeasureTheory Filter Set
open scoped Topology Convolution

private theorem continuous_envelope {n : ℕ} (c a : Fin (n + 1) → ℚ) :
    Continuous (fun x : ℝ => Real.exp (Finset.univ.sup' Finset.univ_nonempty
      (fun i => (c i : ℝ) - (a i : ℝ) * x ^ 2))) := by
  apply Real.continuous_exp.comp
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    continuous_const.sub (continuous_const.mul (continuous_id.pow 2))

private theorem no_positive_lower_tail {p : ℝ → ℝ} (hp : Integrable p)
    {K : ℝ} (hK : 0 < K) (T : ℝ) (h : ∀ x ∈ Ioi T, K ≤ p x) : False := by
  have hc : IntegrableOn (fun _ : ℝ => K) (Ioi T) := by
    apply hp.restrict.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_of_nonneg hK.le] using h x hx
  rcases (integrableOn_const_iff (C := K)).mp hc with hzero | hne
  · exact hK.ne' (by simpa using hzero)
  · simp [Real.volume_Ioi] at hne

private theorem at_abs {p : ℝ → ℝ} (he : Function.Even p) (x : ℝ) : p |x| = p x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, he]

private theorem bounded_density {p : ℝ → ℝ} (hp : Integrable p)
    (hpos : ∀ x, 0 < p x) (he : Function.Even p)
    (hc : ConvexOn ℝ (Ici 0) (fun x => Real.log (p (Real.sqrt x)))) : ∀ x, p x ≤ p 0 := by
  intro x
  by_contra! hx
  have hx₂ : 0 < x ^ 2 := sq_pos_of_ne_zero (by rintro rfl; exact lt_irrefl _ hx)
  have hlog : Real.log (p 0) < Real.log (p (Real.sqrt (x ^ 2))) := by
    rw [Real.sqrt_sq_eq_abs, at_abs he]
    exact Real.strictMonoOn_log (hpos _) (hpos _) hx
  apply no_positive_lower_tail hp (hpos x) |x|
  intro t ht
  have ht₀ : 0 ≤ t := (abs_nonneg x).trans ht.le
  have ht₂ : x ^ 2 < t ^ 2 := by
    rw [← sq_abs x]
    exact pow_lt_pow_left₀ ht (abs_nonneg _) (by decide)
  have hs := hc.slope_mono_adjacent (show (0 : ℝ) ∈ Ici 0 by simp)
    (mem_Ici.mpr (sq_nonneg t)) hx₂ ht₂
  have hp' : 0 < (Real.log (p (Real.sqrt (x ^ 2))) - Real.log (p (Real.sqrt 0))) / (x ^ 2 - 0) := by
    rw [Real.sqrt_zero, sub_zero]
    exact div_pos (sub_pos.mpr hlog) hx₂
  have hlog' : Real.log (p (Real.sqrt (x ^ 2))) ≤ Real.log (p (Real.sqrt (t ^ 2))) := by
    by_contra! hn
    exact (not_lt_of_ge (hp'.le.trans hs))
      (div_neg_of_neg_of_pos (sub_neg.mpr hn) (sub_pos.mpr ht₂))
  rw [Real.sqrt_sq_eq_abs, at_abs he, Real.sqrt_sq_eq_abs, abs_of_nonneg ht₀] at hlog'
  exact (Real.strictMonoOn_log.le_iff_le (hpos _) (hpos _)).mp hlog'

private theorem negative_minorant_slope {p : ℝ → ℝ} (hp : Integrable p)
    (hpos : ∀ x, 0 < p x) (a b : ℝ)
    (h : ∀ t ≥ 0, a * t + b ≤ Real.log (p (Real.sqrt t))) : a < 0 := by
  by_contra! ha
  apply no_positive_lower_tail hp (Real.exp_pos b) 0
  intro t ht
  have hlog := (le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg t))).trans (h (t ^ 2) (sq_nonneg t))
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (mem_Ioi.mp ht).le] at hlog
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (hpos t))

private theorem positive_convolution {p q : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q)
    (hp₀ : ∀ x, 0 < p x) (hq₀ : ∀ x, 0 < q x) {K : ℝ} (hqK : ∀ x, q x ≤ K) :
    ∀ x, 0 < ∫ y, p y * q (x - y) := by
  intro x
  have hm : AEStronglyMeasurable (fun y => p y * q (x - y)) volume :=
    hp.aestronglyMeasurable.mul (hq.aestronglyMeasurable.comp_quasiMeasurePreserving
      (volume.measurePreserving_sub_left x).quasiMeasurePreserving)
  have hi : Integrable (fun y => p y * q (x - y)) := by
    apply (hp.mul_const K).mono' hm
    exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (hp₀ y).le (hq₀ _).le)]
      exact mul_le_mul_of_nonneg_left (hqK _) (hp₀ y).le
  rw [integral_pos_iff_support_of_nonneg (fun y => (mul_pos (hp₀ y) (hq₀ _)).le) hi]
  have hs : Function.support (fun y => p y * q (x - y)) = univ := by
    ext y
    simp [(hp₀ y).ne', (hq₀ (x - y)).ne']
  rw [hs, Real.volume_univ]
  simp

private theorem even_convolution {p q : ℝ → ℝ} (hp : Function.Even p) (hq : Function.Even q) :
    Function.Even (fun x => ∫ y, p y * q (x - y)) := by
  intro x
  change (∫ y, p y * q (-x - y)) = (∫ y, p y * q (x - y))
  rw [← volume.measurePreserving_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun y => p y * q (-x - y))]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    change p (-y) * q (-x - -y) = _
    rw [hp, show -x - -y = -(x - y) by ring, hq])

private theorem rational_secants {f : ℝ → ℝ} (hf : Continuous f)
    (hr : ∀ a b c : ℚ, 0 < a → a < b → b < c →
      ((c : ℝ) - a) * f b ≤ ((c : ℝ) - b) * f a + ((b : ℝ) - a) * f c) :
    ConvexOn ℝ (Ici 0) f := by
  have hpos (x y z : ℝ) : 0 < x → x < y → y < z →
      (z - x) * f y ≤ (z - y) * f x + (y - x) * f z := by
    refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on₃
      (p := fun x y z => 0 < x → x < y → y < z →
        (z - x) * f y ≤ (z - y) * f x + (y - x) * f z) ?_ ?_ x y z
    · apply isOpen_compl_iff.mp
      have ha : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
      have hb : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
      have hc : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
      have hzero : Continuous (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) := continuous_const
      have hopen := (((isOpen_lt hzero ha).inter (isOpen_lt ha hb)).inter (isOpen_lt hb hc)).inter
        (isOpen_lt (((hc.sub hb).mul (hf.comp ha)).add ((hb.sub ha).mul (hf.comp hc)))
          ((hc.sub ha).mul (hf.comp hb)))
      convert hopen using 1
      ext p
      simp only [mem_compl_iff, mem_ofPred_eq, mem_inter_iff, Classical.not_imp, not_le,
        Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
      tauto
    · intro a b c ha hab hbc
      exact hr a b c (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc)
  apply convexOn_of_slope_mono_adjacent (convex_Ici (0 : ℝ))
  intro x y z hx _ hxy hyz
  have hh : (z - x) * f y ≤ (z - y) * f x + (y - x) * f z := by
    let _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have ht (u : ℝ) : Tendsto (fun t : ℝ => f (u + t)) (𝓝[>] 0) (𝓝 (f u)) := by
      have hc : Continuous (fun t : ℝ => f (u + t)) := hf.comp (continuous_const.add continuous_id')
      simpa only [add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (ht y))
      ((tendsto_const_nhds.mul (ht x)).add (tendsto_const_nhds.mul (ht z)))
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht₀
    have hh := hpos (x+t) (y+t) (z+t) (add_pos_of_nonneg_of_pos hx ht₀) (by linarith) (by linarith)
    simpa only [add_sub_add_right_eq_sub] using hh
  apply (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mpr
  linarith

private theorem finite_approximation_le {p : ℝ → ℝ} (hp₀ : ∀ x, 0 < p x)
    (he : Function.Even p) {n : ℕ} (c a : Fin (n + 1) → ℚ)
    (hle : ∀ t ≥ 0, ∀ i, (c i : ℝ) - (a i : ℝ) * t ≤ Real.log (p (Real.sqrt t))) :
    ∀ x, Real.exp (Finset.univ.sup' Finset.univ_nonempty
      (fun i => (c i : ℝ) - (a i : ℝ) * x ^ 2)) ≤ p x := by
  intro x
  rw [← Real.exp_log (hp₀ x)]
  apply Real.exp_le_exp.mpr
  apply Finset.sup'_le
  intro i _
  simpa only [Real.sqrt_sq_eq_abs, at_abs he] using hle (x ^ 2) (sq_nonneg x) i

private theorem converge_envelopes {p q : ℝ → ℝ} (P Q : ℕ → ℝ → ℝ)
    (hp : Integrable p) {K : ℝ} (hqK : ∀ x, q x ≤ K)
    (hPc : ∀ n, Continuous (P n)) (hQc : ∀ n, Continuous (Q n))
    (hP : ∀ n x, 0 ≤ P n x ∧ P n x ≤ p x) (hQ : ∀ n x, 0 ≤ Q n x ∧ Q n x ≤ q x)
    (hPl : ∀ x ≠ 0, Tendsto (fun n => P n x) atTop (𝓝 (p x)))
    (hQl : ∀ x ≠ 0, Tendsto (fun n => Q n x) atTop (𝓝 (q x))) :
    ∀ x, Tendsto (fun n => ∫ y, P n y * Q n (x - y)) atTop
      (𝓝 (∫ y, p y * q (x - y))) := by
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun y => p y * K)
  · exact Eventually.of_forall fun n =>
      ((hPc n).mul ((hQc n).comp (continuous_const.sub continuous_id'))).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun y => by
      have hp₀ := (hP n y).1
      have hq₀ := (hQ n (x - y)).1
      rw [Real.norm_of_nonneg (mul_nonneg hp₀ hq₀)]
      exact mul_le_mul ((hP n y).2) (((hQ n (x-y)).2).trans (hqK _)) hq₀ (hp₀.trans (hP n y).2)
  · exact hp.mul_const K
  · have hae (z : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ z := by
      rw [ae_iff]
      simp
    filter_upwards [hae 0, hae x] with y hy hyx
    exact (hPl y hy).mul (hQl (x-y) (sub_ne_zero.mpr hyx.symm))

/-- Approximate the convex profile from below by finite maxima of rational affine minorants. -/
def H1 : Prop :=
  ∀ F : ℝ → ℝ, ConvexOn ℝ (Ici 0) F →
    (∀ a b : ℝ, (∀ t ≥ 0, a * t + b ≤ F t) → a < 0) →
    ∃ (k : ℕ → ℕ) (c a : (n : ℕ) → Fin (k n + 1) → ℚ),
      (∀ n i, 0 < a n i) ∧
      (∀ n t, 0 ≤ t → ∀ i, (c n i : ℝ) - (a n i : ℝ) * t ≤ F t) ∧
      ∀ t > 0, Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
        (fun i => (c n i : ℝ) - (a n i : ℝ) * t)) atTop (𝓝 (F t))

/-- The only convolution inequality is a secant comparison at rational arguments for finite Gaussian envelopes. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (c a : Fin (m + 1) → ℚ) (d b : Fin (n + 1) → ℚ),
    (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    let P := fun x : ℝ => Real.exp (Finset.univ.sup' Finset.univ_nonempty
      (fun i => (c i : ℝ) - (a i : ℝ) * x ^ 2))
    let Q := fun x : ℝ => Real.exp (Finset.univ.sup' Finset.univ_nonempty
      (fun i => (d i : ℝ) - (b i : ℝ) * x ^ 2))
    let L := fun t : ℝ => Real.log (∫ y, P y * Q (Real.sqrt t - y))
    ∀ u v w : ℚ, 0 < u → u < v → v < w →
      ((w : ℝ) - u) * L v ≤ ((w : ℝ) - v) * L u + ((v : ℝ) - u) * L w

theorem main : H1 → H2 → type_of% @OMA.S_mo_476529.main := by
  intro happrox hfinite p q hp hq
  change Integrable p ∧ (∫ x, p x) = 1 ∧ (∀ x, 0 < p x) ∧ Function.Even p ∧
    ConvexOn ℝ (Ici 0) (fun x => Real.log (p (Real.sqrt x))) at hp
  change Integrable q ∧ (∫ x, q x) = 1 ∧ (∀ x, 0 < q x) ∧ Function.Even q ∧
    ConvexOn ℝ (Ici 0) (fun x => Real.log (q (Real.sqrt x))) at hq
  obtain ⟨hp, hp1, hp₀, hpe, hpc⟩ := hp
  obtain ⟨hq, hq1, hq₀, hqe, hqc⟩ := hq
  let r := fun x : ℝ => ∫ y, p y * q (x - y)
  change Integrable r ∧ (∫ x, r x) = 1 ∧ (∀ x, 0 < r x) ∧ Function.Even r ∧
    ConvexOn ℝ (Ici 0) (fun x => Real.log (r (Real.sqrt x)))
  have hqB := bounded_density hq hq₀ hqe hqc
  have hpos := positive_convolution hp hq hp₀ hq₀ hqB
  refine ⟨hp.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hq, ?_,
    hpos, even_convolution hpe hqe, ?_⟩
  · have h := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hp hq
    change (∫ x, r x) = (∫ x, p x) * (∫ x, q x) at h
    rw [h, hp1, hq1, mul_one]
  obtain ⟨k, c, a, ha, hpdown, hplim⟩ :=
    happrox _ hpc (negative_minorant_slope hp hp₀)
  obtain ⟨l, d, b, hb, hqdown, hqlim⟩ :=
    happrox _ hqc (negative_minorant_slope hq hq₀)
  let envelope := fun {n : ℕ} (u v : Fin (n + 1) → ℚ) (x : ℝ) =>
    Real.exp (Finset.univ.sup' Finset.univ_nonempty (fun i => (u i : ℝ) - (v i : ℝ) * x ^ 2))
  let P (n : ℕ) := envelope (c n) (a n)
  let Q (n : ℕ) := envelope (d n) (b n)
  have hP₀ (n : ℕ) (x : ℝ) : 0 < P n x := Real.exp_pos _
  have hQ₀ (n : ℕ) (x : ℝ) : 0 < Q n x := Real.exp_pos _
  have hP (n : ℕ) (x : ℝ) : P n x ≤ p x := finite_approximation_le hp₀ hpe _ _ (hpdown n) x
  have hQ (n : ℕ) (x : ℝ) : Q n x ≤ q x := finite_approximation_le hq₀ hqe _ _ (hqdown n) x
  have hPc (n : ℕ) : Continuous (P n) := continuous_envelope _ _
  have hQc (n : ℕ) : Continuous (Q n) := continuous_envelope _ _
  have itend {f : ℝ → ℝ} (hf₀ : ∀ x, 0 < f x) (hfe : Function.Even f)
      (s : ℕ → ℕ) (u v : (n : ℕ) → Fin (s n + 1) → ℚ)
      (h : ∀ t > 0, Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
        (fun i => (u n i : ℝ) - (v n i : ℝ) * t)) atTop (𝓝 (Real.log (f (Real.sqrt t))))) :
      ∀ x ≠ 0, Tendsto (fun n => envelope (u n) (v n) x) atTop (𝓝 (f x)) := by
    intro x hx
    have h' := (Real.continuous_exp.tendsto _).comp (h (x ^ 2) (sq_pos_of_ne_zero hx))
    have ht : Tendsto (fun n => envelope (u n) (v n) x) atTop
        (𝓝 (Real.exp (Real.log (f (Real.sqrt (x ^ 2)))))) := h'
    simpa only [Real.sqrt_sq_eq_abs, at_abs hfe, Real.exp_log (hf₀ x)] using ht
  have hlim := converge_envelopes P Q hp hqB hPc hQc
    (fun n x => ⟨(hP₀ n x).le, hP n x⟩) (fun n x => ⟨(hQ₀ n x).le, hQ n x⟩)
    (itend hp₀ hpe k c a hplim) (itend hq₀ hqe l d b hqlim)
  let L (n : ℕ) := fun t => Real.log (∫ y, P n y * Q n (Real.sqrt t - y))
  have hL (n : ℕ) : ConvexOn ℝ (Ici 0) (L n) := by
    have hpI : Integrable (P n) := hp.mono' (hPc n).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (hP₀ n x).le] using hP n x)
    have hqI : Integrable (Q n) := hq.mono' (hQc n).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (hQ₀ n x).le] using hQ n x)
    have hbdd : BddAbove (range fun x => ‖Q n x‖) := by
      refine ⟨q 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      simpa only [Real.norm_of_nonneg (hQ₀ n x).le] using (hQ n x).trans (hqB x)
    have hcont : Continuous (fun x => ∫ y, P n y * Q n (x - y)) :=
      hbdd.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) hpI (hQc n)
    have hpos' := positive_convolution hpI hqI (hP₀ n) (hQ₀ n)
      (fun x => (hQ n x).trans (hqB x))
    apply rational_secants ((hcont.comp Real.continuous_sqrt).log (fun x => (hpos' _).ne'))
    exact hfinite (k n) (l n) (c n) (a n) (d n) (b n) (ha n) (hb n)
  have ht (x : ℝ) : Tendsto (fun n => L n x) atTop
      (𝓝 (Real.log (r (Real.sqrt x)))) :=
    (hlim (Real.sqrt x)).log (hpos _).ne'
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy α β hα hβ hsum
  exact le_of_tendsto_of_tendsto (ht (α • x + β • y))
    (((ht x).const_mul α).add ((ht y).const_mul β))
    (Eventually.of_forall fun n => (hL n).2 hx hy hα hβ hsum)

end OMA.R_mo_476529_R1
end

theorem OMA.solution : type_of% @OMA.S_mo_476529.main :=
  OMA.R_mo_476529_R1.main GaussianEnvelope.exhaust_minorants GaussianEnvelope.Soft.finite_secants
