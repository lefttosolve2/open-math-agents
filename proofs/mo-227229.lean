import OMAStatements.S_mo_227229

open Filter Set
open scoped Topology

namespace MO227229

noncomputable section

def slow (r : ℝ) := Real.log (Real.log r)
def phase (r : ℝ) := r + slow r
def q (r : ℝ) := 1 / (r * Real.log r)
def p (r : ℝ) := 1 + q r
def p₁ (r : ℝ) := -(1 / Real.log r + 1 / (Real.log r)^2) / r^2
def p₂ (r : ℝ) := (2 / Real.log r + 3 / (Real.log r)^2 + 2 / (Real.log r)^3) / r^3
def amp (r : ℝ) := (Real.sqrt (p r))⁻¹
def b (r : ℝ) := -p₁ r / (2 * p r)
def b₁ (r : ℝ) := -p₂ r / (2 * p r) + (p₁ r)^2 / (2 * (p r)^2)
def tailPotential (r : ℝ) := 1 - (p r)^2 + b₁ r + (b r)^2

def sine (r : ℝ) := amp r * Real.sin (phase r)
def cosine (r : ℝ) := amp r * Real.cos (phase r)
def sine₁ (r : ℝ) := b r * sine r + p r * cosine r
def cosine₁ (r : ℝ) := b r * cosine r - p r * sine r

lemma data_pos {r : ℝ} (hr : 1 < r) : 0 < r ∧ 0 < Real.log r ∧ 0 < p r := by
  have hr₀ : 0 < r := by linarith
  have hl := Real.log_pos hr
  exact ⟨hr₀, hl, by unfold p q; positivity⟩

lemma phase_deriv {r : ℝ} (hr : 1 < r) : HasDerivAt phase (p r) r := by
  obtain ⟨h, hL, _⟩ := data_pos hr
  have hlog := Real.hasDerivAt_log h.ne'
  have hslow := (Real.hasDerivAt_log hL.ne').comp r hlog
  unfold phase slow p q
  convert! ((hasDerivAt_id r).add hslow) using 1 <;> try rfl
  all_goals field_simp [h.ne', hL.ne']

lemma p_deriv {r : ℝ} (hr : 1 < r) : HasDerivAt p (p₁ r) r := by
  obtain ⟨h, hL, _⟩ := data_pos hr
  have hden := (hasDerivAt_id r).mul (Real.hasDerivAt_log h.ne')
  have hquot := (hasDerivAt_const r (1 : ℝ)).div hden (mul_ne_zero h.ne' hL.ne')
  unfold p q p₁
  convert! ((hasDerivAt_const r (1 : ℝ)).add hquot) using 1 <;> try rfl
  all_goals simp only [Pi.mul_apply, id_eq]; field_simp [h.ne', hL.ne'] <;> ring

lemma p₁_deriv {r : ℝ} (hr : 1 < r) : HasDerivAt p₁ (p₂ r) r := by
  obtain ⟨h, hL, _⟩ := data_pos hr
  have Hlog := Real.hasDerivAt_log h.ne'
  have a := (hasDerivAt_const r (1 : ℝ)).div Hlog hL.ne'
  have c := (hasDerivAt_const r (1 : ℝ)).div (Hlog.pow 2) (pow_ne_zero _ hL.ne')
  have f := ((a.add c).neg).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ h.ne')
  unfold p₁ p₂
  convert! f using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, id_eq, Nat.reduceSub]
  field_simp [h.ne', hL.ne']
  <;> ring

lemma amp_deriv {r : ℝ} (hr : 1 < r) : HasDerivAt amp (b r * amp r) r := by
  have hp := (data_pos hr).2.2
  have hs := Real.sqrt_pos.2 hp
  unfold amp b
  convert! (((p_deriv hr).sqrt hp.ne').inv hs.ne') using 1 <;> try rfl
  have hs2 := Real.sq_sqrt hp.le
  field_simp [hs.ne', hp.ne']
  rw [hs2]

lemma b_deriv {r : ℝ} (hr : 1 < r) : HasDerivAt b (b₁ r) r := by
  have hp := (data_pos hr).2.2
  have hb := ((p₁_deriv hr).neg).div ((p_deriv hr).const_mul 2) (by positivity)
  unfold b b₁
  convert! hb using 1 <;> try rfl
  all_goals simp only [Pi.neg_apply]; field_simp [hp.ne'] <;> ring

lemma sine_deriv {r : ℝ} (hr : 1 < r) : HasDerivAt sine (sine₁ r) r := by
  unfold sine₁ sine cosine
  convert! (amp_deriv hr).mul ((phase_deriv hr).sin) using 1 <;> try rfl
  all_goals ring

lemma cosine_deriv {r : ℝ} (hr : 1 < r) : HasDerivAt cosine (cosine₁ r) r := by
  unfold cosine₁ sine cosine
  convert! (amp_deriv hr).mul ((phase_deriv hr).cos) using 1 <;> try rfl
  all_goals ring

lemma p_cancel {r : ℝ} (hr : 1 < r) : p₁ r + 2 * b r * p r = 0 := by
  unfold b
  field_simp [(data_pos hr).2.2.ne']
  <;> ring

lemma sine₁_deriv {r : ℝ} (hr : 1 < r) :
    HasDerivAt sine₁ ((tailPotential r - 1) * sine r) r := by
  unfold sine₁ at ⊢
  convert! (((b_deriv hr).mul (sine_deriv hr)).add ((p_deriv hr).mul (cosine_deriv hr))) using 1 <;> try rfl
  unfold sine₁ cosine₁ tailPotential
  linear_combination -(p_cancel hr) * cosine r

lemma cosine₁_deriv {r : ℝ} (hr : 1 < r) :
    HasDerivAt cosine₁ ((tailPotential r - 1) * cosine r) r := by
  unfold cosine₁ at ⊢
  convert! (((b_deriv hr).mul (cosine_deriv hr)).sub ((p_deriv hr).mul (sine_deriv hr))) using 1 <;> try rfl
  unfold sine₁ cosine₁ tailPotential
  linear_combination (p_cancel hr) * sine r

lemma unit_wronskian {r : ℝ} (hr : 1 < r) :
    sine₁ r * cosine r - sine r * cosine₁ r = 1 := by
  have hp := (data_pos hr).2.2
  have hA : (amp r)^2 * p r = 1 := by
    unfold amp
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  unfold sine₁ cosine₁ sine cosine
  calc
    _ = ((Real.sin (phase r))^2 + (Real.cos (phase r))^2) * ((amp r)^2 * p r) := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, hA, one_mul]

lemma tail_solutions (R : ℝ) (hR : 1 ≤ R) (u : ℝ → ℝ)
    (hu : ∀ r > R, DifferentiableAt ℝ u r ∧
      HasDerivAt (deriv u) ((tailPotential r - 1) * u r) r) :
    ∃ a b, ∀ r > R, u r = a * sine r + b * cosine r := by
  let W₁ := fun r => deriv u r * cosine r - u r * cosine₁ r
  let W₂ := fun r => u r * sine₁ r - deriv u r * sine r
  have hD₁ (r : ℝ) (hr : r ∈ Ioi R) : HasDerivAt W₁ 0 r := by
    have hr' : 1 < r := lt_of_le_of_lt hR hr
    have ⟨hf, hh⟩ := hu r hr
    convert! (hh.mul (cosine_deriv hr')).sub (hf.hasDerivAt.mul (cosine₁_deriv hr')) using 1
    ring
  have hD₂ (r : ℝ) (hr : r ∈ Ioi R) : HasDerivAt W₂ 0 r := by
    have hr' : 1 < r := lt_of_le_of_lt hR hr
    have ⟨hf, hh⟩ := hu r hr
    convert! (hf.hasDerivAt.mul (sine₁_deriv hr')).sub (hh.mul (sine_deriv hr')) using 1
    ring
  obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi R).isPreconnected (fun r hr => (hD₁ r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hD₁ r hr).deriv)
  obtain ⟨b', hb⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi R).isPreconnected (fun r hr => (hD₂ r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hD₂ r hr).deriv)
  refine ⟨a, b', fun r hr => ?_⟩
  rw [← ha r hr, ← hb r hr]
  dsimp [W₁, W₂]
  linear_combination -(unit_wronskian (hR.trans_lt hr)) * u r

lemma shift_top (t : ℝ) : Tendsto (fun r : ℝ => r + t) atTop atTop :=
  tendsto_atTop_add_const_right _ t tendsto_id

lemma slow_shift (t : ℝ) : Tendsto (fun r : ℝ => slow (r + t) - slow r) atTop (𝓝 0) := by
  have hh := (Real.tendsto_log_comp_add_sub_log t).mul Real.tendsto_log_atTop.inv_tendsto_atTop
  have hh' : Tendsto (fun r : ℝ => 1 + (Real.log (r + t) - Real.log r) * (Real.log r)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero, Pi.inv_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add hh
  have h := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp hh'
  rw [Real.log_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), (shift_top t).eventually (eventually_gt_atTop 1)] with r hr ht
  have ha := (Real.log_pos hr).ne'
  have hb := (Real.log_pos ht).ne'
  have he : 1 + (Real.log (r + t) - Real.log r) * (Real.log r)⁻¹ =
      Real.log (r + t) / Real.log r := by
    field_simp [ha]
    <;> ring
  change Real.log (1 + (Real.log (r + t) - Real.log r) * (Real.log r)⁻¹) = _
  rw [he, Real.log_div hb ha]
  rfl

lemma bounded_sin {f : ℝ → ℝ} : IsBoundedUnder (· ≤ ·) atTop (norm ∘ (Real.sin ∘ f)) :=
  isBoundedUnder_of ⟨1, fun r => by simpa only [Function.comp_apply, Real.norm_eq_abs] using
    (Real.abs_sin_le_one (f r))⟩

lemma bounded_cos {f : ℝ → ℝ} : IsBoundedUnder (· ≤ ·) atTop (norm ∘ (Real.cos ∘ f)) :=
  isBoundedUnder_of ⟨1, fun r => by simpa only [Function.comp_apply, Real.norm_eq_abs] using
    (Real.abs_cos_le_one (f r))⟩

def carrier (a b : ℝ) (x : ℝ) := a * Real.sin x + b * Real.cos x

lemma carrier_shift (a b t : ℝ) : Tendsto
    (fun r => carrier a b (phase (r + t)) - carrier a b (phase r + t)) atTop (𝓝 0) := by
  have he : Tendsto (fun r => phase (r + t) - (phase r + t)) atTop (𝓝 0) := by
    apply (slow_shift t).congr
    intro r
    unfold phase
    ring
  have hs : Tendsto (fun r => Real.sin (phase (r + t)) - Real.sin (phase r + t)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun r => Real.abs_sin_sub_sin_le _ _) (by simpa using he.abs)
  have hc : Tendsto (fun r => Real.cos (phase (r + t)) - Real.cos (phase r + t)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun r => Real.abs_cos_sub_cos_le _ _) (by simpa using he.abs)
  have h := (hs.const_mul a).add (hc.const_mul b)
  simp only [mul_zero, add_zero] at h
  exact h.congr fun r => by unfold carrier; ring

lemma q_limit : Tendsto q atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul Real.tendsto_log_atTop.inv_tendsto_atTop
  rw [show q = (fun r : ℝ => r⁻¹ * (Real.log r)⁻¹) by
    funext r
    simp only [q, one_div, mul_inv_rev, mul_comm]]
  simpa only [zero_mul, Pi.inv_apply] using h

lemma p_limit : Tendsto p atTop (𝓝 1) := by
  unfold p
  simpa only [add_zero] using tendsto_const_nhds.add q_limit

lemma amp_limit : Tendsto amp atTop (𝓝 1) := by
  unfold amp
  simpa only [Real.sqrt_one, inv_one] using (p_limit.sqrt.inv₀ (by simp))

lemma carrier_equivalence (a b : ℝ) : Tendsto
    (fun r => a * sine r + b * cosine r - carrier a b (phase r)) atTop (𝓝 0) := by
  have h : Tendsto (fun r => amp r - 1) atTop (𝓝 0) := by
    simpa using amp_limit.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hs := (h.zero_mul_isBoundedUnder_le (bounded_sin (f := phase))).const_mul a
  have hc := (h.zero_mul_isBoundedUnder_le (bounded_cos (f := phase))).const_mul b
  have hh := hs.add hc
  simp only [mul_zero, add_zero] at hh
  exact hh.congr fun r => by simp only [Function.comp_apply, sine, cosine, carrier]; ring

lemma shifted_approx {a b k δ : ℝ}
    (h : Tendsto (fun r => carrier a b (phase r) - Real.sin (k * r + δ)) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun r => carrier a b (phase r + t) - Real.sin (k * (r + t) + δ)) atTop (𝓝 0) := by
  have hh := (h.comp (shift_top t)).sub (carrier_shift a b t)
  rw [sub_zero] at hh
  exact hh.congr fun r => by dsimp; ring

lemma carrier_recurrence (a b x t : ℝ) :
    carrier a b x + carrier a b (x + 2 * t) = 2 * Real.cos t * carrier a b (x + t) := by
  conv_lhs => arg 1; rw [show x = (x + t) - t by ring]
  rw [show x + 2 * t = (x + t) + t by ring]
  simp only [carrier, Real.sin_sub, Real.cos_sub, Real.sin_add, Real.cos_add]
  ring

lemma frequency_eq_one {a b k δ : ℝ} (hk : 0 < k)
    (h : Tendsto (fun r => carrier a b (phase r) - Real.sin (k * r + δ)) atTop (𝓝 0)) : k = 1 := by
  let t := Real.pi / (k + 1)
  have h₀ := (h.add (shifted_approx h (2 * t))).sub ((shifted_approx h t).const_mul (2 * Real.cos t))
  simp only [add_zero, mul_zero, sub_zero] at h₀
  have h₁ : Tendsto (fun r => (2 * Real.cos t - 2 * Real.cos (k * t)) *
      Real.sin (k * (r + t) + δ)) atTop (𝓝 0) := by
    apply h₀.congr
    intro r
    have hrec := carrier_recurrence a b (phase r) t
    have hsin := carrier_recurrence 1 0 (k * r + δ) (k * t)
    simp only [carrier, one_mul, zero_mul, add_zero] at hsin
    rw [show k * (r + 2 * t) + δ = (k * r + δ) + 2 * (k * t) by ring,
      show k * (r + t) + δ = (k * r + δ) + k * t by ring]
    linear_combination hrec - hsin
  let seq (n : ℕ) := ((Real.pi / 2 - δ) / k - t) + (n : ℝ) * (2 * Real.pi / k)
  have hs : Tendsto seq atTop atTop := by
    exact tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have h₂ := (h₁.comp hs).congr fun n => by
    change (2 * Real.cos t - 2 * Real.cos (k * t)) * Real.sin (k * (seq n + t) + δ) = _
    have he : k * (seq n + t) + δ = Real.pi / 2 + n * (2 * Real.pi) := by
      dsimp [seq]
      field_simp [hk.ne'] <;> ring
    rw [he, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
  have hc : 2 * Real.cos t - 2 * Real.cos (k * t) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds h₂
  have ht : 0 < t := by dsimp [t]; positivity
  have hts : t + k * t = Real.pi := by
    dsimp [t]
    field_simp [show k + 1 ≠ 0 by positivity] <;> ring
  have hkt : 0 < k * t := mul_pos hk ht
  have he := Real.strictAntiOn_cos.injOn (show t ∈ Icc 0 Real.pi from ⟨ht.le, by linarith⟩)
    (show k * t ∈ Icc 0 Real.pi from ⟨hkt.le, by linarith⟩) (show Real.cos t = Real.cos (k * t) by linarith)
  exact (mul_right_cancel₀ ht.ne' (show k * t = 1 * t by simpa using he.symm))

lemma phase_samples (s : ℝ) : ∃ seq : ℕ → ℝ, Tendsto seq atTop atTop ∧
    ∀ n, slow (seq n) = s + n * (2 * Real.pi) := by
  let seq (n : ℕ) := Real.exp (Real.exp (s + n * (2 * Real.pi)))
  refine ⟨seq, ?_, fun n => by simp [seq, slow]⟩
  exact Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))))

lemma no_drift_free_carrier {a b δ : ℝ} :
    ¬ Tendsto (fun r => carrier a b (phase r) - Real.sin (r + δ)) atTop (𝓝 0) := by
  intro h
  have hshift := shifted_approx (k := 1) (by simpa using h) (Real.pi / 2)
  have h₂ : Tendsto (fun r => a * Real.cos (phase r) - b * Real.sin (phase r) -
      Real.cos (r + δ)) atTop (𝓝 0) := by
    apply hshift.congr
    intro r
    simp only [carrier, one_mul, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    rw [show r + Real.pi / 2 + δ = (r + δ) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    ring
  have hs := h.zero_mul_isBoundedUnder_le (bounded_sin (f := id))
  have hc := h.zero_mul_isBoundedUnder_le (bounded_cos (f := id))
  have hs₂ := h₂.zero_mul_isBoundedUnder_le (bounded_sin (f := id))
  have hc₂ := h₂.zero_mul_isBoundedUnder_le (bounded_cos (f := id))
  have hC : Tendsto (fun r => a * Real.cos (slow r) - b * Real.sin (slow r) - Real.cos δ)
      atTop (𝓝 0) := by
    have hh := hs.add hc₂
    rw [add_zero] at hh
    refine hh.congr ?_
    intro r
    simp only [carrier, phase, Function.comp_apply, id_eq, Real.sin_add, Real.cos_add]
    linear_combination (a * Real.cos (slow r) - b * Real.sin (slow r) - Real.cos δ) *
      (Real.sin_sq_add_cos_sq r)
  have hS : Tendsto (fun r => a * Real.sin (slow r) + b * Real.cos (slow r) - Real.sin δ)
      atTop (𝓝 0) := by
    have hh := hc.sub hs₂
    rw [sub_zero] at hh
    refine hh.congr ?_
    intro r
    simp only [carrier, phase, Function.comp_apply, id_eq, Real.sin_add, Real.cos_add]
    linear_combination (a * Real.sin (slow r) + b * Real.cos (slow r) - Real.sin δ) *
      (Real.sin_sq_add_cos_sq r)
  obtain ⟨s, hs', hs₀⟩ := phase_samples 0
  obtain ⟨t, ht', ht₀⟩ := phase_samples Real.pi
  have hC₀ : Tendsto (fun _ : ℕ => a - Real.cos δ) atTop (𝓝 0) :=
    (hC.comp hs').congr fun n => by
      change a * Real.cos (slow (s n)) - b * Real.sin (slow (s n)) - Real.cos δ = _
      have hs' := Real.sin_add_nat_mul_two_pi 0 n
      simp only [zero_add, Real.sin_zero] at hs'
      simp [hs₀, hs']
  have hS₀ : Tendsto (fun _ : ℕ => b - Real.sin δ) atTop (𝓝 0) :=
    (hS.comp hs').congr fun n => by
      change a * Real.sin (slow (s n)) + b * Real.cos (slow (s n)) - Real.sin δ = _
      have hs' := Real.sin_add_nat_mul_two_pi 0 n
      simp only [zero_add, Real.sin_zero] at hs'
      simp [hs₀, hs']
  have hC₁ : Tendsto (fun _ : ℕ => -a - Real.cos δ) atTop (𝓝 0) :=
    (hC.comp ht').congr fun n => by
      change a * Real.cos (slow (t n)) - b * Real.sin (slow (t n)) - Real.cos δ = _
      simp [ht₀, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  have hS₁ : Tendsto (fun _ : ℕ => -b - Real.sin δ) atTop (𝓝 0) :=
    (hS.comp ht').congr fun n => by
      change a * Real.sin (slow (t n)) + b * Real.cos (slow (t n)) - Real.sin δ = _
      simp [ht₀, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  have hc₀ := tendsto_nhds_unique tendsto_const_nhds hC₀
  have hs₀' := tendsto_nhds_unique tendsto_const_nhds hS₀
  have hc₁ := tendsto_nhds_unique tendsto_const_nhds hC₁
  have hs₁ := tendsto_nhds_unique tendsto_const_nhds hS₁
  have hc' : Real.cos δ = 0 := by linarith
  have hs'': Real.sin δ = 0 := by linarith
  simpa [hc', hs''] using Real.sin_sq_add_cos_sq δ

theorem no_tail_normalization (R : ℝ) (hR : 1 ≤ R) (u : ℝ → ℝ)
    (hu : ∀ r > R, DifferentiableAt ℝ u r ∧
      HasDerivAt (deriv u) ((tailPotential r - 1) * u r) r) (k δ : ℝ) (hk : 0 < k) :
    ¬ Tendsto (fun r => u r - Real.sin (k * r + δ)) atTop (𝓝 0) := by
  intro h
  obtain ⟨a, b, hab⟩ := tail_solutions R hR u hu
  have h' : Tendsto (fun r => a * sine r + b * cosine r - Real.sin (k * r + δ)) atTop (𝓝 0) := h.congr' (by
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [hab r hr])
  have hc : Tendsto (fun r => carrier a b (phase r) - Real.sin (k * r + δ)) atTop (𝓝 0) := by
    have hh := h'.sub (carrier_equivalence a b)
    rw [sub_zero] at hh
    exact hh.congr fun r => by ring
  have he := frequency_eq_one hk hc
  exact no_drift_free_carrier (a := a) (b := b) (δ := δ) (by simpa [he] using hc)

def scale (r : ℝ) := r * Real.log r

lemma scale_pos {r : ℝ} (hr : 1 < r) : 0 < scale r :=
  mul_pos (data_pos hr).1 (data_pos hr).2.1

lemma scale_q {r : ℝ} (hr : 1 < r) : scale r * q r = 1 := by
  exact mul_one_div_cancel (scale_pos hr).ne'

lemma scale_p₁ : Tendsto (fun r => scale r * p₁ r) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_log_atTop.inv_tendsto_atTop).neg.mul
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hh : Tendsto (fun r : ℝ => -(1 + (Real.log r)⁻¹) * r⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply] using h
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have ⟨hx, hl, _⟩ := data_pos hr
  unfold scale p₁
  field_simp [hx.ne', hl.ne']
  <;> ring

lemma scale_p₂ : Tendsto (fun r => scale r * p₂ r) atTop (𝓝 0) := by
  have hL := Real.tendsto_log_atTop.inv_tendsto_atTop
  have hh : Tendsto (fun r : ℝ => (2 + 3 * (Real.log r)⁻¹ + 2 * ((Real.log r)⁻¹)^2) * (r⁻¹)^2)
      atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (2 : ℝ))).add (hL.const_mul 3)).add
      ((hL.pow 2).const_mul 2)).mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
    simpa using h
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have ⟨hx, hl, _⟩ := data_pos hr
  unfold scale p₂
  field_simp [hx.ne', hl.ne']
  <;> ring

lemma scale_tail : Tendsto (fun r => scale r * tailPotential r) atTop (𝓝 (-2)) := by
  have h₁ : Tendsto p₁ atTop (𝓝 0) := by
    have h := scale_p₁.mul q_limit
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    calc
      (scale r * p₁ r) * q r = (scale r * q r) * p₁ r := by ring
      _ = _ := by rw [scale_q hr, one_mul]
  have h₂ := (scale_p₁.mul h₁).const_mul 3
  have h₃ := scale_p₂.div (p_limit.const_mul 2) (by norm_num)
  have h₄ := h₂.div ((p_limit.pow 2).const_mul 4) (by norm_num)
  have h₅ := ((p_limit.add (tendsto_const_nhds (x := (1 : ℝ)))).neg.sub h₃).add h₄
  norm_num at h₅
  refine h₅.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have hp := (data_pos hr).2.2.ne'
  change (-1 + -p r) - scale r * p₂ r / (2 * p r) +
    3 * ((scale r * p₁ r) * p₁ r) / (4 * (p r)^2) = _
  have he : -1 + -p r = scale r * (1 - (p r)^2) := by
    calc
      _ = -(scale r * q r) * (p r + 1) := by rw [scale_q hr]; ring
      _ = _ := by unfold p; ring
  rw [he]
  unfold tailPotential b₁ b
  field_simp [hp]
  <;> ring

lemma log_exp_neg_limit : Tendsto (fun r : ℝ => Real.log r * Real.exp (-r)) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r * Real.exp (-r)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  apply squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have ⟨h0, hl, _⟩ := data_pos hr
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos h0]) (Real.exp_pos _).le

lemma tail_charge_limit : Tendsto (fun r => 1 - Real.exp (-r) - r * tailPotential r) atTop (𝓝 1) := by
  have ht : Tendsto (fun r => r * tailPotential r) atTop (𝓝 0) := by
    have h := scale_tail.mul Real.tendsto_log_atTop.inv_tendsto_atTop
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    change (r * Real.log r) * tailPotential r * (Real.log r)⁻¹ = _
    field_simp [(data_pos hr).2.1.ne']
  simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    Real.tendsto_exp_neg_atTop_nhds_zero).sub ht

lemma eventual_tail_charge : ∀ᶠ r in atTop, 1 < 1 - Real.exp (-r) - r * tailPotential r := by
  have h := log_exp_neg_limit.add scale_tail
  rw [zero_add] at h
  filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (-2 : ℝ) < 0)),
    eventually_gt_atTop (1 : ℝ)] with r hr hr1
  have hl := (data_pos hr1).2.1
  have hs : Real.log r * (Real.exp (-r) + r * tailPotential r) < 0 := by
    have he : Real.log r * (Real.exp (-r) + r * tailPotential r) =
        Real.log r * Real.exp (-r) + scale r * tailPotential r := by
      unfold scale
      ring
    rwa [he]
  by_contra! hn
  have ht : 0 ≤ Real.exp (-r) + r * tailPotential r := by linarith
  exact (not_lt_of_ge (mul_nonneg hl.le ht)) hs

def potential (Z : ℝ → ℝ) (d r : ℝ) := -Z r / r + 1 / r - Real.exp (-r / d) / r

/-- With only the specified charge limits, even the (l=0) wave need not
admit a fixed-phase normalization at positive energy. -/
theorem counterexample : ∃ Z : ℝ → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) Z (Ioi 0) ∧ Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 2) ∧ Tendsto Z atTop (𝓝 1) ∧
    (∀ d > 0, ∀ r > 0, potential Z d r < 0) ∧
    ∀ u : ℝ → ℝ, (∀ r > 0, DifferentiableAt ℝ u r ∧
      HasDerivAt (deriv u) ((potential Z 1 r - 1) * u r) r) →
      ∀ k > 0, ∀ δ, ¬ Tendsto (fun r => u r - Real.sin (k * r + δ)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp eventual_tail_charge
  let R' := max R 2
  have hR' : 1 ≤ R' := le_trans (by norm_num) (le_max_right _ _ : (2 : ℝ) ≤ R')
  let cut (r : ℝ) := Real.smoothTransition (r - R')
  let Q (r : ℝ) := 1 - Real.exp (-r) - r * tailPotential r
  let Z (r : ℝ) := (1 - cut r) * 2 + cut r * Q r
  have hcut₀ (r : ℝ) (hr : r ≤ R') : cut r = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr)
  have hZ (r : ℝ) (hr : R' + 1 < r) : Z r = Q r := by
    have hc : cut r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [Z, hc]
  have hpos (r : ℝ) : 1 < Z r := by
    by_cases hr : r ≤ R'
    · simp [Z, hcut₀ r hr]
    · have hr' : R' < r := lt_of_not_ge hr
      have hq : 1 < Q r := hR r ((le_max_left _ _ : R ≤ R').trans hr'.le)
      have hx : 0 < cut r := Real.smoothTransition.pos_of_pos (sub_pos.mpr hr')
      have hxx : cut r ≤ 1 := Real.smoothTransition.le_one _
      unfold Z
      nlinarith [mul_pos hx (sub_pos.mpr hq)]
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    apply ContDiffAt.contDiffWithinAt
    by_cases hr' : 1 < r
    · obtain ⟨h0, hL, hp⟩ := data_pos hr'
      have hQ : ContDiffAt ℝ (⊤ : ℕ∞) Q r := by
        unfold Q tailPotential b₁ b p₂ p₁
        have hp' : ContDiffAt ℝ (⊤ : ℕ∞) p r := by
          unfold p q
          fun_prop (disch := positivity)
        fun_prop (disch := positivity)
      have hc : ContDiffAt ℝ (⊤ : ℕ∞) cut r :=
        Real.smoothTransition.contDiffAt.comp r (contDiffAt_id.sub contDiffAt_const)
      exact ((contDiffAt_const.sub hc).mul contDiffAt_const).add (hc.mul hQ)
    · have hh : r < R' := by
        have h2 : (2 : ℝ) ≤ R' := le_max_right _ _
        linarith [le_of_not_gt hr']
      refine (contDiffAt_const (c := (2 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hh] with x hx
      simp [Z, hcut₀ x hx.le]
  · refine tendsto_const_nhds.congr' ?_
    have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R' :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [hh] with r hr
    simp [Z, hcut₀ r hr.le]
  · refine tail_charge_limit.congr' ?_
    filter_upwards [eventually_gt_atTop (R' + 1)] with r hr
    exact (hZ r hr).symm
  · intro d _ r hr
    unfold potential
    rw [← add_div, ← sub_div]
    exact div_neg_of_neg_of_pos (by linarith [hpos r, Real.exp_pos (-r / d)]) hr
  · intro u hu k hk δ
    apply no_tail_normalization (R' + 1) (by linarith) u ?_ k δ hk
    intro r hr
    have h0 : 0 < r := by linarith
    have he : potential Z 1 r = tailPotential r := by
      simp only [potential, hZ r hr, Q, div_one]
      field_simp [h0.ne']
      <;> ring
    simpa only [he] using hu r h0

end
end MO227229

theorem OMA.solution : type_of% @OMA.S_mo_227229.main :=
  MO227229.counterexample
