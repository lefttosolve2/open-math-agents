import OMAStatements.S_mo_468544

/-!
# Disproof of MO 468544

We prove that for every downward tilt angle `θ ∈ (0, π / 2]`, every mass `m > 0`, and every
gravitational acceleration `g > 0`, no `C^2` rolling-without-slipping motion of the uniform solid
ellipse of width `1` and height `√2` along the upper side of the `θ`-tilted sine curve
`y = (1 / 2) * sin (2 * x)` can advance down the curve (`contactX t → +∞`) while maintaining
nonnegative normal reaction force (`0 ≤ normalForce t`) for all `t ≥ 0`.

## Proof outline
1. **Inertia bounds**: Directly from the Lebesgue integral defining `momentOfInertia m`, we prove
   `0 < momentOfInertia m` and `momentOfInertia m ≤ (1 / 2) * m`.
2. **Track-frame dynamics and energy conservation**: Rotating coordinates by `+θ` aligns the track
   with `sineCurve x = (x, (1 / 2) * sin (2 * x))` and gravity with `(g * sin θ, -g * cos θ)`.
   Because rolling without slipping annihilates the instantaneous velocity of the contact point,
   the contact reaction force does zero mechanical work and the total mechanical energy `E(t)` is
   constant on `[0, ∞)`.
3. **Exact tangency and crest kinematics**: Non-interpenetration (`above_curve`) and boundary
   contact (`contact_mem`) uniquely determine the body-frame contact point `q(t)` from the
   body-frame track normal `v(t) = rot (-ψ(t)) (trackN (x(t)))` as
   `q(t) = (-v₁ / (2 * H), -v₂ / H)` with `H = √(v₁² + 2 * v₂²) ∈ [1, √2]`. Combining with
   `no_slip` expresses `deriv c₀` in the Frenet frame of the sine curve and gives at any crest
   `x_k = π / 4 + k * π` (`t_* > 0`) the angular-rate relation
   `-deriv ψ t_* = (H³ + 2) * deriv x t_*`.
4. **Liftoff at high-energy crests**: Differentiating the no-slip velocity at a crest `x_k` and
   eliminating `deriv (deriv ψ) t_*` via the Newton-Euler equations gives
   `N(t_*) / m = A * (deriv x t_*)² + B * g` with
   `A = (H³ + 2) * (1 - H⁴ / 2 - H - ρ² / Q) ≤ -(3 / 2)` for every contact phase and `B ≤ 3`.
   Since `sin θ > 0`, energy conservation and the intermediate value theorem yield a crest `x_k`
   crossed at some `t_* > 0` where `(deriv x t_*)² > 2 * g`, forcing `N(t_*) < 0`.
-/

section Mo468544Proof

open Filter MeasureTheory OMA.S_mo_468544

private def dot2 (p q : ℝ × ℝ) : ℝ :=
  p.1 * q.1 + p.2 * q.2

private noncomputable def trackT (x : ℝ) : ℝ × ℝ :=
  (1 / arcSpeed x, Real.cos (2 * x) / arcSpeed x)

private noncomputable def trackN (x : ℝ) : ℝ × ℝ :=
  (-Real.cos (2 * x) / arcSpeed x, 1 / arcSpeed x)

private lemma rot_add (α β : ℝ) (p : ℝ × ℝ) : rot (α + β) p = rot α (rot β p) := by
  ext <;> simp only [rot, Real.cos_add, Real.sin_add] <;> ring

private lemma rot_zero (p : ℝ × ℝ) : rot 0 p = p := by
  ext <;> simp [rot]

private lemma rot_neg_cancel (α : ℝ) (p : ℝ × ℝ) : rot α (rot (-α) p) = p := by
  rw [← rot_add, add_neg_cancel, rot_zero]

private lemma rot_cancel_neg (α : ℝ) (p : ℝ × ℝ) : rot (-α) (rot α p) = p := by
  rw [← rot_add, neg_add_cancel, rot_zero]

private lemma rot_add_pt (α : ℝ) (p q : ℝ × ℝ) : rot α (p + q) = rot α p + rot α q := by
  ext <;> simp only [rot, Prod.fst_add, Prod.snd_add] <;> ring

private lemma rot_sub_pt (α : ℝ) (p q : ℝ × ℝ) : rot α (p - q) = rot α p - rot α q := by
  ext <;> simp only [rot, Prod.fst_sub, Prod.snd_sub] <;> ring

private lemma rot_smul_pt (α c : ℝ) (p : ℝ × ℝ) : rot α (c • p) = c • rot α p := by
  ext <;> simp only [rot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private lemma rot_perp (α : ℝ) (p : ℝ × ℝ) : rot α (perp p) = perp (rot α p) := by
  ext <;> simp only [rot, perp] <;> ring

private lemma rot_zero_pt (α : ℝ) : rot α (0 : ℝ × ℝ) = 0 := by
  ext <;> simp [rot]

private lemma dot2_rot (α : ℝ) (p q : ℝ × ℝ) : dot2 (rot α p) (rot α q) = dot2 p q := by
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  simp only [dot2, rot]
  linear_combination (p.1 * q.1 + p.2 * q.2) * hcs

private lemma cross_rot (α : ℝ) (p q : ℝ × ℝ) : cross (rot α p) (rot α q) = cross p q := by
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  simp only [cross, rot]
  linear_combination (p.1 * q.2 - p.2 * q.1) * hcs

private lemma cross_eq_dot2_perp (p q : ℝ × ℝ) : cross p q = dot2 (perp p) q := by
  simp only [cross, dot2, perp]
  ring

-- Pointwise HasDerivAt helpers avoiding Pi-operation form mismatches.
private lemma hd_add_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {df dg : E} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => f s + g s) (df + dg) t :=
  hf.add hg

private lemma hd_sub_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {df dg : E} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => f s - g s) (df - dg) t :=
  hf.sub hg

private lemma hd_neg_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {df : E} {t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s => -(f s)) (-df) t :=
  hf.neg

private lemma hd_mul_pt {f g : ℝ → ℝ} {df dg t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => f s * g s) (df * g t + f t * dg) t :=
  hf.mul hg

private lemma hd_div_pt {f g : ℝ → ℝ} {df dg t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) (hne : g t ≠ 0) :
    HasDerivAt (fun s => f s / g s) ((df * g t - f t * dg) / g t ^ 2) t :=
  hf.div hg hne

private lemma hd_fst_pt {f : ℝ → ℝ × ℝ} {df : ℝ × ℝ} {t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s => (f s).1) df.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hd_snd_pt {f : ℝ → ℝ × ℝ} {df : ℝ × ℝ} {t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s => (f s).2) df.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hd_smul_pt {f : ℝ → ℝ} {g : ℝ → ℝ × ℝ} {df : ℝ} {dg : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => f s • g s) (df • g t + f t • dg) t :=
  (hf.smul hg).congr_deriv (add_comm _ _)

private lemma hasDerivAt_rot_apply {φ : ℝ → ℝ} {f : ℝ → ℝ × ℝ} {dφ : ℝ} {df : ℝ × ℝ} {t : ℝ}
    (hφ : HasDerivAt φ dφ t) (hf : HasDerivAt f df t) :
    HasDerivAt (fun s => rot (φ s) (f s)) (dφ • perp (rot (φ t) (f t)) + rot (φ t) df) t := by
  have hc : HasDerivAt (fun s => Real.cos (φ s)) (-Real.sin (φ t) * dφ) t :=
    (Real.hasDerivAt_cos (φ t)).comp t hφ
  have hs : HasDerivAt (fun s => Real.sin (φ s)) (Real.cos (φ t) * dφ) t :=
    (Real.hasDerivAt_sin (φ t)).comp t hφ
  have h1 := hd_sub_pt (hd_mul_pt hc (hd_fst_pt hf)) (hd_mul_pt hs (hd_snd_pt hf))
  have h2 := hd_add_pt (hd_mul_pt hs (hd_fst_pt hf)) (hd_mul_pt hc (hd_snd_pt hf))
  refine (h1.prodMk h2).congr_deriv ?_
  ext <;> simp only [rot, perp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

private lemma hasDerivAt_rot_const (α : ℝ) {f : ℝ → ℝ × ℝ} {df : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f df t) :
    HasDerivAt (fun s => rot α (f s)) (rot α df) t :=
  (hasDerivAt_rot_apply (hasDerivAt_const t α) hf).congr_deriv (by simp)

private lemma deriv_rot_const (α : ℝ) {f : ℝ → ℝ × ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun s => rot α (f s)) t = rot α (deriv f t) :=
  (hasDerivAt_rot_const α (hf t).hasDerivAt).deriv

private lemma hasDerivAt_dot2 {f g : ℝ → ℝ × ℝ} {df dg : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => dot2 (f s) (g s)) (dot2 df (g t) + dot2 (f t) dg) t := by
  refine (hd_add_pt (hd_mul_pt (hd_fst_pt hf) (hd_fst_pt hg))
    (hd_mul_pt (hd_snd_pt hf) (hd_snd_pt hg))).congr_deriv ?_
  simp only [dot2]
  ring

private lemma solidEllipse_iff (q : ℝ × ℝ) :
    q ∈ solidEllipse ↔ 4 * q.1 ^ 2 + 2 * q.2 ^ 2 ≤ 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change (q.1 / semiMinor) ^ 2 + (q.2 / semiMajor) ^ 2 ≤ 1 ↔ _
  simp only [semiMinor, semiMajor, one_div, div_inv_eq_mul, mul_pow, h2]
  constructor <;> intro h <;> linarith

private lemma ellipseBoundary_iff (q : ℝ × ℝ) :
    q ∈ ellipseBoundary ↔ 4 * q.1 ^ 2 + 2 * q.2 ^ 2 = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change (q.1 / semiMinor) ^ 2 + (q.2 / semiMajor) ^ 2 = 1 ↔ _
  simp only [semiMinor, semiMajor, one_div, div_inv_eq_mul, mul_pow, h2]
  constructor <;> intro h <;> linarith

private lemma momentOfInertia_bounds {m : ℝ} (hm : 0 < m) :
    0 < momentOfInertia m ∧ momentOfInertia m ≤ (1 / 2) * m := by
  have hclosed : IsClosed solidEllipse := by
    have heq : solidEllipse = {q : ℝ × ℝ | 4 * q.1 ^ 2 + 2 * q.2 ^ 2 ≤ 1} :=
      Set.ext solidEllipse_iff
    rw [heq]
    exact isClosed_le (by fun_prop) continuous_const
  have hmeas : MeasurableSet solidEllipse := hclosed.measurableSet
  have hsub_ball : solidEllipse ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    intro q hq
    rw [solidEllipse_iff] at hq
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs]
    constructor <;> (rw [abs_le]; constructor <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2])
  have hcompact : IsCompact solidEllipse :=
    (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset hclosed hsub_ball
  have hfin : volume solidEllipse ≠ ⊤ := hcompact.measure_lt_top.ne
  let box : Set (ℝ × ℝ) := Set.Icc (1 / 8 : ℝ) (1 / 4) ×ˢ Set.Icc (1 / 8 : ℝ) (1 / 4)
  have hbox_sub : box ⊆ solidEllipse := by
    intro q ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    rw [solidEllipse_iff]
    nlinarith
  have hbox_vol : volume.real box = 1 / 64 := by
    simp only [box, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hvol_pos : 0 < volume.real solidEllipse := by
    have hle : volume.real box ≤ volume.real solidEllipse := measureReal_mono hbox_sub hfin
    linarith
  have hint : IntegrableOn (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) solidEllipse volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact hcompact
  have hint_pos : 0 < ∫ q in solidEllipse, (q.1 ^ 2 + q.2 ^ 2) := by
    have hnn : 0 ≤ᵐ[volume.restrict solidEllipse] fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 :=
      ae_of_all _ (fun _ => by positivity)
    have h1 : ∫ q in box, (q.1 ^ 2 + q.2 ^ 2) ≤ ∫ q in solidEllipse, (q.1 ^ 2 + q.2 ^ 2) :=
      setIntegral_mono_set hint hnn hbox_sub.eventuallyLE
    have hbox_meas : MeasurableSet box :=
      isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet
    have hbox_fin : volume box ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hbox_sub)
    have h2 : ∫ _q in box, (1 / 32 : ℝ) ≤ ∫ q in box, (q.1 ^ 2 + q.2 ^ 2) := by
      refine setIntegral_mono_on (integrableOn_const hbox_fin) (hint.mono_set hbox_sub)
        hbox_meas ?_
      intro q ⟨⟨h1l, _⟩, ⟨h2l, _⟩⟩
      nlinarith
    rw [setIntegral_const, smul_eq_mul, hbox_vol] at h2
    linarith
  have hint_le : ∫ q in solidEllipse, (q.1 ^ 2 + q.2 ^ 2) ≤
      (1 / 2) * volume.real solidEllipse := by
    have hle : ∫ q in solidEllipse, (q.1 ^ 2 + q.2 ^ 2) ≤ ∫ _q in solidEllipse, (1 / 2 : ℝ) := by
      refine setIntegral_mono_on hint (integrableOn_const hfin) hmeas ?_
      intro q hq
      rw [solidEllipse_iff] at hq
      nlinarith [sq_nonneg q.1]
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  refine ⟨by unfold momentOfInertia; positivity, ?_⟩
  unfold momentOfInertia
  have hdiv_pos : 0 < m / volume.real solidEllipse := div_pos hm hvol_pos
  calc (m / volume.real solidEllipse) * ∫ q in solidEllipse, (q.1 ^ 2 + q.2 ^ 2)
      ≤ (m / volume.real solidEllipse) * ((1 / 2) * volume.real solidEllipse) :=
        mul_le_mul_of_nonneg_left hint_le hdiv_pos.le
    _ = (1 / 2) * m := by field_simp [hvol_pos.ne']

private lemma arcSpeed_pos (x : ℝ) : 0 < arcSpeed x :=
  Real.sqrt_pos.mpr (by positivity)

private lemma trackN_unit (x : ℝ) : dot2 (trackN x) (trackN x) = 1 := by
  have hs_pos : 0 < arcSpeed x := arcSpeed_pos x
  have hsq : arcSpeed x ^ 2 = 1 + Real.cos (2 * x) ^ 2 := Real.sq_sqrt (by positivity)
  simp only [dot2, trackN]
  field_simp [hs_pos.ne']
  linarith

private lemma tangency_formula {c0 : ℝ × ℝ} {ψ x : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ ellipseBoundary)
    (hcontact : c0 + rot ψ q = sineCurve x)
    (habove : ∀ z ∈ solidEllipse,
      (1 / 2) * Real.sin (2 * (c0 + rot ψ z).1) ≤ (c0 + rot ψ z).2) :
    let v := rot (-ψ) (trackN x)
    let H := Real.sqrt (v.1 ^ 2 + 2 * v.2 ^ 2)
    q = (-v.1 / (2 * H), -v.2 / H) := by
  intro v H
  have hq_eq : 4 * q.1 ^ 2 + 2 * q.2 ^ 2 = 1 := (ellipseBoundary_iff q).mp hq
  have hs_pos : 0 < arcSpeed x := arcSpeed_pos x
  have hH_sq : H ^ 2 = v.1 ^ 2 + 2 * v.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hH_pos : 0 < H := by
    have hvu : v.1 ^ 2 + v.2 ^ 2 = 1 := by
      have h := dot2_rot (-ψ) (trackN x) (trackN x)
      rw [trackN_unit] at h
      simpa only [dot2, sq, v] using h
    exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v.2])
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- Boundary variation yields 2 * q.1 * v.2 = q.2 * v.1.
  let γ : ℝ → ℝ × ℝ := fun ε =>
    (Real.cos ε * q.1 - (1 / Real.sqrt 2) * Real.sin ε * q.2,
     Real.sqrt 2 * Real.sin ε * q.1 + Real.cos ε * q.2)
  have hγ_mem : ∀ ε : ℝ, γ ε ∈ solidEllipse := by
    intro ε
    rw [solidEllipse_iff]
    have hcs : Real.cos ε ^ 2 + Real.sin ε ^ 2 = 1 := Real.cos_sq_add_sin_sq ε
    have hid : 4 * (γ ε).1 ^ 2 + 2 * (γ ε).2 ^ 2 =
        (Real.cos ε ^ 2 + Real.sin ε ^ 2) * (4 * q.1 ^ 2 + 2 * q.2 ^ 2) := by
      have hinv : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
        field_simp [hsqrt2_pos.ne']
        exact hsqrt2_sq.symm
      change 4 * (Real.cos ε * q.1 - (1 / Real.sqrt 2) * Real.sin ε * q.2) ^ 2 +
          2 * (Real.sqrt 2 * Real.sin ε * q.1 + Real.cos ε * q.2) ^ 2 =
        (Real.cos ε ^ 2 + Real.sin ε ^ 2) * (4 * q.1 ^ 2 + 2 * q.2 ^ 2)
      rw [hinv]
      linear_combination
        (2 * Real.sin ε ^ 2 * q.1 ^ 2 + Real.sin ε ^ 2 * q.2 ^ 2) * hsqrt2_sq
    rw [hid, hcs, hq_eq]
    norm_num
  have hγ0 : γ 0 = q := by
    ext <;> simp [γ]
  have hγ_deriv : HasDerivAt γ ((1 / Real.sqrt 2) • (-q.2, 2 * q.1)) 0 := by
    have h1 := hd_sub_pt ((Real.hasDerivAt_cos 0).mul_const q.1)
      (((Real.hasDerivAt_sin 0).const_mul (1 / Real.sqrt 2)).mul_const q.2)
    have h2 := hd_add_pt (((Real.hasDerivAt_sin 0).const_mul (Real.sqrt 2)).mul_const q.1)
      ((Real.hasDerivAt_cos 0).mul_const q.2)
    refine (h1.prodMk h2).congr_deriv ?_
    ext
    · simp only [Real.cos_zero, Real.sin_zero, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Real.cos_zero, Real.sin_zero, Prod.smul_snd, smul_eq_mul]
      field_simp [hsqrt2_pos.ne']
      linear_combination q.1 * hsqrt2_sq
  let P : ℝ → ℝ × ℝ := fun ε => c0 + rot ψ (γ ε)
  have hP0 : P 0 = sineCurve x := by
    simp only [P, hγ0, hcontact]
  let dP : ℝ × ℝ := rot ψ ((1 / Real.sqrt 2) • (-q.2, 2 * q.1))
  have hP_deriv : HasDerivAt P dP 0 :=
    (hd_add_pt (hasDerivAt_const (0 : ℝ) c0) (hasDerivAt_rot_const ψ hγ_deriv)).congr_deriv
      (zero_add dP)
  let Φ : ℝ → ℝ := fun ε => (P ε).2 - (1 / 2) * Real.sin (2 * (P ε).1)
  have hΦ_deriv : HasDerivAt Φ (dP.2 - Real.cos (2 * x) * dP.1) 0 := by
    have hsin : HasDerivAt (fun ε => (1 / 2) * Real.sin (2 * (P ε).1))
        ((1 / 2) * (Real.cos (2 * (P 0).1) * (2 * dP.1))) 0 :=
      ((Real.hasDerivAt_sin (2 * (P 0).1)).comp 0
        ((hd_fst_pt hP_deriv).const_mul 2)).const_mul (1 / 2)
    refine (hd_sub_pt (hd_snd_pt hP_deriv) hsin).congr_deriv ?_
    have hP0x : (P 0).1 = x := by rw [hP0]; rfl
    rw [hP0x]
    ring
  have hΦ_min : IsLocalMin Φ 0 := by
    refine Filter.Eventually.of_forall (fun ε => ?_)
    have h0 : Φ 0 = 0 := by simp [Φ, hP0, sineCurve]
    rw [h0]
    have hge := habove (γ ε) (hγ_mem ε)
    dsimp only [Φ, P]
    linarith
  have hΦ_zero : dP.2 - Real.cos (2 * x) * dP.1 = 0 := by
    have := hΦ_min.deriv_eq_zero
    rwa [hΦ_deriv.deriv] at this
  have hcol : 2 * q.1 * v.2 = q.2 * v.1 := by
    have hdot : dot2 dP (trackN x) = (dP.2 - Real.cos (2 * x) * dP.1) / arcSpeed x := by
      simp only [dot2, trackN]
      ring
    rw [hΦ_zero, zero_div] at hdot
    have hrot : dot2 dP (trackN x) =
        (1 / Real.sqrt 2) * (-q.2 * v.1 + 2 * q.1 * v.2) := by
      rw [← dot2_rot (-ψ) dP (trackN x)]
      simp only [dP, rot_cancel_neg, v, dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hrot] at hdot
    have hinv : (1 / Real.sqrt 2 : ℝ) ≠ 0 := one_div_ne_zero hsqrt2_pos.ne'
    have hz : -q.2 * v.1 + 2 * q.1 * v.2 = 0 := (mul_eq_zero.mp hdot).resolve_left hinv
    linarith
  -- Inward radial variation yields q.1 * v.1 + q.2 * v.2 ≤ 0.
  let Qr : ℝ → ℝ × ℝ := fun lam => c0 + rot ψ ((1 - lam) • q)
  have hQr0 : Qr 0 = sineCurve x := by simp [Qr, hcontact]
  let dQr : ℝ × ℝ := rot ψ (-q)
  have hQr_deriv : HasDerivAt Qr dQr 0 := by
    have hs : HasDerivAt (fun lam : ℝ => 1 - lam) (-1) 0 :=
      (hd_sub_pt (hasDerivAt_const (0 : ℝ) (1 : ℝ)) (hasDerivAt_id 0)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun lam : ℝ => (1 - lam) • q) (-q) 0 :=
      (hs.smul_const q).congr_deriv (by simp)
    exact (hd_add_pt (hasDerivAt_const (0 : ℝ) c0) (hasDerivAt_rot_const ψ hlin)).congr_deriv
      (zero_add dQr)
  let Ψ : ℝ → ℝ := fun lam => (Qr lam).2 - (1 / 2) * Real.sin (2 * (Qr lam).1)
  have hΨ_deriv : HasDerivAt Ψ (dQr.2 - Real.cos (2 * x) * dQr.1) 0 := by
    have hsin : HasDerivAt (fun lam => (1 / 2) * Real.sin (2 * (Qr lam).1))
        ((1 / 2) * (Real.cos (2 * (Qr 0).1) * (2 * dQr.1))) 0 :=
      ((Real.hasDerivAt_sin (2 * (Qr 0).1)).comp 0
        ((hd_fst_pt hQr_deriv).const_mul 2)).const_mul (1 / 2)
    refine (hd_sub_pt (hd_snd_pt hQr_deriv) hsin).congr_deriv ?_
    have hQr0x : (Qr 0).1 = x := by rw [hQr0]; rfl
    rw [hQr0x]
    ring
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hQr0, sineCurve]
  have hΨ_nonneg : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ slope Ψ 0 lam := by
    intro lam ⟨hl0, hl1⟩
    rw [slope_def_field, hΨ0, sub_zero, sub_zero]
    refine div_nonneg ?_ hl0.le
    have hmem : (1 - lam) • q ∈ solidEllipse := by
      rw [solidEllipse_iff]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h1 : (1 - lam) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hge := habove ((1 - lam) • q) hmem
    dsimp only [Ψ, Qr]
    linarith
  have hdΨ_nonneg : 0 ≤ dQr.2 - Real.cos (2 * x) * dQr.1 := by
    have htend : Tendsto (slope Ψ 0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (dQr.2 - Real.cos (2 * x) * dQr.1)) :=
      (hasDerivAt_iff_tendsto_slope.mp hΨ_deriv).mono_left
        (nhdsWithin_mono 0 (fun _ hy => ne_of_gt hy))
    have hev : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ slope Ψ 0 lam := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with lam hlam
      exact hΨ_nonneg lam hlam
    exact ge_of_tendsto htend hev
  have hsign : q.1 * v.1 + q.2 * v.2 ≤ 0 := by
    have hdot : dot2 dQr (trackN x) = (dQr.2 - Real.cos (2 * x) * dQr.1) / arcSpeed x := by
      simp only [dot2, trackN]
      ring
    have hnn : 0 ≤ dot2 dQr (trackN x) := hdot ▸ div_nonneg hdΨ_nonneg hs_pos.le
    have hrot : dot2 dQr (trackN x) = -(q.1 * v.1 + q.2 * v.2) := by
      rw [← dot2_rot (-ψ) dQr (trackN x)]
      simp only [dQr, rot_cancel_neg, v, dot2, Prod.fst_neg, Prod.snd_neg]
      ring
    linarith
  -- Solve uniquely for q.
  have hsum_sq : (2 * q.1 * v.1 + 2 * q.2 * v.2) ^ 2 = H ^ 2 := by
    rw [hH_sq]
    linear_combination (v.1 ^ 2 + 2 * v.2 ^ 2) * hq_eq -
      2 * (2 * q.1 * v.2 - q.2 * v.1) * (by linarith : 2 * q.1 * v.2 - q.2 * v.1 = 0)
  have hsum_eq : 2 * q.1 * v.1 + 2 * q.2 * v.2 = -H := by nlinarith
  have hq1 : q.1 = -v.1 / (2 * H) := by
    have hmul : 2 * q.1 * H ^ 2 = -v.1 * H := by
      calc 2 * q.1 * H ^ 2 = 2 * q.1 * (v.1 ^ 2 + 2 * v.2 ^ 2) := by rw [hH_sq]
        _ = v.1 * (2 * q.1 * v.1) + 2 * v.2 * (2 * q.1 * v.2) := by ring
        _ = v.1 * (2 * q.1 * v.1) + 2 * v.2 * (q.2 * v.1) := by rw [hcol]
        _ = v.1 * (2 * q.1 * v.1 + 2 * q.2 * v.2) := by ring
        _ = -v.1 * H := by rw [hsum_eq]; ring
    field_simp [hH_pos.ne']
    nlinarith
  have hq2 : q.2 = -v.2 / H := by
    have hmul : q.2 * H ^ 2 = -v.2 * H := by
      calc q.2 * H ^ 2 = q.2 * (v.1 ^ 2 + 2 * v.2 ^ 2) := by rw [hH_sq]
        _ = v.1 * (q.2 * v.1) + 2 * v.2 * (q.2 * v.2) := by ring
        _ = v.1 * (2 * q.1 * v.2) + 2 * v.2 * (q.2 * v.2) := by rw [← hcol]
        _ = v.2 * (2 * q.1 * v.1 + 2 * q.2 * v.2) := by ring
        _ = -v.2 * H := by rw [hsum_eq]; ring
    field_simp [hH_pos.ne']
    nlinarith
  exact Prod.ext hq1 hq2

private noncomputable def crestX (k : ℕ) : ℝ :=
  Real.pi / 4 + (k : ℝ) * Real.pi

private lemma crest_frenet_derivs (k : ℕ) :
    arcSpeed (crestX k) = 1 ∧
      sineCurve (crestX k) = (crestX k, 1 / 2) ∧
      trackT (crestX k) = (1, 0) ∧
      trackN (crestX k) = (0, 1) ∧
      HasDerivAt sineCurve (1, 0) (crestX k) ∧
      HasDerivAt trackT (0, -2) (crestX k) ∧
      HasDerivAt trackN (2, 0) (crestX k) := by
  set xk : ℝ := crestX k
  have h2x : 2 * xk = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
    simp only [xk, crestX]
    ring
  have hsin : Real.sin (2 * xk) = 1 := by
    rw [h2x, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * xk) = 0 := by
    rw [h2x, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have has : arcSpeed xk = 1 := by simp [arcSpeed, hcos]
  have hsc : sineCurve xk = (xk, 1 / 2) := by simp [sineCurve, hsin]
  have htT : trackT xk = (1, 0) := by simp [trackT, has, hcos]
  have htN : trackN xk = (0, 1) := by simp [trackN, has, hcos]
  have hcos_d : HasDerivAt (fun z : ℝ => Real.cos (2 * z)) (-2) xk :=
    ((Real.hasDerivAt_cos (2 * xk)).comp xk ((hasDerivAt_id xk).const_mul 2)).congr_deriv
      (by simp [hsin])
  have hsin_d : HasDerivAt (fun z : ℝ => Real.sin (2 * z)) 0 xk :=
    ((Real.hasDerivAt_sin (2 * xk)).comp xk ((hasDerivAt_id xk).const_mul 2)).congr_deriv
      (by simp [hcos])
  have has_d : HasDerivAt arcSpeed 0 xk := by
    have hinner : HasDerivAt (fun z : ℝ => 1 + Real.cos (2 * z) ^ 2) 0 xk :=
      (hd_add_pt (hasDerivAt_const xk (1 : ℝ)) (hcos_d.pow 2)).congr_deriv (by simp [hcos])
    exact (hinner.sqrt (by simp [hcos])).congr_deriv (by simp)
  have hsc_d : HasDerivAt sineCurve (1, 0) xk :=
    ((hasDerivAt_id xk).prodMk (hsin_d.const_mul (1 / 2))).congr_deriv (by simp)
  have has_ne : arcSpeed xk ≠ 0 := by rw [has]; norm_num
  have htT_d : HasDerivAt trackT (0, -2) xk := by
    have h1 := hd_div_pt (hasDerivAt_const xk (1 : ℝ)) has_d has_ne
    have h2 := hd_div_pt hcos_d has_d has_ne
    exact (h1.prodMk h2).congr_deriv (by simp [has])
  have htN_d : HasDerivAt trackN (2, 0) xk := by
    have h1 := hd_div_pt (hd_neg_pt hcos_d) has_d has_ne
    have h2 := hd_div_pt (hasDerivAt_const xk (1 : ℝ)) has_d has_ne
    exact (h1.prodMk h2).congr_deriv (by simp [has])
  exact ⟨has, hsc, htT, htN, hsc_d, htT_d, htN_d⟩

/-- Pure algebraic contradiction at a crest once the Newton-Euler and energy identities have been
evaluated at `ts > 0`. -/
private lemma crest_scalar_contradiction
    {m g θ I Hs v1 v2 vx ω α dh dρ Nts Ftts c0x c0y xk E0 : ℝ}
    (hm : 0 < m) (hg : 0 < g) (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hI_pos : 0 < I) (hI_le : I ≤ (1 / 2) * m)
    (hvu : v1 ^ 2 + v2 ^ 2 = 1) (hH1 : 1 ≤ Hs) (hHle32 : Hs ≤ 3 / 2)
    (hHsq : Hs ^ 2 = v1 ^ 2 + 2 * v2 ^ 2)
    (hω_eq : ω = (Hs ^ 3 + 2) * vx)
    (hdρ_eq : dρ = (1 - Hs ^ 4 / 2) * vx)
    (hhρ_id : (Hs / 2) * dh + (v1 * v2 / (2 * Hs)) * dρ = (v1 * v2 / (2 * Hs)) * vx)
    (hFt_eq : Ftts = m * (α * (Hs / 2) + ω * dh + 2 * ω * (v1 * v2 / (2 * Hs)) * vx -
      g * Real.sin θ))
    (hN_eq : Nts = m * (α * (v1 * v2 / (2 * Hs)) + ω * dρ - 2 * ω * (Hs / 2) * vx +
      g * Real.cos θ))
    (htorque : -(I * α) = (v1 * v2 / (2 * Hs)) * Nts + (Hs / 2) * Ftts)
    (hc0x : xk - c0x = v1 * v2 / (2 * Hs))
    (hc0y : 1 / 2 - c0y = -(Hs / 2))
    (hE_ts : (1 / 2) * m * ((ω * (Hs / 2)) ^ 2 + (ω * (v1 * v2 / (2 * Hs))) ^ 2) +
      (1 / 2) * I * ω ^ 2 +
      m * g * (-c0x * Real.sin θ + c0y * Real.cos θ) = E0)
    (henergy_req : 36 * m * g < E0 + m * g * ((xk - 1) * Real.sin θ - 2))
    (hN_ts : 0 ≤ Nts) : False := by
  have hsinθ_nn : 0 ≤ Real.sin θ :=
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])).le
  have hsinθ_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hcosθ_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hcosθ_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hH_pos : 0 < Hs := by linarith
  set hs : ℝ := Hs / 2 with hhs_def
  set ρs : ℝ := v1 * v2 / (2 * Hs) with hρs_def
  set Q : ℝ := hs ^ 2 + ρs ^ 2 + I / m with hQ_def
  have hhs_ge : 1 / 2 ≤ hs := by linarith
  have hhs_le : hs ≤ 3 / 4 := by linarith
  have hρs_abs : |ρs| ≤ 1 / 4 := by
    have h1 : -(1 / 2) ≤ v1 * v2 := by
      have := sq_nonneg (v1 + v2)
      linarith
    have h2 : v1 * v2 ≤ 1 / 2 := by
      have := sq_nonneg (v1 - v2)
      linarith
    have hprod_le : |v1 * v2| ≤ 1 / 2 := abs_le.mpr ⟨h1, h2⟩
    rw [hρs_def, abs_div, abs_of_pos (by positivity : 0 < 2 * Hs),
      div_le_iff₀ (by positivity : 0 < 2 * Hs)]
    linarith
  have hQ_ge : 1 / 4 ≤ Q := by
    have hIm : 0 ≤ I / m := div_nonneg hI_pos.le hm.le
    have hhs2 : (1 / 4 : ℝ) ≤ hs ^ 2 := by
      have := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) hhs_ge
      linarith
    have hρs2 : 0 ≤ ρs ^ 2 := sq_nonneg ρs
    linarith
  have hQ_pos : 0 < Q := by linarith
  have hQ_le : Q ≤ 1 := by
    have hhr_le : hs ^ 2 + ρs ^ 2 ≤ 1 / 2 := by
      have hid : 4 * Hs ^ 2 * (hs ^ 2 + ρs ^ 2) = Hs ^ 4 + v1 ^ 2 * v2 ^ 2 := by
        rw [hhs_def, hρs_def]
        field_simp [hH_pos.ne']
        ring
      have hH2_le : Hs ^ 2 ≤ 2 := by
        have := sq_nonneg v1
        linarith
      have hv1 : v1 ^ 2 = 2 - Hs ^ 2 := by linarith
      have hv2 : v2 ^ 2 = Hs ^ 2 - 1 := by linarith
      have hexp : Hs ^ 4 + v1 ^ 2 * v2 ^ 2 = 3 * Hs ^ 2 - 2 := by
        rw [hv1, hv2]
        ring
      have hle : 4 * Hs ^ 2 * (hs ^ 2 + ρs ^ 2) ≤ 4 * Hs ^ 2 * (1 / 2) := by linarith
      exact le_of_mul_le_mul_left hle (by positivity : 0 < 4 * Hs ^ 2)
    have hIm : I / m ≤ 1 / 2 := (div_le_iff₀ hm).mpr hI_le
    linarith
  have hα_eq : α = (hs * g * Real.sin θ - ρs * g * Real.cos θ - ω * ρs * vx) / Q := by
    refine eq_div_of_mul_eq hQ_pos.ne' ?_
    have h1 : m * (α * Q) = m * (hs * g * Real.sin θ - ρs * g * Real.cos θ -
        ω * (hs * dh + ρs * dρ)) := by
      have hId : m * (I / m) = I := mul_div_cancel₀ I hm.ne'
      rw [hFt_eq, hN_eq] at htorque
      rw [hQ_def]
      linear_combination -htorque + α * hId
    rw [hhρ_id] at h1
    exact mul_left_cancel₀ hm.ne' (by linarith)
  have hN_bound : Nts / m ≤ -(3 / 2) * vx ^ 2 + 3 * g := by
    have hNm : Nts / m =
        (Hs ^ 3 + 2) * (1 - Hs ^ 4 / 2 - Hs - ρs ^ 2 / Q) * vx ^ 2 +
          (Real.cos θ + ρs / Q * (hs * Real.sin θ - ρs * Real.cos θ)) * g := by
      rw [hN_eq, mul_div_cancel_left₀ _ hm.ne', hα_eq, hω_eq, hdρ_eq, hhs_def]
      field_simp [hQ_pos.ne']
      ring
    have hA_le : (Hs ^ 3 + 2) * (1 - Hs ^ 4 / 2 - Hs - ρs ^ 2 / Q) ≤ -(3 / 2) := by
      have hH3 : 1 ≤ Hs ^ 3 := one_le_pow₀ hH1
      have hH4 : 1 ≤ Hs ^ 4 := one_le_pow₀ hH1
      have hρQ : 0 ≤ ρs ^ 2 / Q := div_nonneg (sq_nonneg ρs) hQ_pos.le
      have hf1 : 0 ≤ (Hs ^ 3 + 2) - 3 := by linarith
      have hf2 : 1 - Hs ^ 4 / 2 - Hs - ρs ^ 2 / Q ≤ -(1 / 2) := by linarith
      have hmul : ((Hs ^ 3 + 2) - 3) * (1 - Hs ^ 4 / 2 - Hs - ρs ^ 2 / Q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hf1 (by linarith)
      linarith
    have hB_le : Real.cos θ + ρs / Q * (hs * Real.sin θ - ρs * Real.cos θ) ≤ 3 := by
      have hρQ_abs : |ρs / Q| ≤ 1 := by
        rw [abs_div, abs_of_pos hQ_pos, div_le_one hQ_pos]
        linarith
      have hρs_b := abs_le.mp hρs_abs
      have ht1 : 0 ≤ hs * Real.sin θ := mul_nonneg (by linarith) hsinθ_nn
      have ht2 : hs * Real.sin θ ≤ 3 / 4 :=
        (mul_le_mul hhs_le hsinθ_le hsinθ_nn (by norm_num)).trans (by norm_num)
      have ht3 : -(1 / 4) ≤ ρs * Real.cos θ := by
        have := mul_le_mul_of_nonneg_right hρs_b.1 hcosθ_nn
        have := mul_le_one₀ hcosθ_le hcosθ_nn
        calc -(1 / 4 : ℝ) ≤ -(1 / 4) * Real.cos θ := by linarith
          _ ≤ ρs * Real.cos θ := mul_le_mul_of_nonneg_right hρs_b.1 hcosθ_nn
      have ht4 : ρs * Real.cos θ ≤ 1 / 4 := by
        by_cases hρp : 0 ≤ ρs
        · exact (mul_le_mul hρs_b.2 hcosθ_le hcosθ_nn (by norm_num)).trans (by norm_num)
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hρp) hcosθ_nn).trans (by norm_num)
      have hterm_abs : |hs * Real.sin θ - ρs * Real.cos θ| ≤ 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hprod : ρs / Q * (hs * Real.sin θ - ρs * Real.cos θ) ≤ 2 :=
        calc ρs / Q * (hs * Real.sin θ - ρs * Real.cos θ)
            ≤ |ρs / Q * (hs * Real.sin θ - ρs * Real.cos θ)| := le_abs_self _
          _ = |ρs / Q| * |hs * Real.sin θ - ρs * Real.cos θ| := abs_mul _ _
          _ ≤ 1 * 2 := mul_le_mul hρQ_abs hterm_abs (abs_nonneg _) (by norm_num)
          _ = 2 := one_mul 2
      linarith
    rw [hNm]
    have h1 : (Hs ^ 3 + 2) * (1 - Hs ^ 4 / 2 - Hs - ρs ^ 2 / Q) * vx ^ 2 ≤
        -(3 / 2) * vx ^ 2 := mul_le_mul_of_nonneg_right hA_le (sq_nonneg vx)
    have h2 : (Real.cos θ + ρs / Q * (hs * Real.sin θ - ρs * Real.cos θ)) * g ≤ 3 * g :=
      mul_le_mul_of_nonneg_right hB_le hg.le
    linarith
  have hKE_le : (1 / 2) * m * ((ω * hs) ^ 2 + (ω * ρs) ^ 2) +
      (1 / 2) * I * ω ^ 2 ≤ 18 * m * vx ^ 2 := by
    have hke_eq : (1 / 2) * m * ((ω * hs) ^ 2 + (ω * ρs) ^ 2) +
        (1 / 2) * I * ω ^ 2 = (1 / 2) * m * ((Hs ^ 3 + 2) ^ 2 * Q) * vx ^ 2 := by
      have hId : m * (I / m) = I := mul_div_cancel₀ I hm.ne'
      rw [hQ_def, hω_eq]
      linear_combination (-(1 / 2) * ((Hs ^ 3 + 2) ^ 2 * vx ^ 2)) * hId
    rw [hke_eq]
    have hH3_le : Hs ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hH_pos.le hHle32 3
    have hH3p_le : Hs ^ 3 + 2 ≤ 6 := by linarith
    have hsq_le : (Hs ^ 3 + 2) ^ 2 ≤ 36 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ Hs ^ 3 + 2) hH3p_le 2
      linarith
    have hprod_le : (Hs ^ 3 + 2) ^ 2 * Q ≤ 36 :=
      (mul_le_mul hsq_le hQ_le hQ_pos.le (by norm_num)).trans (by norm_num)
    have h3 : (1 / 2) * m * ((Hs ^ 3 + 2) ^ 2 * Q) * vx ^ 2 ≤
        (1 / 2) * m * 36 * vx ^ 2 := by
      have := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ (1 / 2) * m by positivity)
      exact mul_le_mul_of_nonneg_right this (sq_nonneg vx)
    linarith
  have hPE_le : m * g * (-c0x * Real.sin θ + c0y * Real.cos θ) ≤
      m * g * (-(xk - 1) * Real.sin θ + 2) := by
    have hρs_b := abs_le.mp hρs_abs
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hm hg).le
    have hx1 : -c0x ≤ -(xk - 1) := by linarith
    have hx2 : -c0x * Real.sin θ ≤ -(xk - 1) * Real.sin θ :=
      mul_le_mul_of_nonneg_right hx1 hsinθ_nn
    have hy1 : 0 ≤ c0y := by linarith
    have hy2 : c0y ≤ 2 := by linarith
    have hy3 : c0y * Real.cos θ ≤ 2 :=
      (mul_le_mul hy2 hcosθ_le hcosθ_nn (by norm_num)).trans (by norm_num)
    linarith
  have h18 : 36 * m * g < 18 * m * vx ^ 2 := by linarith
  have hvx_gt : 2 * g < vx ^ 2 := by
    have : 18 * m * (2 * g) < 18 * m * vx ^ 2 := by linarith
    exact lt_of_mul_lt_mul_left this (by positivity : 0 ≤ 18 * m)
  have hNm_nn : 0 ≤ Nts / m := div_nonneg hN_ts hm.le
  linarith

/-- At any positive time `ts > 0` when the contact parameter reaches a crest `crestX k`, the
track-frame kinematics and Newton-Euler equations give both the normal-force upper bound
`N ≤ m * (-(3 / 2) * vx ^ 2 + 3 * g)` and the kinetic-energy upper bound
`KE ≤ 18 * m * vx ^ 2` together with the potential-energy bound at `crestX k`. -/
private lemma crest_liftoff_contradiction
    {m g θ I : ℝ} (hm : 0 < m) (hg : 0 < g)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hI_pos : 0 < I) (hI_le : I ≤ (1 / 2) * m)
    {c0 : ℝ → ℝ × ℝ} {ψ x N Ft : ℝ → ℝ}
    (hc0_d1 : Differentiable ℝ c0) (hψ_d1 : Differentiable ℝ ψ)
    (hψ_d2 : Differentiable ℝ (deriv ψ)) (hx_d1 : Differentiable ℝ x)
    (hno_slip0 : ∀ t : ℝ, 0 ≤ t →
      deriv c0 t + deriv ψ t • perp (sineCurve (x t) - c0 t) = 0)
    (hq_form : ∀ t : ℝ, 0 ≤ t →
      let v := rot (-(ψ t)) (trackN (x t))
      let H := Real.sqrt (v.1 ^ 2 + 2 * v.2 ^ 2)
      rot (-(ψ t)) (sineCurve (x t) - c0 t) = (-v.1 / (2 * H), -v.2 / H))
    (hlin0 : ∀ t : ℝ, 0 ≤ t →
      m • deriv (deriv c0) t =
        (m * g * Real.sin θ, -(m * g * Real.cos θ)) +
          N t • trackN (x t) + Ft t • trackT (x t))
    (hang0 : ∀ t : ℝ, 0 ≤ t →
      I * deriv (deriv ψ) t =
        cross (sineCurve (x t) - c0 t) (N t • trackN (x t) + Ft t • trackT (x t)))
    {k : ℕ} {ts E0 : ℝ} (hts_pos : 0 < ts) (hxts : x ts = crestX k)
    (hE_ts : (1 / 2) * m * dot2 (deriv c0 ts) (deriv c0 ts) +
      (1 / 2) * I * deriv ψ ts ^ 2 +
      m * g * (-(c0 ts).1 * Real.sin θ + (c0 ts).2 * Real.cos θ) = E0)
    (henergy_req : 36 * m * g < E0 + m * g * ((crestX k - 1) * Real.sin θ - 2))
    (hN_ts : 0 ≤ N ts) : False := by
  let r0 : ℝ → ℝ × ℝ := fun t => sineCurve (x t) - c0 t
  let v : ℝ → ℝ × ℝ := fun t => rot (-(ψ t)) (trackN (x t))
  let H : ℝ → ℝ := fun t => Real.sqrt ((v t).1 ^ 2 + 2 * (v t).2 ^ 2)
  let h : ℝ → ℝ := fun t => H t / 2
  let ρ : ℝ → ℝ := fun t => (v t).1 * (v t).2 / (2 * H t)
  have hv_unit : ∀ t : ℝ, (v t).1 ^ 2 + (v t).2 ^ 2 = 1 := by
    intro t
    have hd := dot2_rot (-(ψ t)) (trackN (x t)) (trackN (x t))
    rw [trackN_unit] at hd
    simpa only [v, dot2, sq] using hd
  have hH_bounds : ∀ t : ℝ, 1 ≤ H t ∧ H t ^ 2 = (v t).1 ^ 2 + 2 * (v t).2 ^ 2 ∧
      H t ≤ 3 / 2 := by
    intro t
    have hvu := hv_unit t
    have hsq : H t ^ 2 = (v t).1 ^ 2 + 2 * (v t).2 ^ 2 := Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ H t := Real.sqrt_nonneg _
    have hge1 : 1 ≤ H t := by nlinarith [sq_nonneg (v t).2]
    have hle2 : H t ^ 2 ≤ 2 := by nlinarith [sq_nonneg (v t).1]
    exact ⟨hge1, hsq, by nlinarith⟩
  have hrotT : ∀ t : ℝ, rot (-(ψ t)) (trackT (x t)) = ((v t).2, -(v t).1) := by
    intro t
    have hTperp : trackT (x t) = (-1 : ℝ) • perp (trackN (x t)) := by
      ext <;> simp only [trackT, trackN, perp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [hTperp, rot_smul_pt, rot_perp]
    change (-1 : ℝ) • perp (v t) = ((v t).2, -(v t).1)
    ext <;> simp [perp]
  have hr0_frenet : ∀ t : ℝ, 0 ≤ t → r0 t = ρ t • trackT (x t) - h t • trackN (x t) := by
    intro t ht
    have hinv : rot (-(ψ t)) (r0 t) =
        rot (-(ψ t)) (ρ t • trackT (x t) - h t • trackN (x t)) := by
      rw [hq_form t ht, rot_sub_pt, rot_smul_pt, rot_smul_pt, hrotT]
      obtain ⟨hH1, hHsq, _⟩ := hH_bounds t
      have hH_ne : H t ≠ 0 := by linarith
      have hvu := hv_unit t
      change (-(v t).1 / (2 * H t), -(v t).2 / H t) =
        (ρ t * (v t).2 - h t * (v t).1, ρ t * -(v t).1 - h t * (v t).2)
      ext
      · dsimp only [ρ, h]
        field_simp [hH_ne]
        linear_combination (v t).1 * hHsq + (v t).1 * hvu
      · dsimp only [ρ, h]
        field_simp [hH_ne]
        linear_combination (v t).2 * hHsq + 2 * (v t).2 * hvu
    simpa only [rot_neg_cancel] using congrArg (rot (ψ t)) hinv
  have hdc0_frenet : ∀ t : ℝ, 0 ≤ t →
      deriv c0 t = (-deriv ψ t) • (h t • trackT (x t) + ρ t • trackN (x t)) := by
    intro t ht
    have hns := hno_slip0 t ht
    have hperp : perp (r0 t) = h t • trackT (x t) + ρ t • trackN (x t) := by
      rw [hr0_frenet t ht]
      ext <;> simp only [perp, trackT, trackN, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    change deriv c0 t + deriv ψ t • perp (r0 t) = 0 at hns
    rw [hperp] at hns
    ext
    · have h1 := congrArg Prod.fst hns
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1 ⊢
      linarith
    · have h2 := congrArg Prod.snd hns
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2 ⊢
      linarith
  -- Crest kinematics at ts > 0.
  obtain ⟨_, hsc_k, htT_k, htN_k, hsc_d, htT_d, htN_d⟩ := crest_frenet_derivs k
  let vx : ℝ := deriv x ts
  let ω : ℝ := -deriv ψ ts
  let α : ℝ := -deriv (deriv ψ) ts
  let v1 : ℝ := (v ts).1
  let v2 : ℝ := (v ts).2
  let Hs : ℝ := H ts
  let hs : ℝ := h ts
  let ρs : ℝ := ρ ts
  obtain ⟨hH1, hHsq, hHle32⟩ := hH_bounds ts
  have hH_pos : 0 < Hs := by linarith
  have hH_ne : Hs ≠ 0 := hH_pos.ne'
  have hvu : v1 ^ 2 + v2 ^ 2 = 1 := hv_unit ts
  have hx_hd : HasDerivAt x vx ts := (hx_d1 ts).hasDerivAt
  have hψ_hd : HasDerivAt ψ (-ω) ts := (hψ_d1 ts).hasDerivAt.congr_deriv (neg_neg _).symm
  have hnψ_hd : HasDerivAt (fun s => -(ψ s)) ω ts := (hd_neg_pt hψ_hd).congr_deriv (neg_neg ω)
  have htN_comp : HasDerivAt (fun s => trackN (x s)) (2 * vx, 0) ts := by
    have hd : HasDerivAt trackN (2, 0) (x ts) := hxts.symm ▸ htN_d
    exact (hd.scomp ts hx_hd).congr_deriv (by ext <;> simp [mul_comm])
  have htT_comp : HasDerivAt (fun s => trackT (x s)) (0, -(2 * vx)) ts := by
    have hd : HasDerivAt trackT (0, -2) (x ts) := hxts.symm ▸ htT_d
    exact (hd.scomp ts hx_hd).congr_deriv (by ext <;> simp [mul_comm])
  have hv_hd : HasDerivAt v ((2 * vx - ω) • (v2, -v1)) ts := by
    refine (hasDerivAt_rot_apply hnψ_hd htN_comp).congr_deriv ?_
    have hrot20 : rot (-(ψ ts)) (2 * vx, 0) = (2 * vx) • (v2, -v1) := by
      have h10 : ((2 * vx, (0 : ℝ)) : ℝ × ℝ) = (2 * vx) • trackT (x ts) := by
        rw [hxts, htT_k]
        ext <;> simp
      rw [h10, rot_smul_pt, hrotT]
    change ω • perp (v1, v2) + rot (-(ψ ts)) (2 * vx, 0) = (2 * vx - ω) • (v2, -v1)
    rw [hrot20]
    ext <;> simp only [perp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  have hv1_hd : HasDerivAt (fun s => (v s).1) ((2 * vx - ω) * v2) ts := hd_fst_pt hv_hd
  have hv2_hd : HasDerivAt (fun s => (v s).2) (-(2 * vx - ω) * v1) ts :=
    (hd_snd_pt hv_hd).congr_deriv (by simp only [Prod.smul_snd, smul_eq_mul]; ring)
  have hH_hd : HasDerivAt H (-(2 * vx - ω) * v1 * v2 / Hs) ts := by
    have hinner : HasDerivAt (fun s => (v s).1 ^ 2 + 2 * (v s).2 ^ 2)
        (-2 * (2 * vx - ω) * v1 * v2) ts :=
      (hd_add_pt (hv1_hd.pow 2) ((hv2_hd.pow 2).const_mul 2)).congr_deriv (by
        change 2 * v1 ^ 1 * ((2 * vx - ω) * v2) + 2 * (2 * v2 ^ 1 * (-(2 * vx - ω) * v1)) = _
        ring)
    have hne : (v ts).1 ^ 2 + 2 * (v ts).2 ^ 2 ≠ 0 := by
      change v1 ^ 2 + 2 * v2 ^ 2 ≠ 0
      nlinarith
    refine (hinner.sqrt hne).congr_deriv ?_
    change -2 * (2 * vx - ω) * v1 * v2 / (2 * Hs) = -(2 * vx - ω) * v1 * v2 / Hs
    field_simp [hH_ne]
  -- Angular-rate identity ω = (Hs ^ 3 + 2) * vx.
  have hω_eq : ω = (Hs ^ 3 + 2) * vx := by
    let qf : ℝ → ℝ × ℝ := fun s => (-(v s).1 / (2 * H s), -(v s).2 / H s)
    let κ : ℝ := -(2 * vx - ω) / Hs ^ 3
    have hqf_hd : HasDerivAt qf (κ • (v2, -v1)) ts := by
      have h1 := hd_div_pt (hd_neg_pt hv1_hd) (hH_hd.const_mul 2) (by positivity)
      have h2 := hd_div_pt (hd_neg_pt hv2_hd) hH_hd hH_ne
      refine (h1.prodMk h2).congr_deriv ?_
      change ((-((2 * vx - ω) * v2) * (2 * Hs) -
          -v1 * (2 * (-(2 * vx - ω) * v1 * v2 / Hs))) / (2 * Hs) ^ 2,
        (-(-(2 * vx - ω) * v1) * Hs -
          -v2 * (-(2 * vx - ω) * v1 * v2 / Hs)) / Hs ^ 2) = (κ * v2, κ * -v1)
      have heq1 : Hs ^ 2 + v1 ^ 2 = 2 := by
        change H ts ^ 2 + (v ts).1 ^ 2 = 2
        linarith
      have heq2 : Hs ^ 2 - v2 ^ 2 = 1 := by
        change H ts ^ 2 - (v ts).2 ^ 2 = 1
        linarith
      ext
      · dsimp only [κ]
        field_simp [hH_ne]
        linear_combination -((2 * vx - ω) * v2) * heq1
      · dsimp only [κ]
        field_simp [hH_ne]
        linear_combination ((2 * vx - ω) * v1) * heq2
    have hrhs_hd : HasDerivAt (fun s => c0 s + rot (ψ s) (qf s)) (κ, 0) ts := by
      refine (hd_add_pt (hc0_d1 ts).hasDerivAt
        (hasDerivAt_rot_apply hψ_hd hqf_hd)).congr_deriv ?_
      have hrotq : rot (ψ ts) (qf ts) = r0 ts := by
        have hqts : qf ts = rot (-(ψ ts)) (r0 ts) := (hq_form ts hts_pos.le).symm
        rw [hqts, rot_neg_cancel]
      have hrot_dq : rot (ψ ts) (κ • (v2, -v1)) = (κ, 0) := by
        rw [rot_smul_pt, ← hrotT ts, rot_neg_cancel, hxts, htT_k]
        ext <;> simp
      rw [hrotq, hrot_dq]
      have hns := hno_slip0 ts hts_pos.le
      change deriv c0 ts + deriv ψ ts • perp (r0 ts) = 0 at hns
      ext
      · have h1 := congrArg Prod.fst hns
        simp only [ω, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1 ⊢
        linarith
      · have h2 := congrArg Prod.snd hns
        simp only [ω, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2 ⊢
        linarith
    have hev_eq : (fun s => sineCurve (x s)) =ᶠ[nhds ts]
        fun s => c0 s + rot (ψ s) (qf s) := by
      filter_upwards [Ioi_mem_nhds hts_pos] with s hs_pos
      have hqs : qf s = rot (-(ψ s)) (r0 s) := (hq_form s hs_pos.le).symm
      rw [hqs, rot_neg_cancel]
      simp [r0]
    have hlhs_hd : HasDerivAt (fun s => sineCurve (x s)) (vx, 0) ts := by
      have hd : HasDerivAt sineCurve (1, 0) (x ts) := hxts.symm ▸ hsc_d
      exact (hd.scomp ts hx_hd).congr_deriv (by ext <;> simp)
    have hkeq : κ = vx :=
      congrArg Prod.fst ((hrhs_hd.congr_of_eventuallyEq hev_eq).unique hlhs_hd)
    have := (div_eq_iff (pow_ne_zero 3 hH_ne)).mp hkeq
    linarith
  have hdiff_eq : 2 * vx - ω = -(Hs ^ 3 * vx) := by linarith
  -- Second derivative of c0 and elimination of α at ts.
  let dh : ℝ := Hs ^ 2 * v1 * v2 / 2 * vx
  let dρ : ℝ := (1 - Hs ^ 4 / 2) * vx
  have hh_hd : HasDerivAt h dh ts :=
    (hH_hd.div_const 2).congr_deriv (by dsimp only [dh]; rw [hdiff_eq]; field_simp [hH_ne])
  have hρ_hd : HasDerivAt ρ dρ ts := by
    have hH_d' : HasDerivAt H (Hs ^ 2 * v1 * v2 * vx) ts :=
      hH_hd.congr_deriv (by rw [hdiff_eq]; field_simp [hH_ne])
    refine (hd_div_pt (hd_mul_pt hv1_hd hv2_hd) (hH_d'.const_mul 2)
      (by positivity)).congr_deriv ?_
    change (((2 * vx - ω) * v2 * v2 + v1 * (-(2 * vx - ω) * v1)) * (2 * Hs) -
      v1 * v2 * (2 * (Hs ^ 2 * v1 * v2 * vx))) / (2 * Hs) ^ 2 = (1 - Hs ^ 4 / 2) * vx
    rw [hdiff_eq]
    have hv1_sq : v1 ^ 2 = 2 - Hs ^ 2 := by
      change (v ts).1 ^ 2 = 2 - H ts ^ 2
      linarith
    have hv2_sq : v2 ^ 2 = Hs ^ 2 - 1 := by
      change (v ts).2 ^ 2 = H ts ^ 2 - 1
      linarith
    field_simp [hH_ne]
    rw [hv1_sq, hv2_sq]
    ring
  have hhρ_id : hs * dh + ρs * dρ = ρs * vx := by
    change Hs / 2 * (Hs ^ 2 * v1 * v2 / 2 * vx) +
      v1 * v2 / (2 * Hs) * ((1 - Hs ^ 4 / 2) * vx) = v1 * v2 / (2 * Hs) * vx
    field_simp [hH_ne]
    ring
  have hc0_dd : deriv (deriv c0) ts =
      (α * hs + ω * dh + 2 * ω * ρs * vx, α * ρs + ω * dρ - 2 * ω * hs * vx) := by
    have hnψ_d2 : HasDerivAt (fun s => -deriv ψ s) α ts := hd_neg_pt (hψ_d2 ts).hasDerivAt
    have hcomb := hd_add_pt (hd_smul_pt hh_hd htT_comp) (hd_smul_pt hρ_hd htN_comp)
    have hfull := hd_smul_pt hnψ_d2 hcomb
    have hev : deriv c0 =ᶠ[nhds ts]
        fun s => (-deriv ψ s) • (h s • trackT (x s) + ρ s • trackN (x s)) := by
      filter_upwards [Ioi_mem_nhds hts_pos] with s hs_pos
      exact hdc0_frenet s hs_pos.le
    rw [(hfull.congr_of_eventuallyEq hev).deriv]
    change α • (hs • trackT (x ts) + ρs • trackN (x ts)) +
      ω • ((dh • trackT (x ts) + hs • (0, -(2 * vx))) +
        (dρ • trackN (x ts) + ρs • (2 * vx, 0))) = _
    rw [hxts, htT_k, htN_k]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  have hlin_ts := hlin0 ts hts_pos.le
  rw [hxts, htT_k, htN_k, hc0_dd] at hlin_ts
  have hFt_eq : Ft ts = m * (α * hs + ω * dh + 2 * ω * ρs * vx - g * Real.sin θ) := by
    have h1 := congrArg Prod.fst hlin_ts
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
    linarith
  have hN_eq : N ts = m * (α * ρs + ω * dρ - 2 * ω * hs * vx + g * Real.cos θ) := by
    have h2 := congrArg Prod.snd hlin_ts
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
    linarith
  have hr0_ts : r0 ts = (ρs, -hs) := by
    rw [hr0_frenet ts hts_pos.le, hxts, htT_k, htN_k]
    ext <;> simp [hs, ρs]
  have htorque : -(I * α) = ρs * N ts + hs * Ft ts := by
    have hang_ts := hang0 ts hts_pos.le
    change I * deriv (deriv ψ) ts =
      cross (r0 ts) (N ts • trackN (x ts) + Ft ts • trackT (x ts)) at hang_ts
    rw [hr0_ts, hxts, htT_k, htN_k] at hang_ts
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hang_ts
    dsimp only [α]
    linarith
  have hE_ts' : (1 / 2) * m * ((ω * (Hs / 2)) ^ 2 + (ω * (v1 * v2 / (2 * Hs))) ^ 2) +
      (1 / 2) * I * ω ^ 2 +
      m * g * (-(c0 ts).1 * Real.sin θ + (c0 ts).2 * Real.cos θ) = E0 := by
    have hdc : deriv c0 ts = (ω * hs, ω * ρs) := by
      rw [hdc0_frenet ts hts_pos.le, hxts, htT_k, htN_k]
      ext <;> simp [ω, hs, ρs]
    have hψs : deriv ψ ts ^ 2 = ω ^ 2 := by dsimp only [ω]; ring
    rw [hdc, hψs] at hE_ts
    simpa only [dot2, sq] using hE_ts
  have hc0x : crestX k - (c0 ts).1 = v1 * v2 / (2 * Hs) := by
    have h1 : (sineCurve (x ts)).1 - (c0 ts).1 = ρs := congrArg Prod.fst hr0_ts
    rwa [hxts, hsc_k] at h1
  have hc0y : 1 / 2 - (c0 ts).2 = -(Hs / 2) := by
    have h2 : (sineCurve (x ts)).2 - (c0 ts).2 = -hs := congrArg Prod.snd hr0_ts
    rwa [hxts, hsc_k] at h2
  exact crest_scalar_contradiction hm hg hθ hI_pos hI_le hvu hH1 hHle32 hHsq hω_eq rfl
    hhρ_id hFt_eq hN_eq htorque hc0x hc0y hE_ts' henergy_req hN_ts

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468544.main) := by
  rintro ⟨θ, hθ, m, hm, g, hg, M, hN_nonneg, hx_tendsto⟩
  have hsinθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  let I : ℝ := momentOfInertia m
  obtain ⟨hI_pos, hI_le⟩ := momentOfInertia_bounds hm
  let c0 : ℝ → ℝ × ℝ := fun t => rot θ (M.center t)
  let ψ : ℝ → ℝ := fun t => M.angle t + θ
  let x : ℝ → ℝ := M.contactX
  let N : ℝ → ℝ := M.normalForce
  let Ft : ℝ → ℝ := M.tangentialForce
  have hcenter_d1 : Differentiable ℝ M.center :=
    M.center_contDiff.differentiable (by norm_num)
  have hcenter_d2 : Differentiable ℝ (deriv M.center) :=
    (M.center_contDiff.iterate_deriv' 1 1).differentiable (by norm_num)
  have hangle_d1 : Differentiable ℝ M.angle :=
    M.angle_contDiff.differentiable (by norm_num)
  have hangle_d2 : Differentiable ℝ (deriv M.angle) :=
    (M.angle_contDiff.iterate_deriv' 1 1).differentiable (by norm_num)
  have hx_d1 : Differentiable ℝ x :=
    M.contactX_contDiff.differentiable (by norm_num)
  have hc0_deriv : ∀ t : ℝ, deriv c0 t = rot θ (deriv M.center t) :=
    deriv_rot_const θ hcenter_d1
  have hc0_d1 : Differentiable ℝ c0 :=
    fun t => (hasDerivAt_rot_const θ (hcenter_d1 t).hasDerivAt).differentiableAt
  have hc0_deriv2 : ∀ t : ℝ, deriv (deriv c0) t = rot θ (deriv (deriv M.center) t) := by
    intro t
    rw [funext hc0_deriv]
    exact deriv_rot_const θ hcenter_d2 t
  have hc0_d2 : Differentiable ℝ (deriv c0) := by
    rw [funext hc0_deriv]
    exact fun t => (hasDerivAt_rot_const θ (hcenter_d2 t).hasDerivAt).differentiableAt
  have hψ_deriv : ∀ t : ℝ, deriv ψ t = deriv M.angle t := fun t =>
    ((hangle_d1 t).hasDerivAt.add_const θ).deriv
  have hψ_deriv2 : ∀ t : ℝ, deriv (deriv ψ) t = deriv (deriv M.angle) t := by
    intro t
    rw [funext hψ_deriv]
  have hψ_d1 : Differentiable ℝ ψ := hangle_d1.add (differentiable_const θ)
  have hψ_d2 : Differentiable ℝ (deriv ψ) := by
    rw [funext hψ_deriv]
    exact hangle_d2
  have hr0_world : ∀ t : ℝ,
      tiltedSineCurve θ (x t) - M.center t = rot (-θ) (sineCurve (x t) - c0 t) := by
    intro t
    simp only [c0, tiltedSineCurve, rot_sub_pt, rot_cancel_neg]
  have hno_slip0 : ∀ t : ℝ, 0 ≤ t →
      deriv c0 t + deriv ψ t • perp (sineCurve (x t) - c0 t) = 0 := by
    intro t ht
    have h := congrArg (rot θ) (M.no_slip t ht)
    change rot θ (deriv M.center t +
      deriv M.angle t • perp (tiltedSineCurve θ (x t) - M.center t)) = rot θ 0 at h
    rw [rot_zero_pt, rot_add_pt, rot_smul_pt, rot_perp, hr0_world, rot_neg_cancel,
      ← hc0_deriv, ← hψ_deriv] at h
    exact h
  have hlin0 : ∀ t : ℝ, 0 ≤ t →
      m • deriv (deriv c0) t =
        (m * g * Real.sin θ, -(m * g * Real.cos θ)) +
          N t • trackN (x t) + Ft t • trackT (x t) := by
    intro t ht
    have h := congrArg (rot θ) (M.linear_momentum t ht)
    simp only [rot_smul_pt, ← hc0_deriv2, rot_add_pt, tiltedUnitNormal, tiltedUnitTangent,
      rot_neg_cancel] at h
    rw [h]
    change rot θ (0, -(m * g)) + N t • trackN (x t) + Ft t • trackT (x t) = _
    congr 2
    ext <;> simp only [rot] <;> ring
  have hang0 : ∀ t : ℝ, 0 ≤ t →
      I * deriv (deriv ψ) t =
        cross (sineCurve (x t) - c0 t) (N t • trackN (x t) + Ft t • trackT (x t)) := by
    intro t ht
    rw [hψ_deriv2, M.angular_momentum t ht, hr0_world]
    have hfc : N t • tiltedUnitNormal θ (x t) + Ft t • tiltedUnitTangent θ (x t) =
        rot (-θ) (N t • trackN (x t) + Ft t • trackT (x t)) := by
      simp only [rot_add_pt, rot_smul_pt, tiltedUnitNormal, tiltedUnitTangent, trackN, trackT]
    rw [hfc, cross_rot]
  have hq_form : ∀ t : ℝ, 0 ≤ t →
      let v := rot (-(ψ t)) (trackN (x t))
      let H := Real.sqrt (v.1 ^ 2 + 2 * v.2 ^ 2)
      rot (-(ψ t)) (sineCurve (x t) - c0 t) = (-v.1 / (2 * H), -v.2 / H) := by
    intro t ht
    have hq_mem : rot (-(ψ t)) (sineCurve (x t) - c0 t) ∈ ellipseBoundary := by
      have hm_mem := M.contact_mem t ht
      have heq : rot (-(ψ t)) (sineCurve (x t) - c0 t) =
          rot (-(M.angle t)) (tiltedSineCurve θ (x t) - M.center t) := by
        rw [hr0_world, ← rot_add]
        congr 1
        simp only [ψ]
        ring
      rwa [heq]
    have hcontact : c0 t + rot (ψ t) (rot (-(ψ t)) (sineCurve (x t) - c0 t)) =
        sineCurve (x t) := by
      rw [rot_neg_cancel, add_sub_cancel]
    have habove : ∀ z ∈ solidEllipse,
        (1 / 2) * Real.sin (2 * (c0 t + rot (ψ t) z).1) ≤ (c0 t + rot (ψ t) z).2 := by
      intro z hz
      rcases M.above_curve t ht ⟨z, hz, rfl⟩ with ⟨xr, yr, hyr, hpeq⟩
      have hrot := congrArg (rot θ) hpeq
      rw [rot_neg_cancel, rot_add_pt, ← rot_add, add_comm θ (M.angle t)] at hrot
      have h1 : (c0 t + rot (ψ t) z).1 = xr := congrArg Prod.fst hrot
      have h2 : (c0 t + rot (ψ t) z).2 = yr := congrArg Prod.snd hrot
      rwa [h1, h2]
    exact tangency_formula hq_mem hcontact habove
  -- Conservation of total mechanical energy E(t) on [0, ∞).
  let E : ℝ → ℝ := fun t =>
    (1 / 2) * m * dot2 (deriv c0 t) (deriv c0 t) +
      (1 / 2) * I * deriv ψ t ^ 2 +
      m * g * (-(c0 t).1 * Real.sin θ + (c0 t).2 * Real.cos θ)
  have hE_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt E 0 t := by
    intro t ht
    have hke1 : HasDerivAt (fun s => (1 / 2) * m * dot2 (deriv c0 s) (deriv c0 s))
        (dot2 (deriv c0 t) (m • deriv (deriv c0) t)) t :=
      ((hasDerivAt_dot2 (hc0_d2 t).hasDerivAt (hc0_d2 t).hasDerivAt).const_mul
        ((1 / 2) * m)).congr_deriv (by
          simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring)
    have hke2 : HasDerivAt (fun s => (1 / 2) * I * deriv ψ s ^ 2)
        (deriv ψ t * (I * deriv (deriv ψ) t)) t :=
      (((hψ_d2 t).hasDerivAt.pow 2).const_mul ((1 / 2) * I)).congr_deriv (by
        change (1 / 2) * I * (2 * deriv ψ t ^ 1 * deriv (deriv ψ) t) = _
        ring)
    have hpe : HasDerivAt (fun s => m * g * (-(c0 s).1 * Real.sin θ + (c0 s).2 * Real.cos θ))
        (m * g * (-(deriv c0 t).1 * Real.sin θ + (deriv c0 t).2 * Real.cos θ)) t :=
      (hd_add_pt ((hd_neg_pt (hd_fst_pt (hc0_d1 t).hasDerivAt)).mul_const (Real.sin θ))
        ((hd_snd_pt (hc0_d1 t).hasDerivAt).mul_const (Real.cos θ))).const_mul (m * g)
    refine (hd_add_pt (hd_add_pt hke1 hke2) hpe).congr_deriv ?_
    let Fc : ℝ × ℝ := N t • trackN (x t) + Ft t • trackT (x t)
    have hl := hlin0 t ht
    have ha := hang0 t ht
    rw [cross_eq_dot2_perp] at ha
    have hns := hno_slip0 t ht
    rw [hl, ha]
    have hwork : dot2 (deriv c0 t + deriv ψ t • perp (sineCurve (x t) - c0 t)) Fc = 0 := by
      rw [hns]
      simp [dot2]
    rw [← hwork]
    simp only [Fc, dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hE_const : ∀ t : ℝ, 0 ≤ t → E t = E 0 := by
    intro t ht
    exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hE_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hE_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Ici 0 s hs) ▸ ContinuousLinearMap.ext (fun _ => by simp))
      ht (Set.mem_Ici.mpr (le_refl 0))
  -- Choose crest k large enough and cross crestX k at some ts > 0 via IVT.
  let B_req : ℝ := max (x 0 + 1)
    (1 + ((36 * m * g - E 0) / (m * g) + 3) / Real.sin θ)
  obtain ⟨k, hk⟩ := exists_nat_gt ((B_req - Real.pi / 4) / Real.pi)
  have hxk_gt : B_req < crestX k := by
    have := (div_lt_iff₀ Real.pi_pos).mp hk
    dsimp only [crestX]
    linarith
  have hx0_lt : x 0 < crestX k := lt_of_lt_of_le (by linarith)
    ((le_max_left _ _).trans hxk_gt.le)
  have henergy_req : 36 * m * g < E 0 + m * g * ((crestX k - 1) * Real.sin θ - 2) := by
    have hb : 1 + ((36 * m * g - E 0) / (m * g) + 3) / Real.sin θ ≤ B_req := le_max_right _ _
    have h2 : (36 * m * g - E 0) / (m * g) + 3 < (crestX k - 1) * Real.sin θ :=
      (div_lt_iff₀ hsinθ).mp (by linarith)
    have h4 := (div_lt_iff₀ (mul_pos hm hg)).mp
      (show (36 * m * g - E 0) / (m * g) < (crestX k - 1) * Real.sin θ - 2 by linarith)
    linarith
  obtain ⟨T_ev, hT_ev⟩ := Filter.eventually_atTop.mp (hx_tendsto.eventually_ge_atTop (crestX k))
  let T : ℝ := max T_ev 1
  obtain ⟨ts, ⟨hts0, _⟩, hxts⟩ :=
    intermediate_value_Icc (by positivity : (0 : ℝ) ≤ T) hx_d1.continuous.continuousOn
      ⟨hx0_lt.le, hT_ev T (le_max_left _ _)⟩
  have hts_pos : 0 < ts := lt_of_le_of_ne hts0 (fun h0 => hx0_lt.ne (h0 ▸ hxts))
  exact crest_liftoff_contradiction hm hg hθ hI_pos hI_le hc0_d1 hψ_d1 hψ_d2 hx_d1
    hno_slip0 hq_form hlin0 hang0 hts_pos hxts (hE_const ts hts_pos.le) henergy_req
    (hN_nonneg ts hts_pos.le)

end Mo468544Proof
