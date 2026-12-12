import OMAStatements.S_mo_90440
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_90440 Real
namespace PolarSphere
variable {n : ℕ} {p : ℝ} {a b v x : Vec n}

lemma mass_scale (x : Vec n) {r : ℝ} (hr : 0 < r) :
    mass p (r • x) = r^p * mass p x := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [PiLp.smul_apply, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]

lemma mass_pos (p : ℝ) (hx : x ≠ 0) : 0 < mass p x := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! ha
    apply hx
    ext i
    exact ha i
  obtain ⟨i, hi⟩ := h
  exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
    ⟨i, Finset.mem_univ _, Real.rpow_pos_of_pos (abs_pos.mpr hi) _⟩

lemma ne (hp : 0 < p) (hx : mass p x = 1) : x ≠ 0 := by
  intro h
  subst x
  simp [mass, Real.zero_rpow hp.ne'] at hx

lemma norm_dir (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma radial_mass (hp : 0 < p) (hx : x ≠ 0) : mass p (radial p x) = 1 := by
  have hm := mass_pos p hx
  rw [radial, mass_scale x (Real.rpow_pos_of_pos hm _), ← Real.rpow_mul hm.le,
    div_mul_cancel₀ _ hp.ne', Real.rpow_neg_one, inv_mul_cancel₀ hm.ne']

lemma dir_radial (p : ℝ) (hx : ‖x‖ = 1) : direction (radial p x) = x := by
  have hm := mass_pos p (norm_ne_zero_iff.mp (by rw [hx]; norm_num))
  have hr := Real.rpow_pos_of_pos hm (-1/p)
  rw [radial, direction, norm_smul, Real.norm_of_nonneg hr.le, hx, mul_one,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

lemma radial_dir (hp : 0 < p) (hx : mass p x = 1) : radial p (direction x) = x := by
  have hr := inv_pos.mpr (norm_pos_iff.mpr (ne hp hx))
  rw [radial, direction, mass_scale x hr, hx, mul_one, ← Real.rpow_mul hr.le,
    mul_div_cancel₀ _ hp.ne', Real.rpow_neg_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

lemma ambientVelocity (hb : b ≠ 0) (f : ℝ → Vec n) (w : Vec n) (h : f 0 = b)
    (hf : HasDerivAt f w 0) :
    inner ℝ (direction b) (velocity b w) = 0 ∧
      HasDerivAt (fun t => direction (f t)) (velocity b w) 0 := by
  have hn := norm_ne_zero_iff.mpr hb
  constructor
  · simp only [direction, velocity, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  · have he := hf.norm_sq.sqrt (by simp [h, hn])
    simp only [Real.sqrt_sq (norm_nonneg _), h] at he
    have hdiv : -(2 * inner ℝ b w / (2 * ‖b‖)) / ‖b‖^2 = -(inner ℝ b w / ‖b‖^3) := by
      field_simp
    have hr := (he.inv (by simpa only [h] using hn)).smul hf
    simpa only [Pi.inv_apply, h, hdiv, neg_smul, ← sub_eq_add_neg, direction, velocity] using! hr

lemma dot_spin (hb : b ≠ 0) (hv : inner ℝ (direction b) v = 0) (s t : ℝ) :
    inner ℝ (spin b v s) (spin b v t) = cos (‖v‖ * (s - t)) := by
  have hb' := norm_dir hb
  have hperp : inner ℝ (direction b) (direction v) = 0 := by
    change inner ℝ (direction b) (‖v‖⁻¹ • v) = 0
    rw [real_inner_smul_right, hv, mul_zero]
  have hrev : inner ℝ (direction v) (direction b) = 0 :=
    (real_inner_comm _ _).trans hperp
  by_cases hz : v = 0
  · subst v
    simp [spin, hb']
  · have hv' := norm_dir hz
    simp only [spin, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hperp, hrev, real_inner_self_eq_norm_sq, hb', hv']
    rw [mul_sub, Real.cos_sub]
    ring

lemma norm_spin (hb : b ≠ 0) (hv : inner ℝ (direction b) v = 0) (t : ℝ) :
    ‖spin b v t‖ = 1 := by
  have he := dot_spin hb hv t t
  rw [real_inner_self_eq_norm_sq, sub_self, mul_zero, cos_zero] at he
  nlinarith [norm_nonneg (spin b v t)]

lemma arc (hp : 0 < p) (hb : mass p b = 1) (hv : inner ℝ (direction b) v = 0) :
    geodesic p b v 0 = b ∧ (∀ t, mass p (geodesic p b v t) = 1) ∧
      HasDerivAt (fun t => direction (geodesic p b v t)) v 0 ∧
      ∀ s t, ‖v‖ * |s-t| ≤ π →
        angular (geodesic p b v s) (geodesic p b v t) = ‖v‖ * |s-t| := by
  have hn := norm_spin (ne hp hb) hv
  have hd (t : ℝ) : direction (geodesic p b v t) = spin b v t :=
    dir_radial p (hn t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [geodesic, spin] using radial_dir hp hb
  · intro t
    exact radial_mass hp (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
  · simp_rw [hd]
    have ht : HasDerivAt (fun t : ℝ => ‖v‖ * t) ‖v‖ 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul ‖v‖
    have hdir : ‖v‖ • direction v = v := by
      by_cases h : v = 0
      · simp [h]
      · rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
    have he := (ht.cos.smul_const (direction b)).add (ht.sin.smul_const (direction v))
    simpa [spin, hdir] using! he
  · intro s t hst
    rw [angular, hd, hd, dot_spin (ne hp hb) hv]
    have h : |‖v‖ * (s-t)| = ‖v‖ * |s-t| := by rw [abs_mul, abs_norm]
    rw [← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (h.trans_le hst), h]

lemma reflected (hp : 0 < p) (hb : mass p b = 1) (ha : mass p a = 1) :
    mass p (extrapolate p b a) = 1 ∧
    angular b (extrapolate p b a) = angular b a ∧
    extrapolate p b (extrapolate p b a) = a := by
  have hb' := norm_dir (ne hp hb)
  have ha' := norm_dir (ne hp ha)
  let c := inner ℝ (direction b) (direction a)
  let y := (2 * c) • direction b - direction a
  have he : inner ℝ (direction b) y = c := by
    unfold y c
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb']
    ring
  have hy : ‖y‖ = 1 := by
    have hs : inner ℝ y y = 1 := by
      unfold y c
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hb', ha', real_inner_comm (direction a) (direction b)]
      ring
    rw [real_inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg y]
  have hd : direction (extrapolate p b a) = y := dir_radial p hy
  refine ⟨radial_mass hp (norm_ne_zero_iff.mp (by rw [hy]; norm_num)), ?_, ?_⟩
  · rw [angular, hd, he]
    rfl
  · change radial p ((2 * inner ℝ (direction b) (direction (extrapolate p b a))) •
        direction b - direction (extrapolate p b a)) = a
    rw [hd, he]
    unfold y
    rw [sub_sub_cancel, radial_dir hp ha]
lemma inverse (hp : 0 < p) (hb : mass p b = 1) (ha : mass p a = 1)
    (hlt : angular b a < π) :
    inner ℝ (direction b) (logAt b a) = 0 ∧ ‖logAt b a‖ = angular b a ∧
    geodesic p b (logAt b a) 1 = a ∧
    geodesic p b (logAt b a) (-1) = extrapolate p b a := by
  let θ := angular b a
  have hθ : 0 ≤ θ := arccos_nonneg _
  have hb' := norm_dir (ne hp hb)
  have ha' := norm_dir (ne hp ha)
  have hcos : cos θ = inner ℝ (direction b) (direction a) :=
    cos_arccos (neg_one_le_real_inner_of_norm_eq_one hb' ha')
      (real_inner_le_one_of_norm_eq_one hb' ha')
  let r := direction a - cos θ • direction b
  have horth : inner ℝ (direction b) r = 0 := by
    unfold r
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hb', hcos]
    ring
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ hlt.le
  have hr : ‖r‖ = sin θ := by
    have hsq : ‖r‖^2 = sin θ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (direction a - cos θ • direction b) r = _
      rw [inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero, real_inner_comm]
      unfold r
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
        ha', ← hcos]
      nlinarith [sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg r]
  have he : logAt b a = (θ / sin θ) • r := rfl
  have hnorm : ‖logAt b a‖ = θ := by
    rw [he, norm_smul, hr, Real.norm_of_nonneg (div_nonneg hθ hs)]
    rcases hθ.eq_or_lt with h | h
    · simp [← h]
    · exact div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi h hlt).ne'
  have hdir : sin θ • direction (logAt b a) = r := by
    rw [direction, hnorm, he, smul_smul, smul_smul]
    rcases hθ.eq_or_lt with h | h
    · have hzero : r = 0 := norm_eq_zero.mp (by rw [hr, ← h, sin_zero])
      simp [hzero]
    · have hspos := sin_pos_of_pos_of_lt_pi h hlt
      rw [show sin θ * θ⁻¹ * (θ / sin θ) = 1 by field_simp, one_smul]
  refine ⟨?_, hnorm, ?_, ?_⟩
  · rw [he, real_inner_smul_right, horth, mul_zero]
  · rw [geodesic, spin, hnorm, mul_one, hdir]
    unfold r
    rw [add_sub_cancel, radial_dir hp ha]
  · rw [geodesic, spin, hnorm, mul_neg_one, cos_neg, sin_neg, neg_smul, hdir,
      extrapolate, ← hcos]
    unfold r
    congr 1
    module

lemma angle_metric (hp : 0 < p) (hb : mass p b = 1) (ha : mass p a = 1) :
    0 ≤ angular b a ∧ angular b a = angular a b ∧
    (angular b a = 0 ↔ b = a) ∧
    ∀ c : Vec n, mass p c = 1 → angular b c ≤ angular b a + angular a c := by
  have hb' := norm_dir (ne hp hb)
  have ha' := norm_dir (ne hp ha)
  refine ⟨arccos_nonneg _, ?_, ?_, ?_⟩
  · rw [angular, angular, real_inner_comm]
  · constructor
    · intro h
      have h1 := le_antisymm (real_inner_le_one_of_norm_eq_one hb' ha') (arccos_eq_zero.mp h)
      have he := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hb' ha').mp h1
      exact (radial_dir hp hb).symm.trans ((congrArg (radial p) he).trans (radial_dir hp ha))
    · rintro rfl
      simp [angular, hb']
  · intro c hc
    have hc' := norm_dir (ne hp hc)
    simpa only [angular, InnerProductGeometry.angle, ha', hb', hc', one_mul, div_one]
      using InnerProductGeometry.angle_le_angle_add_angle (direction b) (direction a) (direction c)

lemma leftInverse (hp : 0 < p) (hb : mass p b = 1)
    (hv : inner ℝ (direction b) v = 0) (hlt : ‖v‖ < π) :
    logAt b (geodesic p b v 1) = v := by
  have h := arc hp hb hv
  have he := h.2.2.2 0 1 (by simpa using hlt.le)
  rw [h.1] at he
  have ha : angular b (geodesic p b v 1) = ‖v‖ := by simpa using he
  have hd : direction (geodesic p b v 1) = spin b v 1 :=
    dir_radial p (norm_spin (ne hp hb) hv _)
  unfold logAt
  dsimp only
  rw [ha, hd, spin, mul_one, add_sub_cancel_left]
  by_cases hz : v = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  have hs := sin_pos_of_pos_of_lt_pi hn hlt
  rw [direction, smul_smul, smul_smul,
    show ‖v‖ / sin ‖v‖ * sin ‖v‖ * ‖v‖⁻¹ = 1 by field_simp, one_smul]

lemma radialDiff (hp : 1 < p) (hx : x ≠ 0) : DifferentiableAt ℝ (radial p) x := by
  have hm : DifferentiableAt ℝ (mass p) x := by
    unfold mass
    apply DifferentiableAt.fun_sum
    intro i _
    exact (hasDerivAt_abs_rpow (x i) hp).differentiableAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  exact (hm.rpow_const (p := -1/p) (Or.inl (mass_pos p hx).ne')).smul differentiableAt_id

lemma regular (hp : 1 < p) (hb : mass p b = 1) (hv : inner ℝ (direction b) v = 0) :
    Differentiable ℝ (geodesic p b v) ∧
      velocity b (deriv (geodesic p b v) 0) = v := by
  have hp' := zero_lt_one.trans hp
  have hg : Differentiable ℝ (geodesic p b v) := by
    intro t
    have h : DifferentiableAt ℝ (spin b v) t := by
      unfold spin
      fun_prop
    exact (radialDiff hp (norm_ne_zero_iff.mp (by
      rw [norm_spin (ne hp' hb) hv t]
      norm_num))).comp t h
  have ha := arc hp' hb hv
  exact ⟨hg, (ambientVelocity (ne hp' hb) _ _ ha.1
    (hg 0).hasDerivAt).2.unique ha.2.2.1⟩

/-- A velocity supplied by any differentiable curve on the sphere yields
a geodesic with precisely that same ambient initial velocity. -/
lemma matchVelocity (hp : 1 < p) (hb : mass p b = 1)
    (f : ℝ → Vec n) (w : Vec n) (h : f 0 = b) (hm : ∀ t, mass p (f t) = 1)
    (hf : HasDerivAt f w 0) :
    HasDerivAt (geodesic p b (velocity b w)) w 0 := by
  have hp' := zero_lt_one.trans hp
  have hb' := ne hp' hb
  have hd := (radialDiff hp (norm_ne_zero_iff.mp
    (show ‖direction b‖ ≠ 0 by rw [norm_dir hb']; norm_num))).hasFDerivAt
  have transfer (g : ℝ → Vec n) (hg : g 0 = b) (hs : ∀ t, mass p (g t) = 1)
      (hv : HasDerivAt (fun t => direction (g t)) (velocity b w) 0) :
      HasDerivAt g (fderiv ℝ (radial p) (direction b) (velocity b w)) 0 := by
    have hr := hd.comp_hasDerivAt_of_eq 0 hv (by rw [hg])
    have he : radial p ∘ (fun t => direction (g t)) = g :=
      funext fun t => radial_dir hp' (hs t)
    rwa [he] at hr
  obtain ⟨ht, hv⟩ := ambientVelocity hb' f w h hf
  obtain ⟨hz, hs, hw, _⟩ := arc hp' hb ht
  have hg := transfer _ hz hs hw
  rwa [(transfer f h hm hv).unique hf] at hg

end PolarSphere
open PolarSphere

theorem OMA.solution : type_of% @OMA.S_mo_90440.main := by
  intro n p h b hb
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one h
  refine ⟨fun _ ha => angle_metric hp hb ha, ambientVelocity (PolarSphere.ne hp hb),
    fun hp' => matchVelocity hp' hb,
    fun _ hv => arc hp hb hv, fun _ hv => ⟨leftInverse hp hb hv, fun h' => regular h' hb hv⟩, ?_⟩
  intro a ha
  obtain ⟨hm, he, hr⟩ := reflected hp hb ha
  exact ⟨hm, he, hr, inverse hp hb ha⟩
