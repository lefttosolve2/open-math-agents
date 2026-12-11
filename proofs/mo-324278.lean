import OMAStatements.S_mo_324278
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace OMA.Mo324278Helpers

open OMA.S_mo_324278 MeasureTheory

private theorem deriv_eq {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x) :
    deriv f = d :=
  funext fun x => (hf x).deriv

private theorem weight_deriv (h x : ℝ) :
    HasDerivAt (slWeight h) (-h * Real.sin x * slWeight h x) x := by
  convert ((Real.hasDerivAt_cos x).const_mul h).exp using 1 <;> unfold slWeight <;> ring

private theorem weight_cont (h : ℝ) : Continuous (slWeight h) :=
  Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)

private theorem energy (h : ℝ) (f f' f'' g g' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hf'' : Continuous f'') (hg' : Continuous g')
    (hneg : f' (-Real.pi) = 0) (hpos : f' Real.pi = 0) :
    (∫ x in (-Real.pi)..Real.pi, slOp h f x * g x * slWeight h x) =
      ∫ x in (-Real.pi)..Real.pi, f' x * g' x * slWeight h x := by
  have hdf : ∀ x, slOp h f x = -f'' x + h * Real.sin x * f' x := by
    intro x
    unfold slOp
    rw [deriv_eq hf, deriv_eq hf']
  have hc' : Continuous f' := continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hsl : Continuous (slOp h f) := by
    simp only [show slOp h f = _ from funext hdf]
    exact hf''.neg.add ((continuous_const.mul Real.continuous_sin).mul hc')
  have i₁ : IntervalIntegrable (fun x => f' x * g' x * slWeight h x) volume
      (-Real.pi) Real.pi :=
    ((hc'.mul hg').mul (weight_cont h)).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun x => slOp h f x * g x * slWeight h x) volume
      (-Real.pi) Real.pi :=
    ((hsl.mul hcg).mul (weight_cont h)).intervalIntegrable _ _
  have hd x : HasDerivAt (fun t => f' t * g t * slWeight h t)
      (f' x * g' x * slWeight h x - slOp h f x * g x * slWeight h x) x := by
    rw [hdf]
    convert ((hf' x).mul (hg x)).mul (weight_deriv h x) using 1 <;>
      first | rfl | (simp only [Pi.mul_apply]; ring)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (i₁.sub i₂)
  rw [intervalIntegral.integral_sub i₁ i₂] at hi
  simp only [hpos, hneg, zero_mul, sub_self] at hi
  linarith

private theorem intertwine (h : ℝ) (f f' f'' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (x : ℝ) :
    schrodingerOp h (liouvilleMap h f) x =
      Real.exp ((h / 2) * Real.cos x) * slOp h f x := by
  let E := slWeight (h / 2)
  let d : ℝ → ℝ := fun t => E t * (f' t - (h / 2) * Real.sin t * f t)
  have he t : HasDerivAt E (-(h / 2) * Real.sin t * E t) t :=
    weight_deriv (h / 2) t
  have hd t : HasDerivAt (liouvilleMap h f) (d t) t := by
    change HasDerivAt (fun s => E s * f s) (d t) t
    convert (he t).mul (hf t) using 1 <;> first | rfl | (dsimp [d]; ring)
  have hs : HasDerivAt (fun t => (h / 2) * Real.sin t) ((h / 2) * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul (h / 2)
  have hdd : deriv d x =
      -(h / 2) * Real.sin x * E x * (f' x - (h / 2) * Real.sin x * f x) +
        E x * (f'' x - ((h / 2) * Real.cos x * f x + (h / 2) * Real.sin x * f' x)) :=
    ((he x).mul ((hf' x).sub (hs.mul (hf x)))).deriv
  unfold schrodingerOp slOp
  rw [deriv_eq hd, hdd, deriv_eq hf, deriv_eq hf']
  change _ = E x * _
  rw [show liouvilleMap h f x = E x * f x from rfl]
  ring

private theorem isometry (h : ℝ) (f : ℝ → ℝ) :
    (∫ x in (-Real.pi)..Real.pi, (liouvilleMap h f x) ^ 2) =
      ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold liouvilleMap slWeight
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  rw [show h / 2 * Real.cos x + h / 2 * Real.cos x = h * Real.cos x by ring, mul_comm]

private theorem rescale (h : ℝ) (g g' g'' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (y : ℝ) :
    4 * schrodingerOp h g (2 * y) - (h ^ 2 / 2) * g (2 * y) =
      whittakerHillOp h (fun t => g (2 * t)) y := by
  have ht t : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hd t : HasDerivAt (fun s => g (2 * s)) (2 * g' (2 * t)) t := by
    simpa [Function.comp_def, mul_comm] using (hg (2 * t)).comp t (ht t)
  have hdd : deriv (fun s => 2 * g' (2 * s)) y = 4 * g'' (2 * y) := by
    convert (((hg' (2 * y)).comp y (ht y)).const_mul 2).deriv using 1 <;>
      first | rfl | ring
  unfold schrodingerOp whittakerHillOp
  rw [deriv_eq hd, hdd, deriv_eq hg, deriv_eq hg']
  have hc : Real.cos (4 * y) = 1 - 2 * Real.sin (2 * y) ^ 2 := by
    rw [show (4 : ℝ) * y = 2 * (2 * y) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (2 * y)]
  rw [hc]
  ring

private theorem sl_ground (h x : ℝ) : slOp h (fun _ => 1) x = 0 := by
  simp [slOp, deriv_const]

private theorem sch_ground (h x : ℝ) :
    schrodingerOp h (slWeight (h / 2)) x = 0 := by
  have hc : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t :=
    fun t => hasDerivAt_const t 1
  have hz : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t :=
    fun t => hasDerivAt_const t 0
  have he : liouvilleMap h (fun _ => 1) = slWeight (h / 2) := by
    funext t
    simp [liouvilleMap, slWeight]
  simpa only [he, sl_ground, mul_zero] using
    intertwine h (fun _ => 1) (fun _ => 0) (fun _ => 0) hc hz x

private theorem wh_ground (h y : ℝ) :
    whittakerHillOp h (fun t => Real.exp ((h / 2) * Real.cos (2 * t))) y =
      -(h ^ 2 / 2) * Real.exp ((h / 2) * Real.cos (2 * y)) := by
  have hd t := ((Real.hasDerivAt_sin t).const_mul (-(h / 2))).mul
    (weight_deriv (h / 2) t)
  have he := rescale h (slWeight (h / 2)) _ _ (weight_deriv (h / 2)) hd y
  rw [sch_ground, mul_zero, zero_sub, ← neg_mul] at he
  exact he.symm

private theorem weight_bounds (h x : ℝ) :
    Real.exp (-|h|) ≤ slWeight h x ∧ slWeight h x ≤ Real.exp |h| := by
  have habs : |h * Real.cos x| ≤ |h| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg h)
  exact ⟨Real.exp_le_exp.mpr ((neg_le_neg habs).trans (neg_abs_le _)),
    Real.exp_le_exp.mpr ((le_abs_self _).trans habs)⟩

private theorem moments (h : ℝ) :
    0 < (∫ x in (-Real.pi)..Real.pi, slWeight h x) ∧
      (∫ x in (-Real.pi)..Real.pi, Real.cos x * slWeight h x) =
        h * (∫ x in (-Real.pi)..Real.pi, Real.sin x ^ 2 * slWeight h x) := by
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  constructor
  · have hm := intervalIntegral.integral_mono_on hab
      (continuous_const.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
      ((weight_cont h).intervalIntegrable _ _)
      (fun x _ => (weight_bounds h x).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact (mul_pos (by linarith [Real.pi_pos]) (Real.exp_pos _)).trans_le hm
  · have hd x : HasDerivAt (fun t => Real.sin t * slWeight h t)
        (Real.cos x * slWeight h x - h * (Real.sin x ^ 2 * slWeight h x)) x := by
      convert (Real.hasDerivAt_sin x).mul (weight_deriv h x) using 1 <;>
        first | rfl | ring
    have hc : IntervalIntegrable (fun x => Real.cos x * slWeight h x) volume
        (-Real.pi) Real.pi :=
      (Real.continuous_cos.mul (weight_cont h)).intervalIntegrable _ _
    have hs : IntervalIntegrable (fun x => h * (Real.sin x ^ 2 * slWeight h x)) volume
        (-Real.pi) Real.pi :=
      (continuous_const.mul ((Real.continuous_sin.pow 2).mul (weight_cont h))).intervalIntegrable _ _
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hc.sub hs)
    rw [intervalIntegral.integral_sub hc hs, intervalIntegral.integral_const_mul] at hi
    simp only [Real.sin_neg, Real.sin_pi, neg_zero, zero_mul, sub_self] at hi
    exact sub_eq_zero.mp hi

private theorem square_shift {a b : ℝ} {f w : ℝ → ℝ}
    (hf : Continuous f) (hw : Continuous w) (c : ℝ) :
    (∫ x in a..b, (f x - c) ^ 2 * w x) =
      (∫ x in a..b, f x ^ 2 * w x) -
        (2 * c) * (∫ x in a..b, f x * w x) + c ^ 2 * (∫ x in a..b, w x) := by
  have i₁ : IntervalIntegrable (fun x => f x ^ 2 * w x) volume a b :=
    ((hf.pow 2).mul hw).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun x => (2 * c) * (f x * w x)) volume a b :=
    (continuous_const.mul (hf.mul hw)).intervalIntegrable _ _
  have i₃ : IntervalIntegrable (fun x => c ^ 2 * w x) volume a b :=
    (continuous_const.mul hw).intervalIntegrable _ _
  calc
    _ = ∫ x in a..b, f x ^ 2 * w x - (2 * c) * (f x * w x) + c ^ 2 * w x :=
      intervalIntegral.integral_congr fun x _ => by ring
    _ = _ := by
      rw [intervalIntegral.integral_add (i₁.sub i₂) i₃, intervalIntegral.integral_sub i₁ i₂,
        intervalIntegral.integral_const_mul (2 * c), intervalIntegral.integral_const_mul (c ^ 2)]

private theorem secant_sq {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : Continuous d) {a b : ℝ} (hab : a ≤ b) :
    (f b - f a) ^ 2 ≤ (b - a) * (∫ x in a..b, d x ^ 2) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hl : 0 < b - a := sub_pos.mpr hab
  let c := (f b - f a) / (b - a)
  have he := square_shift (a := a) (b := b) hd (continuous_const (y := (1 : ℝ))) c
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at he
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (hd.intervalIntegrable a b)] at he
  have hc : (2 * c) * (f b - f a) - c ^ 2 * (b - a) = (f b - f a) ^ 2 / (b - a) := by
    dsimp [c]
    field_simp
    ring
  have hn : 0 ≤ ∫ x in a..b, (d x - c) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab.le fun x => sq_nonneg _
  rw [mul_comm (b - a)]
  apply (div_le_iff₀ hl).mp
  rw [← hc]
  linarith

private theorem anchored_sq {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : Continuous d) :
    (∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2) ≤
      Real.pi ^ 2 * (∫ x in (-Real.pi)..Real.pi, d x ^ 2) := by
  have hpi := Real.pi_pos
  have hab : -Real.pi ≤ Real.pi := by linarith
  have h₀ : -Real.pi ≤ 0 := by linarith
  let E := ∫ x in (-Real.pi)..Real.pi, d x ^ 2
  have hE : IntervalIntegrable (fun x => d x ^ 2) volume (-Real.pi) Real.pi :=
    (hd.pow 2).intervalIntegrable _ _
  have hb x (hx : x ∈ Set.Icc (-Real.pi) Real.pi) : (f x - f 0) ^ 2 ≤ |x| * E := by
    rcases le_total x 0 with hx₀ | hx₀
    · have h := secant_sq hf hd hx₀
      rw [abs_of_nonpos hx₀]
      calc
        (f x - f 0) ^ 2 = (f 0 - f x) ^ 2 := by ring
        _ ≤ (-x) * (∫ t in x..0, d t ^ 2) := by simpa only [zero_sub] using h
        _ ≤ (-x) * E := mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_interval hx.1 hx₀ hpi.le
            (Filter.Eventually.of_forall fun t => sq_nonneg (d t)) hE) (neg_nonneg.mpr hx₀)
    · rw [abs_of_nonneg hx₀]
      calc
        (f x - f 0) ^ 2 ≤ x * (∫ t in 0..x, d t ^ 2) := by
          simpa only [sub_zero] using secant_sq hf hd hx₀
        _ ≤ x * E := mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_interval h₀ hx₀ hx.2
            (Filter.Eventually.of_forall fun t => sq_nonneg (d t)) hE) hx₀
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have habs : Continuous (fun x : ℝ => |x|) := continuous_id.abs
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab
    (f := fun x => (f x - f 0) ^ 2) (g := fun x => |x| * E)
    (((hc.sub continuous_const).pow 2).intervalIntegrable _ _)
    ((habs.mul continuous_const).intervalIntegrable _ _) hb
  have ha : (∫ x in (-Real.pi)..Real.pi, |x|) = Real.pi ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (habs.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (habs.intervalIntegrable (μ := volume) 0 Real.pi)]
    have hl : (∫ x in (-Real.pi)..0, |x|) = ∫ x in (-Real.pi)..0, -x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le h₀] at hx
      exact abs_of_nonpos hx.2
    have hr : (∫ x in (0 : ℝ)..Real.pi, |x|) = ∫ x in (0 : ℝ)..Real.pi, x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hpi.le] at hx
      exact abs_of_nonneg hx.1
    rw [hl, hr, intervalIntegral.integral_neg (f := fun x : ℝ => x)]
    simp only [integral_id]
    ring
  rw [intervalIntegral.integral_mul_const, ha] at hm
  exact hm

private theorem weighted_gap (h : ℝ) (hh : 0 ≤ h) {f d : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : Continuous d)
    (hm : (∫ x in (-Real.pi)..Real.pi, f x * slWeight h x) = 0) :
    (Real.exp (-2 * h) / Real.pi ^ 2) *
      (∫ x in (-Real.pi)..Real.pi, f x ^ 2 * slWeight h x) ≤
        ∫ x in (-Real.pi)..Real.pi, d x ^ 2 * slWeight h x := by
  let W := ∫ x in (-Real.pi)..Real.pi, f x ^ 2 * slWeight h x
  let E := ∫ x in (-Real.pi)..Real.pi, d x ^ 2 * slWeight h x
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hw := weight_cont h
  have hshift : W ≤ ∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2 * slWeight h x := by
    rw [square_shift hc hw, hm, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (moments h).1.le)
  have hs : Continuous (fun x => (f x - f 0) ^ 2) := (hc.sub continuous_const).pow 2
  have hu : (∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2 * slWeight h x) ≤
      Real.exp h * (∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab ((hs.mul hw).intervalIntegrable _ _)
      ((continuous_const.mul hs).intervalIntegrable _ _)
    intro x _
    change (f x - f 0) ^ 2 * slWeight h x ≤ Real.exp h * (f x - f 0) ^ 2
    rw [mul_comm (Real.exp h)]
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_of_nonneg hh] using (weight_bounds h x).2)
      (sq_nonneg _)
  have hl : (∫ x in (-Real.pi)..Real.pi, d x ^ 2) ≤ Real.exp h * E := by
    dsimp only [E]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab ((hd.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul ((hd.pow 2).mul hw)).intervalIntegrable _ _)
    intro x _
    have hb : 1 ≤ Real.exp h * slWeight h x := by
      calc
        1 = Real.exp h * Real.exp (-h) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by simpa only [abs_of_nonneg hh] using (weight_bounds h x).1) (Real.exp_pos _).le
    calc
      d x ^ 2 = d x ^ 2 * 1 := (mul_one _).symm
      _ ≤ d x ^ 2 * (Real.exp h * slWeight h x) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = _ := by
        change _ = Real.exp h * (d x ^ 2 * slWeight h x)
        ring
  have hW : W ≤ Real.exp h * (Real.pi ^ 2 * (Real.exp h * E)) :=
    (hshift.trans hu).trans (mul_le_mul_of_nonneg_left
      ((anchored_sq hf hd).trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _))) (Real.exp_pos _).le)
  change Real.exp (-2 * h) / Real.pi ^ 2 * W ≤ E
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  have hexp : Real.exp (-2 * h) * Real.exp h * Real.exp h = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show -2 * h + h + h = 0 by ring, Real.exp_zero]
  calc
    _ ≤ Real.exp (-2 * h) * (Real.exp h * (Real.pi ^ 2 * (Real.exp h * E))) :=
      mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le
    _ = (Real.exp (-2 * h) * Real.exp h * Real.exp h) * (E * Real.pi ^ 2) := by ring
    _ = _ := by rw [hexp, one_mul]

end OMA.Mo324278Helpers

open OMA.Mo324278Helpers OMA.S_mo_324278 in
theorem OMA.solution : type_of% @OMA.S_mo_324278.main := by
  intro h
  refine ⟨energy h, ?_, rescale h, ⟨sl_ground h, sch_ground h, wh_ground h⟩, ?_, moments h⟩
  · intro f f' f'' hf hf'
    exact ⟨intertwine h f f' f'' hf hf', fun _ => isometry h f⟩
  · intro hh
    refine ⟨div_pos (Real.exp_pos _) (sq_pos_of_pos Real.pi_pos), ?_⟩
    intro f f' f'' hf hf' hc hneg hpos hm
    have hd : Continuous f' := continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt
    have hgap : (Real.exp (-2 * h) / Real.pi ^ 2) *
        (∫ x in (-Real.pi)..Real.pi, f x ^ 2 * slWeight h x) ≤
          ∫ x in (-Real.pi)..Real.pi, slOp h f x * f x * slWeight h x := by
      calc
        _ ≤ ∫ x in (-Real.pi)..Real.pi, f' x ^ 2 * slWeight h x :=
          weighted_gap h hh hf hd hm
        _ = _ := by
          simpa only [pow_two] using (energy h f f' f'' f f' hf hf' hf hc hd hneg hpos).symm
    refine ⟨hgap, ?_⟩
    intro lam hlam hnorm
    have he : (∫ x in (-Real.pi)..Real.pi, slOp h f x * f x * slWeight h x) =
        lam * (∫ x in (-Real.pi)..Real.pi, f x ^ 2 * slWeight h x) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      change slOp h f x * f x * slWeight h x = lam * (f x ^ 2 * slWeight h x)
      rw [hlam]
      ring
    rw [he] at hgap
    exact le_of_mul_le_mul_right hgap hnorm
