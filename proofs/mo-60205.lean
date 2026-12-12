import OMAStatements.S_mo_60205
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real OMA.S_mo_60205
open scoped ContDiff

namespace OMA.P_mo_60205
noncomputable section

def arc (r k θ : ℝ) := 1 + k * (cosh (r * sin θ) - 1)
def slope (r k θ : ℝ) := k * (sinh (r * sin θ) * (r * cos θ))

theorem first (r k θ : ℝ) : HasDerivAt (arc r k) (slope r k θ) θ := by
  exact (((((hasDerivAt_sin θ).const_mul r).cosh).sub_const 1).const_mul k).const_add 1

theorem pole (r k : ℝ) (hr : 0 < r) : curvature r (arc r k) 0 = -k := by
  have dd : HasDerivAt (slope r k) (k*r^2) 0 := by
    have u := (((hasDerivAt_sin (0:ℝ)).const_mul r).sinh.mul
      ((hasDerivAt_cos (0:ℝ)).const_mul r)).const_mul k
    change HasDerivAt (slope r k) _ (0:ℝ) at u
    simpa [pow_two] using u
  have ds : deriv (arc r k) = slope r k := funext fun x => (first r k x).deriv
  have hg : deriv (gamma r (arc r k)) 0 = -k := by
    unfold gamma
    rw [ds]
    have hd := (((first r k 0).mul dd).neg.div_const (r^2)).deriv
    change deriv (fun θ => -(arc r k θ * slope r k θ) / r^2) 0 = _ at hd
    rw [hd]
    simp [arc, slope]
    field_simp
  unfold curvature
  rw [hg, ds]
  simp [arc, slope]

theorem boundary_adjusted (ε r : ℝ) :
    boundary (adjusted ε) r = arc r (cutoff ε (r^2)) := by
  funext θ
  have h : (r * sin θ)^2 + (r * cos θ)^2 = r^2 := by
    rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]
  simp only [boundary, adjusted, circle, arc, h]

theorem flat_criterion {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) :
    Flat (adjusted ε) r ↔ r ≤ ε := by
  have z : cutoff ε (r^2) = 0 ↔ r ≤ ε := by
    rw [cutoff, smoothTransition.zero_iff_nonpos, div_nonpos_iff]
    have hp : 0 < 3*ε^2 := by positivity
    constructor
    · rintro (⟨_,hn⟩|⟨h,_⟩) <;> nlinarith
    · exact fun h => .inr ⟨by nlinarith, hp.le⟩
  unfold Flat
  rw [boundary_adjusted, ← z]
  constructor
  · intro h
    exact neg_eq_zero.mp ((pole r _ hr).symm.trans (h 0))
  · intro h θ
    rw [h]
    have hc : arc r 0 = fun _ => 1 := by ext; simp [arc]
    have hz : gamma r (arc r 0) = fun _ => 0 := by ext; simp [gamma, hc]
    unfold curvature
    rw [hz, hc]
    simp

theorem bounds {ε : ℝ} (he : 0 < ε) (u : ℝ × ℝ) :
    1 ≤ adjusted ε u ∧ adjusted ε u ≤ original u ∧
    original u ≤ cosh (2*ε) * adjusted ε u ∧
    (u.1^2 + u.2^2 ≤ ε^2 → adjusted ε u = 1) ∧
    ((2*ε)^2 ≤ u.1^2 + u.2^2 → adjusted ε u = original u) := by
  have hp : 0 < 3*ε^2 := by positivity
  have ho (h : (2*ε)^2 ≤ u.1^2 + u.2^2) : adjusted ε u = original u := by
    unfold adjusted cutoff original
    rw [smoothTransition.one_of_one_le ((le_div_iff₀ hp).2 (by nlinarith))]
    ring
  have h0 : 1 ≤ adjusted ε u := by
    unfold adjusted cutoff
    exact le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr (one_le_cosh _)))
  refine ⟨h0, ?_, ?_, ?_, ho⟩
  · unfold adjusted cutoff original
    have h := mul_le_mul_of_nonneg_right
      (smoothTransition.le_one ((u.1^2+u.2^2-ε^2)/(3*ε^2))) (sub_nonneg.mpr (one_le_cosh u.1))
    linarith
  · by_cases h : (2*ε)^2 ≤ u.1^2 + u.2^2
    · rw [ho h]
      exact le_mul_of_one_le_left (cosh_pos _).le (one_le_cosh _)
    · apply le_trans _ (le_mul_of_one_le_right (cosh_pos _).le h0)
      apply cosh_le_cosh.mpr
      rw [abs_of_pos (by positivity : 0 < 2*ε)]
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg u.2]
  · intro h
    unfold adjusted cutoff
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)]
    simp

theorem smooth (ε : ℝ) : ContDiff ℝ ∞ (adjusted ε) := by
  unfold adjusted cutoff
  apply ContDiff.add contDiff_const
  apply ContDiff.mul
  · apply smoothTransition.contDiff.comp
    fun_prop
  · exact contDiff_fst.cosh.sub contDiff_const

theorem estimate {w : Warp} (hw : Continuous w) (r θ : ℝ)
    (x z t : ℝ → ℝ) (hx : ContDiff ℝ 1 x) (hz : ContDiff ℝ 1 z) (ht : ContDiff ℝ 1 t)
    (hx0 : x 0 = 0) (hz0 : z 0 = 0) (hx1 : x 1 = r * sin θ) (hz1 : z 1 = r * cos θ) :
    r ≤ ∫ s in (0:ℝ)..1, √(form w (x s, z s) (deriv x s) (deriv z s) (deriv t s)) := by
  let F (s : ℝ) := sin θ * x s + cos θ * z s
  let G (s : ℝ) := sin θ * deriv x s + cos θ * deriv z s
  have dx := hx.continuous_deriv le_rfl
  have dz := hz.continuous_deriv le_rfl
  have dt := ht.continuous_deriv le_rfl
  have cg : Continuous G := (continuous_const.mul dx).add (continuous_const.mul dz)
  have hd : ∀ s, HasDerivAt F (G s) s := fun s =>
    (((hx.differentiable (by simp) s).hasDerivAt).const_mul (sin θ)).add
      (((hz.differentiable (by simp) s).hasDerivAt).const_mul (cos θ))
  have eval : (∫ s in (0:ℝ)..1, G s) = r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun s _ => hd s)
      (cg.intervalIntegrable _ _)]
    simp only [F, hx0, hz0, hx1, hz1]
    linear_combination r * (sin_sq_add_cos_sq θ)
  rw [← eval]
  apply intervalIntegral.integral_mono_on zero_le_one (cg.intervalIntegrable _ _)
  · apply Continuous.intervalIntegrable
    exact (((dx.pow 2).add (dz.pow 2)).add
      (((hw.comp (hx.continuous.prodMk hz.continuous)).mul dt).pow 2)).sqrt
  · intro s _
    apply Real.le_sqrt_of_sq_le
    unfold form G
    have u := sin_sq_add_cos_sq θ
    calc
      _ ≤ (sin θ * deriv x s + cos θ * deriv z s)^2 +
          (cos θ * deriv x s - sin θ * deriv z s)^2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = deriv x s ^ 2 + deriv z s ^ 2 := by
        linear_combination (deriv x s ^ 2 + deriv z s ^ 2) * u
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)

theorem radial {w : Warp} (hw : Continuous w) (r : ℝ) (hr : 0 < r) (θ t : ℝ) :
    IsLeast (lengths w (circle r θ) t) r := by
  constructor
  · refine ⟨fun s => s*(r*sin θ), fun s => s*(r*cos θ), fun _ => t, ?_, ?_, contDiff_const,
      by simp, by simp, by simp [circle], by simp [circle], rfl, ?_⟩
    · fun_prop
    · fun_prop
    · have q : (r*sin θ)^2 + (r*cos θ)^2 = r^2 := by
        rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]
      simp [form, q, Real.sqrt_sq hr.le]
  · rintro L ⟨x,z,t,hx,hz,ht,hx0,hz0,hx1,hz1,_,rfl⟩
    exact estimate hw r θ x z t hx hz ht hx0 hz0 hx1 hz1

end
end OMA.P_mo_60205

open OMA.P_mo_60205

theorem OMA.solution : type_of% @OMA.S_mo_60205.main := by
  refine ⟨fun _ => radial, ?_, ?_, fun ε he =>
    ⟨smooth ε, bounds he, fun _ hr => flat_criterion he hr⟩⟩
  · intro w r θ v t
    unfold form boundary
    linear_combination r^2 * v^2 * (sin_sq_add_cos_sq θ)
  · intro r hr
    have he : boundary original r = arc r 1 := by
      funext θ
      simp [boundary, original, circle, arc]
    have neg : curvature r (boundary original r) 0 = -1 := by
      rw [he]
      exact pole r 1 hr
    exact ⟨neg, fun h => by linarith [h 0]⟩
