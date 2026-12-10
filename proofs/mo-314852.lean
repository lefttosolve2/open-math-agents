import OMAStatements.S_mo_314852
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/314852
Credit: @Midvoy

For a constant potential equal to one the product density is the fixed beta(2,2)
density. For the nonconstant potential Φ(x) = x, reflection of the forward
flux gives a positive adjoint mode. Its normalized product density is symmetric,
which contradicts the large-deviation bounds on two reflected intervals.
-/

open OMA.S_mo_314852 Set Filter MeasureTheory
open scoped Topology ContDiff

namespace OMA.S_mo_314852

def mobility (x : ℝ) : ℝ := x * (1 - x)

private lemma mobility_deriv (x : ℝ) : HasDerivAt mobility (1 - 2 * x) x := by
  apply ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).congr_deriv
  change 1 * (1 - x) + x * (0 - 1) = 1 - 2 * x
  ring

private lemma mobility_weight : Weight mobility := by
  refine ⟨fun x hx ↦ mul_pos hx.1 (sub_pos.mpr hx.2), by simp [mobility], by simp [mobility],
    ⟨1, by norm_num, ?_⟩, ⟨-1, by norm_num, ?_⟩⟩
  · simpa using (mobility_deriv 0).hasDerivWithinAt (s := closureI)
  · exact ((mobility_deriv 1).congr_deriv (by norm_num : 1 - 2 * (1 : ℝ) = -1)).hasDerivWithinAt

private lemma second_mobility : deriv (deriv mobility) = fun _ ↦ (-2 : ℝ) := by
  rw [show deriv mobility = fun x ↦ 1 - 2*x from funext (fun x ↦ (mobility_deriv x).deriv)]
  funext x
  have h : HasDerivAt (fun z : ℝ ↦ 1 - 2 * z) (-2) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by norm_num)
  exact h.deriv

private lemma beta_mass : (∫ x in domain, 6 * mobility x) = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  have h : (fun x ↦ 6 * mobility x) = fun x : ℝ ↦ 6 * (x - x ^ 2) := by
    funext x; simp [mobility]; ring
  rw [h, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x ^ 2)
      (continuous_id.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _),
      integral_id, integral_pow]
  norm_num

private lemma neutral_pair (κ : ℝ) :
    Eigenpair mobility (fun _ ↦ 1) κ (2 * κ) (fun _ ↦ 1) (fun x ↦ 6 * mobility x) := by
  constructor
  · unfold mobility; fun_prop
  · unfold mobility; fun_prop
  · simp [mobility]
  · simp [mobility]
  · intro x hx; norm_num
  · intro x hx
    simp only [mul_one, deriv_const, mul_zero, sub_zero, second_mobility]
    ring
  · constructor
    · unfold mobility; fun_prop
    · unfold mobility; fun_prop
    · simp [mobility]
    · simp [mobility]
    · intro x hx; exact mul_pos (by norm_num) (mobility_weight.1 x hx)
    · intro x hx
      simp only [deriv_const_mul_field', deriv_const, mul_zero, zero_mul, add_zero,
        second_mobility]
      ring
  · norm_num [domain, Real.volume_Ioo]
  · simpa using beta_mass

private lemma reflect_interior : MapsTo (fun x : ℝ ↦ 1 - x) domain domain :=
  fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma reflect_closed : MapsTo (fun x : ℝ ↦ 1 - x) closureI closureI :=
  fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma reflect_mobility (x : ℝ) : mobility (1 - x) = mobility x := by
  unfold mobility
  ring

/-- Reflection converts the forward flux for Φ(x) = x into an adjoint mode. -/
private lemma reflected_adjoint {κ eig : ℝ} {u v : ℝ → ℝ}
    (p : Eigenpair mobility id κ eig u v) :
    AdjointMode mobility id κ eig (fun x ↦ mobility (1-x) * u (1-x)) := by
  let f := fun x ↦ mobility x * u x
  have d : deriv (fun x ↦ f (1-x)) = fun x ↦ -deriv f (1-x) :=
    funext (fun x ↦ deriv_comp_const_sub _ _ _)
  constructor
  · exact p.fluxContinuous.comp (by fun_prop) reflect_closed
  · exact p.fluxSmooth.comp (by fun_prop) reflect_interior
  · simpa using p.fluxRight
  · simpa using p.fluxLeft
  · intro x hx
    have hr := reflect_interior hx
    exact mul_pos (mobility_weight.1 _ hr) (p.positive _ hr)
  · intro x hx
    have eqn := p.forward (1-x) (reflect_interior hx)
    simp only [deriv_id, mul_one] at eqn
    change -κ * mobility x * deriv (deriv (fun z ↦ f (1-z))) x +
      mobility x * deriv id x * deriv (fun z ↦ f (1-z)) x = eig * f (1-x)
    rw [d]
    simp only [deriv.fun_neg, deriv_comp_const_sub, neg_neg, deriv_id, mul_one]
    change -κ * mobility x * deriv (deriv f) (1-x) +
      mobility x * -deriv f (1-x) = eig * (mobility (1-x) * u (1-x))
    rw [reflect_mobility]
    change -κ * deriv (deriv f) (1-x) - deriv f (1-x) = eig * u (1-x) at eqn
    linear_combination mobility x * eqn

private lemma normalize_adjoint {θ Φ u v : ℝ → ℝ} {κ eig : ℝ}
    (p : Eigenpair θ Φ κ eig u v) {w : ℝ → ℝ} (hw : AdjointMode θ Φ κ eig w) :
    ∃ c > 0, Eigenpair θ Φ κ eig u (fun x ↦ c * w x) := by
  let Z := ∫ x in domain, u x * w x
  have hu : IntegrableOn u domain := by
    by_contra h
    have := p.unitForward
    rw [integral_undef h] at this
    norm_num at this
  have hp := fun x (hx : x ∈ domain) ↦ mul_pos (p.positive x hx) (hw.positive x hx)
  have hZ : 0 < Z := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ (hu.mul_continuousOn_of_subset
      hw.continuous measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self)).2
    · have hs : domain ⊆ Function.support (fun x ↦ u x * w x) := fun x hx ↦ (hp x hx).ne'
      rw [inter_eq_right.mpr hs, Real.volume_Ioo]
      norm_num
    · exact (ae_restrict_mem measurableSet_Ioo).mono (fun x hx ↦ (hp x hx).le)
  refine ⟨Z⁻¹, inv_pos.mpr hZ, { p with adjoint := ?_, unitProduct := ?_ }⟩
  · constructor
    · exact continuousOn_const.mul hw.continuous
    · exact contDiffOn_const.mul hw.smooth
    · simp [hw.left]
    · simp [hw.right]
    · intro x hx; exact mul_pos (inv_pos.mpr hZ) (hw.positive x hx)
    · intro x hx
      simp only [deriv_const_mul_field']
      linear_combination Z⁻¹ * hw.equation x hx
  · simp_rw [show ∀ x, u x * (Z⁻¹ * w x) = Z⁻¹ * (u x * w x) by intro x; ring]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZ.ne'

private lemma symmetric_not_id_rate {ρ : ℝ → ℝ → ℝ}
    (hs : ∀ κ > 0, ∀ x, ρ κ x = ρ κ (1-x)) : ¬ HasRate ρ id := by
  intro rate
  let G := Ioo (1/8 : ℝ) (3/8)
  let F := Icc (5/8 : ℝ) (7/8)
  have hG : G ⊆ domain := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hF : F ⊆ domain := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have lo := rate.1 G isOpen_Ioo (1/4) (by norm_num [G, domain]) (1/16) (by norm_num)
  have hi := rate.2 F isClosed_Icc (5/8) (fun _ hx ↦ hx.2.1) (1/16) (by norm_num)
  have posK : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ := self_mem_nhdsWithin
  obtain ⟨κ, hκ, hlo, hhi⟩ := (posK.and (lo.and hi)).exists
  have equalMass : mass ρ κ G = mass ρ κ F := by
    rw [mass, mass, inter_eq_right.mpr hG, inter_eq_right.mpr hF]
    unfold G F
    rw [← integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_of_le (by norm_num)]
    calc
      _ = ∫ x in (1/8 : ℝ)..(3/8), ρ κ (1-x) :=
        intervalIntegral.integral_congr (fun x _ ↦ hs κ hκ x)
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left]; norm_num
  rw [equalMass] at hlo
  have strict : Real.exp (-((5:ℝ)/8-1/16)/κ) < Real.exp (-(id (1/4 : ℝ)+1/16)/κ) := by
    apply Real.exp_lt_exp.mpr
    exact div_lt_div_of_pos_right (by norm_num) hκ
  exact (not_lt_of_ge (hlo.trans hhi)) strict

/-- Even with min Φ = 0 on [0,1], the proposed rate fails for Φ(x) = x.
Given the existence of the positive modes in the question, construct the
normalized adjoint explicitly from the forward flux at the reflected point. -/
theorem linearPotential_counterexample {eig : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (p : ∀ κ > 0, Eigenpair mobility id κ (eig κ) (u κ) (v κ)) :
    ∃ w : ℝ → ℝ → ℝ, (∀ κ > 0, Eigenpair mobility id κ (eig κ) (u κ) (w κ)) ∧
      ¬ HasRate (fun κ x ↦ u κ x * w κ x) id := by
  classical
  have ex (κ : ℝ) : ∃ c : ℝ, 0 < κ → Eigenpair mobility id κ (eig κ) (u κ)
      (fun x ↦ c * (mobility (1-x) * u κ (1-x))) := by
    by_cases hκ : 0 < κ
    · obtain ⟨c, _, hc⟩ := normalize_adjoint (p κ hκ) (reflected_adjoint (p κ hκ))
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ (hκ h).elim⟩
  choose c hc using ex
  refine ⟨fun κ x ↦ c κ * (mobility (1-x) * u κ (1-x)), hc, symmetric_not_id_rate ?_⟩
  intro κ _ x
  simp only [sub_sub_cancel, reflect_mobility]
  ring

end OMA.S_mo_314852

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314852.main) := by
  intro allRates
  have rate := allRates mobility (fun _ ↦ 1) mobility_weight (by fun_prop)
    (fun κ ↦ 2 * κ) (fun _ _ ↦ 1) (fun _ x ↦ 6 * mobility x) (fun κ _ ↦ neutral_pair κ)
  have bound := rate.2 univ isClosed_univ 1 (fun _ _ ↦ le_rfl) (1/2) (by norm_num)
  obtain ⟨κ, hk, hkpos⟩ := (bound.and self_mem_nhdsWithin).exists
  simp only [mass, inter_univ, one_mul, beta_mass] at hk
  have hp : 0 < κ := hkpos
  exact (not_lt_of_ge hk) (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hp))
