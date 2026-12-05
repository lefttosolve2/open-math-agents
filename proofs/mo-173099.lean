import OMAStatements.S_mo_173099
import Mathlib

/-!
Proof of MathOverflow 173099 as stated: for every `κ > 0` the von Mises law with concentration
`κ` is carried to the one with concentration `1` by a circle bijection.

For `a > 0` let `G_a x = I_0(a)⁻¹ ∫_0^x exp (a cos t) dt`. Its derivative
`I_0(a)⁻¹ exp (a cos x)` is positive, so `G_a` is strictly increasing. By `2π`-periodicity of
the integrand and the definition of `I_0`, `G_a (x + 2π) = G_a x + 2π`. Hence `G_a` is an order
isomorphism of `ℝ` (it hits every `2πn`, then use the intermediate value theorem). Put
`T = G_1⁻¹ ∘ G_κ`. Then `T (x + 2π) = T x + 2π`, so `T` and `T⁻¹` descend to mutually inverse
maps of `ℝ / 2πℤ`. The inverse function theorem in one variable gives
`T' x = I_0(κ)⁻¹ exp (κ cos x) / (I_0(1)⁻¹ exp (cos (T x))) > 0`, which is the required identity.
-/

open OMA.S_mo_173099
open Real

namespace OMA.P173099

/-- The integrand `exp (a cos t)`. -/
noncomputable def g (a t : ℝ) : ℝ := Real.exp (a * Real.cos t)

lemma g_cont (a : ℝ) : Continuous (g a) := by
  unfold g; fun_prop

lemma g_pos (a t : ℝ) : 0 < g a t := Real.exp_pos _

lemma g_per (a : ℝ) : Function.Periodic (g a) (2 * π) := by
  intro t; simp [g, Real.cos_add_two_pi]

lemma I0_eq (a : ℝ) : besselI0 a = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), g a t := rfl

lemma I0_pos (a : ℝ) : 0 < besselI0 a := by
  rw [I0_eq]
  apply mul_pos (by positivity)
  exact intervalIntegral.intervalIntegral_pos_of_pos ((g_cont a).intervalIntegrable _ _)
    (g_pos a) (by positivity)

/-- The (unnormalised by `2π`) distribution function of the von Mises law. -/
noncomputable def G (a x : ℝ) : ℝ := (besselI0 a)⁻¹ * ∫ t in (0 : ℝ)..x, g a t

lemma G_deriv (a x : ℝ) : HasDerivAt (G a) ((besselI0 a)⁻¹ * g a x) x :=
  ((g_cont a).integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul _

lemma G_cont (a : ℝ) : Continuous (G a) :=
  continuous_iff_continuousAt.2 fun x => (G_deriv a x).continuousAt

lemma G_mono (a : ℝ) : StrictMono (G a) :=
  strictMono_of_hasDerivAt_pos (fun x => G_deriv a x)
    (fun x => mul_pos (inv_pos.2 (I0_pos a)) (g_pos a x))

lemma G_zero (a : ℝ) : G a 0 = 0 := by simp [G]

lemma G_per (a x : ℝ) : G a (x + 2 * π) = G a x + 2 * π := by
  have h1 : ∫ t in (0 : ℝ)..(x + 2 * π), g a t =
      (∫ t in (0 : ℝ)..x, g a t) + ∫ t in x..(x + 2 * π), g a t :=
    (intervalIntegral.integral_add_adjacent_intervals ((g_cont a).intervalIntegrable _ _)
      ((g_cont a).intervalIntegrable _ _)).symm
  have h2 : ∫ t in x..(x + 2 * π), g a t = ∫ t in (0 : ℝ)..(0 + 2 * π), g a t :=
    (g_per a).intervalIntegral_add_eq x 0
  have hI : ∫ t in (0 : ℝ)..(2 * π), g a t = 2 * π * besselI0 a := by
    rw [I0_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  unfold G
  rw [h1, h2, zero_add, hI, mul_add]
  congr 1
  rw [mul_comm (2 * π), ← mul_assoc, inv_mul_cancel₀ (I0_pos a).ne', one_mul]

lemma G_int (a : ℝ) (n : ℤ) : G a (n * (2 * π)) = n * (2 * π) := by
  have hp : Function.Periodic (fun x => G a x - x) (2 * π) := fun x => by
    simp only [G_per]; ring
  have := hp.int_mul_eq n
  simp only [G_zero, sub_zero] at this
  linarith

lemma G_surj (a : ℝ) : Function.Surjective (G a) := by
  intro y
  have hπ : 0 < 2 * π := by positivity
  set n := ⌊y / (2 * π)⌋
  have h1 : (n : ℝ) * (2 * π) ≤ y := by
    have := Int.floor_le (y / (2 * π)); rwa [le_div_iff₀ hπ] at this
  have h2 : y ≤ ((n + 1 : ℤ) : ℝ) * (2 * π) := by
    have := Int.lt_floor_add_one (y / (2 * π)); rw [div_lt_iff₀ hπ] at this
    push_cast; linarith
  have hab : (n : ℝ) * (2 * π) ≤ ((n + 1 : ℤ) : ℝ) * (2 * π) := h1.trans h2
  have hy : y ∈ Set.Icc (G a (n * (2 * π))) (G a (((n + 1 : ℤ) : ℝ) * (2 * π))) := by
    rw [G_int, G_int]; exact ⟨h1, h2⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab (G_cont a).continuousOn hy
  exact ⟨x, hx⟩

/-- `G_a` as an order isomorphism of `ℝ`. -/
noncomputable def E (a : ℝ) : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (G a) (G_mono a) (G_surj a)

lemma E_apply (a x : ℝ) : E a x = G a x := rfl

lemma E_symm_per (a z : ℝ) : (E a).symm (z + 2 * π) = (E a).symm z + 2 * π := by
  rw [OrderIso.symm_apply_eq, E_apply, G_per, ← E_apply, OrderIso.apply_symm_apply]

lemma E_symm_deriv (a y : ℝ) :
    HasDerivAt (E a).symm ((besselI0 a)⁻¹ * g a ((E a).symm y))⁻¹ y := by
  refine HasDerivAt.of_local_left_inverse (f := G a) (E a).symm.continuous.continuousAt
    (G_deriv a _) (mul_pos (inv_pos.2 (I0_pos a)) (g_pos a _)).ne' ?_
  exact Filter.Eventually.of_forall fun z => (E a).apply_symm_apply z

/-- A lift commuting with translation by `2π` descends to the circle. -/
lemma lift_exists (σ : ℝ → ℝ) (hσ : ∀ x, σ (x + 2 * π) = σ x + 2 * π) :
    ∃ S : AddCircle (2 * π) → AddCircle (2 * π),
      ∀ x : ℝ, S (x : AddCircle (2 * π)) = ((σ x : ℝ) : AddCircle (2 * π)) := by
  have hp : Function.Periodic (fun x : ℝ => ((σ x : ℝ) : AddCircle (2 * π))) (2 * π) := by
    intro x
    simp only [hσ, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  exact ⟨hp.lift, fun x => hp.lift_coe x⟩

end OMA.P173099

open OMA.P173099 in
theorem OMA.solution : type_of% @OMA.S_mo_173099.main := by
  intro κ hκ
  set τ : ℝ ≃o ℝ := (E κ).trans (E 1).symm with hτ
  have hτx : ∀ x, τ x = (E 1).symm (G κ x) := fun x => rfl
  have hτper : ∀ x, τ (x + 2 * π) = τ x + 2 * π := by
    intro x; rw [hτx, hτx, G_per, E_symm_per]
  have hτsper : ∀ x, τ.symm (x + 2 * π) = τ.symm x + 2 * π := by
    intro x; rw [OrderIso.symm_apply_eq, hτper, OrderIso.apply_symm_apply]
  have hder : ∀ x, HasDerivAt τ
      (((besselI0 1)⁻¹ * g 1 (τ x))⁻¹ * ((besselI0 κ)⁻¹ * g κ x)) x := by
    intro x
    exact (E_symm_deriv 1 (G κ x)).comp x (G_deriv κ x)
  refine ⟨τ, fun x => (hder x).differentiableAt, ?_, fun x => ?_⟩
  · obtain ⟨S, hS⟩ := lift_exists τ hτper
    obtain ⟨S', hS'⟩ := lift_exists τ.symm hτsper
    refine ⟨S, ?_, hS⟩
    rw [Function.bijective_iff_has_inverse]
    refine ⟨S', fun z => ?_, fun z => ?_⟩
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      have h1 := hS x
      have h2 := hS' (τ x)
      simp only [OrderIso.symm_apply_apply] at h2
      exact (congrArg S' h1).trans h2
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      have h1 := hS' x
      have h2 := hS (τ.symm x)
      simp only [OrderIso.apply_symm_apply] at h2
      exact (congrArg S h1).trans h2
  · rw [(hder x).deriv]
    have h1 := I0_pos 1
    have h2 := I0_pos κ
    have hg1 := g_pos 1 (τ x)
    have hgk := g_pos κ x
    rw [abs_of_pos (by positivity)]
    have hg1' : g 1 (τ x) = Real.exp (Real.cos (τ x)) := by simp [g]
    rw [← hg1']
    unfold g at hgk ⊢
    field_simp
