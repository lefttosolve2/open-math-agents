import OMAStatements.S_mo_173099
import Mathlib

namespace OMA.MO173099

open Real

/-- The unnormalised distribution function `y ↦ ∫_0^y exp (a cos t) dt`. -/
noncomputable def E (a y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, Real.exp (a * Real.cos t)

lemma cont (a : ℝ) : Continuous fun t : ℝ => Real.exp (a * Real.cos t) := by fun_prop

lemma E_hasDerivAt (a y : ℝ) : HasDerivAt (E a) (Real.exp (a * Real.cos y)) y :=
  intervalIntegral.integral_hasDerivAt_right ((cont a).intervalIntegrable _ _)
    ((cont a).stronglyMeasurableAtFilter _ _) (cont a).continuousAt

lemma E_zero (a : ℝ) : E a 0 = 0 := by simp [E]

lemma E_strictMono (a : ℝ) : StrictMono (E a) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(E_hasDerivAt a y).deriv]
  exact Real.exp_pos _

lemma lower (a t : ℝ) : Real.exp (-|a|) ≤ Real.exp (a * Real.cos t) := by
  apply Real.exp_le_exp.mpr
  have h1 : |a * Real.cos t| ≤ |a| := by
    rw [abs_mul]
    calc |a| * |Real.cos t| ≤ |a| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg a)
      _ = |a| := mul_one _
  linarith [neg_abs_le (a * Real.cos t)]

lemma E_sub_hasDerivAt (a y : ℝ) :
    HasDerivAt (fun y => E a y - Real.exp (-|a|) * y)
      (Real.exp (a * Real.cos y) - Real.exp (-|a|) * 1) y :=
  (E_hasDerivAt a y).sub ((hasDerivAt_id y).const_mul _)

lemma E_sub_mono (a : ℝ) : Monotone fun y => E a y - Real.exp (-|a|) * y := by
  apply monotone_of_deriv_nonneg
  · intro y
    exact (E_sub_hasDerivAt a y).differentiableAt
  · intro y
    rw [(E_sub_hasDerivAt a y).deriv]
    linarith [lower a y]

lemma E_continuous (a : ℝ) : Continuous (E a) :=
  continuous_iff_continuousAt.mpr fun y => (E_hasDerivAt a y).continuousAt

lemma E_surj (a : ℝ) : Function.Surjective (E a) := by
  have hm := E_sub_mono a
  have hpos : 0 < Real.exp (-|a|) := Real.exp_pos _
  apply (E_continuous a).surjective
  · apply Filter.tendsto_atTop_mono' Filter.atTop (f₁ := fun y => Real.exp (-|a|) * y)
    · filter_upwards [Filter.eventually_ge_atTop 0] with y hy
      have := hm hy
      simp only [E_zero, mul_zero, sub_zero] at this
      linarith
    · exact Filter.Tendsto.const_mul_atTop hpos Filter.tendsto_id
  · refine Filter.tendsto_atBot_mono' Filter.atBot
      (?_ : E a ≤ᶠ[Filter.atBot] fun y => Real.exp (-|a|) * y) ?_
    · filter_upwards [Filter.eventually_le_atBot 0] with y hy
      have := hm hy
      simp only [E_zero, mul_zero, sub_zero] at this
      linarith
    · exact Filter.Tendsto.const_mul_atBot hpos Filter.tendsto_id

lemma E_add (a y : ℝ) : E a (y + 2 * π) = E a y + E a (2 * π) := by
  have hper : Function.Periodic (fun t : ℝ => Real.exp (a * Real.cos t)) (2 * π) := by
    intro t
    simp [Real.cos_add_two_pi]
  have h1 := hper.intervalIntegral_add_eq y 0
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := 0) (b := y) (c := y + 2 * π) ((cont a).intervalIntegrable _ _)
    ((cont a).intervalIntegrable _ _)
  unfold E
  rw [← h2, h1, zero_add]

lemma E_two_pi_pos (a : ℝ) : 0 < E a (2 * π) := by
  have := E_strictMono a Real.two_pi_pos
  rwa [E_zero] at this

/-- The distribution function for `κ = 1` as an order isomorphism of the line. -/
noncomputable def Gi : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (E 1) (E_strictMono 1) (E_surj 1)

lemma Gi_apply (y : ℝ) : Gi y = E 1 y := rfl

/-- The ratio of the normalising constants. -/
noncomputable def cst (κ : ℝ) : ℝ := E 1 (2 * π) / E κ (2 * π)

lemma cst_pos (κ : ℝ) : 0 < cst κ := div_pos (E_two_pi_pos 1) (E_two_pi_pos κ)

/-- The transformation: the quantile function of the `κ = 1` law after the `κ` distribution
function. -/
noncomputable def T (κ x : ℝ) : ℝ := Gi.symm (cst κ * E κ x)

lemma E_T (κ x : ℝ) : E 1 (T κ x) = cst κ * E κ x := Gi.apply_symm_apply _

lemma T_hasDerivAt (κ x : ℝ) :
    HasDerivAt (T κ) ((Real.exp (1 * Real.cos (T κ x)))⁻¹ * (cst κ * Real.exp (κ * Real.cos x)))
      x := by
  have hsymm : HasDerivAt (Gi.symm : ℝ → ℝ) (Real.exp (1 * Real.cos (T κ x)))⁻¹
      (cst κ * E κ x) :=
    HasDerivAt.of_local_left_inverse Gi.symm.continuous.continuousAt (E_hasDerivAt 1 _)
      (Real.exp_ne_zero _) (Filter.Eventually.of_forall fun y => Gi.apply_symm_apply y)
  have hin : HasDerivAt (fun x => cst κ * E κ x) (cst κ * Real.exp (κ * Real.cos x)) x :=
    (E_hasDerivAt κ x).const_mul _
  exact HasDerivAt.comp x hsymm hin

lemma T_add (κ x : ℝ) : T κ (x + 2 * π) = T κ x + 2 * π := by
  apply (E_strictMono 1).injective
  have hne : E κ (2 * π) ≠ 0 := (E_two_pi_pos κ).ne'
  rw [E_T, E_add, E_add, E_T, mul_add]
  congr 1
  unfold cst
  field_simp

lemma T_add_int (κ x : ℝ) (k : ℤ) : T κ (x + k * (2 * π)) = T κ x + k * (2 * π) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := T_add κ (x + (n : ℤ) * (2 * π))
    rw [ih] at h
    have e1 : x + ((n : ℤ) + 1 : ℤ) * (2 * π) = x + (n : ℤ) * (2 * π) + 2 * π := by
      push_cast; ring
    rw [e1, h]
    push_cast; ring
  | pred n ih =>
    have h := T_add κ (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
    have e1 : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) := by
      push_cast; ring
    rw [e1, ih] at h
    have : T κ (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) = T κ x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) - 2 * π := by
      linarith
    rw [this]
    push_cast; ring

lemma T_injective (κ : ℝ) : Function.Injective (T κ) := by
  intro x y h
  have h2 : cst κ * E κ x = cst κ * E κ y := by rw [← E_T, ← E_T, h]
  exact (E_strictMono κ).injective (mul_left_cancel₀ (cst_pos κ).ne' h2)

lemma T_surjective (κ : ℝ) : Function.Surjective (T κ) := by
  intro y
  obtain ⟨x, hx⟩ := E_surj κ (E 1 y / cst κ)
  refine ⟨x, ?_⟩
  apply (E_strictMono 1).injective
  rw [E_T, hx]
  field_simp [(cst_pos κ).ne']

lemma coe_eq_iff (x y : ℝ) :
    (x : AddCircle (2 * π)) = (y : AddCircle (2 * π)) ↔ ∃ k : ℤ, x = y + k * (2 * π) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul] at hn
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul]
    linarith

end OMA.MO173099

open OMA.MO173099 in
theorem OMA.solution : type_of% @OMA.S_mo_173099.main := by
  intro κ _
  have hsurj : Function.Surjective (fun x : ℝ => (x : AddCircle (2 * Real.pi))) :=
    QuotientAddGroup.mk_surjective
  have hS : ∀ x : ℝ, ((T κ (Function.surjInv hsurj (x : AddCircle (2 * Real.pi))) : ℝ) :
      AddCircle (2 * Real.pi)) = ((T κ x : ℝ) : AddCircle (2 * Real.pi)) := by
    intro x
    have h1 : ((Function.surjInv hsurj (x : AddCircle (2 * Real.pi)) : ℝ) :
        AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) :=
      Function.surjInv_eq hsurj _
    obtain ⟨k, hk⟩ := (coe_eq_iff _ _).mp h1
    rw [hk, T_add_int]
    exact (coe_eq_iff _ _).mpr ⟨k, rfl⟩
  refine ⟨T κ, fun x => (T_hasDerivAt κ x).differentiableAt,
    ⟨fun q => ((T κ (Function.surjInv hsurj q) : ℝ) : AddCircle (2 * Real.pi)), ⟨?_, ?_⟩, hS⟩, ?_⟩
  · intro a b hab
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    simp only at hab
    rw [hS x, hS y] at hab
    obtain ⟨k, hk⟩ := (coe_eq_iff _ _).mp hab
    rw [← T_add_int] at hk
    have := T_injective κ hk
    exact (coe_eq_iff _ _).mpr ⟨k, this⟩
  · intro b
    obtain ⟨y, rfl⟩ := hsurj b
    obtain ⟨x, rfl⟩ := T_surjective κ y
    exact ⟨(x : AddCircle (2 * Real.pi)), hS x⟩
  · intro x
    rw [(T_hasDerivAt κ x).deriv]
    have h1 : 0 < E 1 (2 * Real.pi) := E_two_pi_pos 1
    have hk : 0 < E κ (2 * Real.pi) := E_two_pi_pos κ
    have he : 0 < Real.exp (Real.cos (T κ x)) := Real.exp_pos _
    have hpos : 0 < (Real.exp (1 * Real.cos (T κ x)))⁻¹ *
        (cst κ * Real.exp (κ * Real.cos x)) :=
      mul_pos (inv_pos.mpr (Real.exp_pos _)) (mul_pos (cst_pos κ) (Real.exp_pos _))
    rw [abs_of_pos hpos]
    have hb1 : OMA.S_mo_173099.besselI0 1 = (2 * Real.pi)⁻¹ * E 1 (2 * Real.pi) := rfl
    have hbk : OMA.S_mo_173099.besselI0 κ = (2 * Real.pi)⁻¹ * E κ (2 * Real.pi) := rfl
    rw [hb1, hbk, one_mul]
    unfold cst
    have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    field_simp
