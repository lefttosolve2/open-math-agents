import OMAStatements.S_mo_173099
import Mathlib

/-!
# Circle-preserving transformations for von Mises densities (MathOverflow 173099)

For every `κ > 0`, we integrate the normalized von Mises densities
`p_κ(t) = I₀(κ)⁻¹ exp(κ cos t)` to obtain strictly increasing smooth bijections
`F_κ(x) = ∫₀^x p_κ(t) dt` on `ℝ` satisfying `F_κ(x + 2π) = F_κ(x) + 2π`. Setting
`T = F₁⁻¹ ∘ F_κ` satisfies `T(x + 2π) = T(x) + 2π`, so `T` descends to a bijection
`S` on `AddCircle (2π)` and solves the ODE everywhere.
-/

namespace OMA.P173099

open MeasureTheory Set Filter Topology OMA.S_mo_173099

private lemma two_pi_pos : 0 < 2 * Real.pi := by positivity

private lemma besselI0_pos (κ : ℝ) : 0 < besselI0 κ := by
  unfold besselI0
  have hint : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos t) := by
    have hlow : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        Real.exp (-|κ|) ≤ Real.exp (κ * Real.cos t) := by
      intro t _
      apply Real.exp_le_exp.mpr
      have h1 : |κ * Real.cos t| ≤ |κ| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg κ) (Real.abs_cos_le_one t)
      linarith [(neg_abs_le (κ * Real.cos t)), h1]
    have hc1 : Continuous (fun _ : ℝ => Real.exp (-|κ|)) := continuous_const
    have hc2 : Continuous (fun t : ℝ => Real.exp (κ * Real.cos t)) :=
      Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) two_pi_pos.le
      (hc1.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hc2.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) hlow
    have hval : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (-|κ|)) =
        (2 * Real.pi) * Real.exp (-|κ|) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hpos : 0 < (2 * Real.pi) * Real.exp (-|κ|) :=
      mul_pos two_pi_pos (Real.exp_pos _)
    linarith
  exact mul_pos (inv_pos.mpr two_pi_pos) hint

private noncomputable def p (κ x : ℝ) : ℝ :=
  (besselI0 κ)⁻¹ * Real.exp (κ * Real.cos x)

private lemma p_pos (κ x : ℝ) : 0 < p κ x :=
  mul_pos (inv_pos.mpr (besselI0_pos κ)) (Real.exp_pos _)

private lemma p_cont (κ : ℝ) : Continuous (p κ) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))

private lemma p_periodic (κ : ℝ) : Function.Periodic (p κ) (2 * Real.pi) := by
  intro t
  simp [p, Real.cos_add_two_pi]

private lemma p_integral_period (κ : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), p κ t) = 2 * Real.pi := by
  have hbne : besselI0 κ ≠ 0 := (besselI0_pos κ).ne'
  have hb : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos t)) =
      2 * Real.pi * besselI0 κ := by
    unfold besselI0
    field_simp [two_pi_pos.ne']
  unfold p
  rw [intervalIntegral.integral_const_mul, hb]
  field_simp [hbne]

private noncomputable def F (κ x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, p κ t

private lemma F_zero (κ : ℝ) : F κ 0 = 0 := by
  simp [F]

private lemma F_hasDerivAt (κ x : ℝ) : HasDerivAt (F κ) (p κ x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((p_cont κ).intervalIntegrable 0 x)
    ((p_cont κ).measurable.stronglyMeasurable.stronglyMeasurableAtFilter)
    (p_cont κ).continuousAt

private lemma F_cont (κ : ℝ) : Continuous (F κ) :=
  continuous_iff_continuousAt.mpr fun x => (F_hasDerivAt κ x).continuousAt

private lemma F_strictMono (κ : ℝ) : StrictMono (F κ) := by
  intro a b hab
  have hsub : F κ b - F κ a = ∫ t in a..b, p κ t := by
    unfold F
    exact intervalIntegral.integral_interval_sub_left
      ((p_cont κ).intervalIntegrable 0 b) ((p_cont κ).intervalIntegrable 0 a)
  have hlow : ∀ t ∈ Icc a b, (besselI0 κ)⁻¹ * Real.exp (-|κ|) ≤ p κ t := by
    intro t _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_pos.mpr (besselI0_pos κ)).le
    have h1 : |κ * Real.cos t| ≤ |κ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg κ) (Real.abs_cos_le_one t)
    linarith [neg_abs_le (κ * Real.cos t), h1]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab.le
    ((continuous_const : Continuous (fun _ : ℝ => (besselI0 κ)⁻¹ * Real.exp (-|κ|))).intervalIntegrable
      (μ := volume) a b)
    ((p_cont κ).intervalIntegrable (μ := volume) a b) hlow
  have hconst : (∫ t in a..b, (besselI0 κ)⁻¹ * Real.exp (-|κ|)) =
      (b - a) * ((besselI0 κ)⁻¹ * Real.exp (-|κ|)) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hpos : 0 < (b - a) * ((besselI0 κ)⁻¹ * Real.exp (-|κ|)) :=
    mul_pos (sub_pos.mpr hab) (mul_pos (inv_pos.mpr (besselI0_pos κ)) (Real.exp_pos _))
  linarith

private lemma F_add_period (κ x : ℝ) : F κ (x + 2 * Real.pi) = F κ x + 2 * Real.pi := by
  have hsub : F κ (x + 2 * Real.pi) - F κ x = ∫ t in x..(x + 2 * Real.pi), p κ t := by
    unfold F
    exact intervalIntegral.integral_interval_sub_left
      ((p_cont κ).intervalIntegrable 0 (x + 2 * Real.pi)) ((p_cont κ).intervalIntegrable 0 x)
  have hper := (p_periodic κ).intervalIntegral_add_eq x 0
  rw [zero_add] at hper
  rw [hper, p_integral_period κ] at hsub
  linarith

private lemma F_add_zsmul_period (κ : ℝ) (k : ℤ) (x : ℝ) :
    F κ (x + k * (2 * Real.pi)) = F κ x + k * (2 * Real.pi) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    have ihx := ih x
    push_cast at ihx ⊢
    calc F κ (x + ((k : ℝ) + 1) * (2 * Real.pi))
        = F κ ((x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi) := by ring_nf
      _ = F κ (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := F_add_period κ _
      _ = F κ x + ((k : ℝ) + 1) * (2 * Real.pi) := by rw [ihx]; ring
  | pred k ih =>
    push_cast
    have hp := F_add_period κ (x + (-(k : ℝ) - 1) * (2 * Real.pi))
    have heq : (x + (-(k : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi = x + (-(k : ℝ)) * (2 * Real.pi) := by ring
    rw [heq] at hp
    have ihx := ih x
    push_cast at ihx
    linarith

private lemma F_surjective (κ : ℝ) : Function.Surjective (F κ) := by
  intro y
  obtain ⟨N, hN⟩ := exists_nat_gt (|y| / (2 * Real.pi))
  have hNy : |y| ≤ (N : ℝ) * (2 * Real.pi) := by
    have := (div_lt_iff₀ two_pi_pos).mp hN
    linarith
  have hy_low : F κ ((-(N : ℤ) : ℝ) * (2 * Real.pi)) ≤ y := by
    have h0 := F_add_zsmul_period κ (-(N : ℤ)) 0
    rw [zero_add, F_zero] at h0
    have hab := neg_abs_le y
    push_cast at h0 ⊢
    linarith
  have hy_high : y ≤ F κ (((N : ℤ) : ℝ) * (2 * Real.pi)) := by
    have h0 := F_add_zsmul_period κ (N : ℤ) 0
    rw [zero_add, F_zero] at h0
    have hab := le_abs_self y
    push_cast at h0 ⊢
    linarith
  have hle : (-(N : ℤ) : ℝ) * (2 * Real.pi) ≤ ((N : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    have : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith [two_pi_pos]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle (F_cont κ).continuousOn ⟨hy_low, hy_high⟩
  exact ⟨x, hx⟩

private lemma surjInv_continuous {κ : ℝ} :
    Continuous (Function.surjInv (F_surjective κ)) := by
  let g := Function.surjInv (F_surjective κ)
  rw [continuous_iff_continuousAt]
  intro y
  apply tendsto_order.mpr
  have hmono := F_strictMono κ
  have hfg : ∀ z, F κ (g z) = z := fun z => Function.surjInv_eq (F_surjective κ) z
  constructor
  · intro x hx
    have hx' : F κ x < F κ (g y) := hmono hx
    rw [hfg y] at hx'
    filter_upwards [lt_mem_nhds hx'] with z hz
    exact hmono.lt_iff_lt.mp (by rwa [hfg z])
  · intro x hx
    have hx' : F κ (g y) < F κ x := hmono hx
    rw [hfg y] at hx'
    filter_upwards [gt_mem_nhds hx'] with z hz
    exact hmono.lt_iff_lt.mp (by rwa [hfg z])

private lemma surjInv_hasDerivAt {κ : ℝ} (y : ℝ) :
    HasDerivAt (Function.surjInv (F_surjective κ))
      (p κ (Function.surjInv (F_surjective κ) y))⁻¹ y :=
  HasDerivAt.of_local_left_inverse (surjInv_continuous.continuousAt)
    (F_hasDerivAt κ _) (p_pos κ _).ne'
    (Eventually.of_forall fun z => Function.surjInv_eq (F_surjective κ) z)

private lemma coe_addCircle_zsmul (k : ℤ) (a : ℝ) :
    ((a + k * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = (a : AddCircle (2 * Real.pi)) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-k, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  ring

private lemma addCircle_eq_exists_zsmul {a b : ℝ}
    (h : (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi))) :
    ∃ k : ℤ, b = a + k * (2 * Real.pi) := by
  have hrel : -a + b ∈ AddSubgroup.zmultiples (2 * Real.pi) := QuotientAddGroup.eq.mp h
  rw [AddSubgroup.mem_zmultiples_iff] at hrel
  obtain ⟨k, hk⟩ := hrel
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul] at hk
  linarith

end OMA.P173099

theorem OMA.solution : type_of% @OMA.S_mo_173099.main := by
  intro κ _
  let F1 := OMA.P173099.F 1
  let Fκ := OMA.P173099.F κ
  let G1 := Function.surjInv (OMA.P173099.F_surjective 1)
  let Gκ := Function.surjInv (OMA.P173099.F_surjective κ)
  let T : ℝ → ℝ := fun x => G1 (Fκ x)
  let Tinv : ℝ → ℝ := fun y => Gκ (F1 y)
  have hFG1 : ∀ z, F1 (G1 z) = z := Function.surjInv_eq (OMA.P173099.F_surjective 1)
  have hFGκ : ∀ z, Fκ (Gκ z) = z := Function.surjInv_eq (OMA.P173099.F_surjective κ)
  have hGF1 : ∀ x, G1 (F1 x) = x := fun x =>
    (OMA.P173099.F_strictMono 1).injective (hFG1 (F1 x))
  have hGFκ : ∀ x, Gκ (Fκ x) = x := fun x =>
    (OMA.P173099.F_strictMono κ).injective (hFGκ (Fκ x))
  have hT_period : ∀ (k : ℤ) (x : ℝ),
      T (x + k * (2 * Real.pi)) = T x + k * (2 * Real.pi) := by
    intro k x
    apply (OMA.P173099.F_strictMono 1).injective
    dsimp [T, F1, Fκ] at hFG1 ⊢
    rw [hFG1, OMA.P173099.F_add_zsmul_period 1 k (G1 (OMA.P173099.F κ x)), hFG1,
      OMA.P173099.F_add_zsmul_period κ k x]
  have hTinv_period : ∀ (k : ℤ) (y : ℝ),
      Tinv (y + k * (2 * Real.pi)) = Tinv y + k * (2 * Real.pi) := by
    intro k y
    apply (OMA.P173099.F_strictMono κ).injective
    dsimp [Tinv, F1, Fκ] at hFGκ ⊢
    rw [hFGκ, OMA.P173099.F_add_zsmul_period κ k (Gκ (OMA.P173099.F 1 y)), hFGκ,
      OMA.P173099.F_add_zsmul_period 1 k y]
  have hT_deriv : ∀ x : ℝ, HasDerivAt T
      (OMA.P173099.p κ x * (OMA.P173099.p 1 (T x))⁻¹) x := by
    intro x
    have hc := (OMA.P173099.surjInv_hasDerivAt (κ := 1) (Fκ x)).comp x (OMA.P173099.F_hasDerivAt κ x)
    simpa [T, Fκ, G1, Function.comp_def, mul_comm] using hc
  have hT_diff : Differentiable ℝ T := fun x => (hT_deriv x).differentiableAt
  let S : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) :=
    Quotient.lift (fun x : ℝ => ((T x : ℝ) : AddCircle (2 * Real.pi))) (by
      intro a b hab
      obtain ⟨k, rfl⟩ := OMA.P173099.addCircle_eq_exists_zsmul (Quotient.sound hab)
      rw [hT_period k a, OMA.P173099.coe_addCircle_zsmul])
  let Sinv : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) :=
    Quotient.lift (fun y : ℝ => ((Tinv y : ℝ) : AddCircle (2 * Real.pi))) (by
      intro a b hab
      obtain ⟨k, rfl⟩ := OMA.P173099.addCircle_eq_exists_zsmul (Quotient.sound hab)
      rw [hTinv_period k a, OMA.P173099.coe_addCircle_zsmul])
  have hS_bij : Function.Bijective S := by
    rw [Function.bijective_iff_has_inverse]
    refine ⟨Sinv, ?_, ?_⟩
    · intro z
      refine Quotient.inductionOn z fun x => ?_
      change Sinv ((T x : ℝ) : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi))
      change ((Tinv (T x) : ℝ) : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi))
      have hinv : Tinv (T x) = x := by dsimp [Tinv, T]; rw [hFG1, hGFκ]
      rw [hinv]
    · intro z
      refine Quotient.inductionOn z fun y => ?_
      change S ((Tinv y : ℝ) : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))
      change ((T (Tinv y) : ℝ) : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))
      have hinv : T (Tinv y) = y := by dsimp [T, Tinv]; rw [hFGκ, hGF1]
      rw [hinv]
  refine ⟨T, hT_diff, ⟨S, hS_bij, fun _ => rfl⟩, fun x => ?_⟩
  rw [(hT_deriv x).deriv]
  have hpos : 0 < OMA.P173099.p κ x * (OMA.P173099.p 1 (T x))⁻¹ :=
    mul_pos (OMA.P173099.p_pos κ x) (inv_pos.mpr (OMA.P173099.p_pos 1 (T x)))
  rw [abs_of_pos hpos]
  have hp1 : OMA.P173099.p 1 (T x) ≠ 0 := (OMA.P173099.p_pos 1 (T x)).ne'
  have hb1 : OMA.S_mo_173099.besselI0 1 ≠ 0 := (OMA.P173099.besselI0_pos 1).ne'
  dsimp [OMA.P173099.p] at hp1 ⊢
  simp only [one_mul] at hp1 ⊢
  field_simp [hp1, hb1]
