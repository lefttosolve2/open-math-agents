import OMAStatements.S_mo_173099
import Mathlib

namespace OMA.S_mo_173099

open Filter

noncomputable def gk (κ : ℝ) (y : ℝ) : ℝ :=
  (besselI0 κ)⁻¹ * ∫ t in (0:ℝ)..y, Real.exp (κ * Real.cos t)

lemma cont_f (κ : ℝ) : Continuous (fun t : ℝ => Real.exp (κ * Real.cos t)) := by fun_prop

lemma I0_pos (κ : ℝ) : 0 < besselI0 κ := by
  unfold besselI0
  apply mul_pos (by positivity)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on ((cont_f κ).intervalIntegrable _ _)
    (fun x _ => Real.exp_pos _) (by positivity)

lemma gk_hasDerivAt (κ y : ℝ) :
    HasDerivAt (gk κ) ((besselI0 κ)⁻¹ * Real.exp (κ * Real.cos y)) y := by
  have h := intervalIntegral.integral_hasDerivAt_right ((cont_f κ).intervalIntegrable 0 y)
    ((cont_f κ).stronglyMeasurableAtFilter MeasureTheory.volume (nhds y)) (cont_f κ).continuousAt
  exact h.const_mul _

lemma gk_add (κ y : ℝ) : gk κ (y + 2 * Real.pi) = gk κ y + 2 * Real.pi := by
  have hper : Function.Periodic (fun t : ℝ => Real.exp (κ * Real.cos t)) (2 * Real.pi) := by
    intro t
    simp [Real.cos_add_two_pi]
  have h1 : (∫ t in (0:ℝ)..y, Real.exp (κ * Real.cos t)) +
      ∫ t in y..(y + 2 * Real.pi), Real.exp (κ * Real.cos t) =
      ∫ t in (0:ℝ)..(y + 2 * Real.pi), Real.exp (κ * Real.cos t) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((cont_f κ).intervalIntegrable 0 y) ((cont_f κ).intervalIntegrable y (y + 2 * Real.pi))
  have h2 := hper.intervalIntegral_add_eq y 0
  have hpos := (I0_pos κ).ne'
  have h3 : ∫ t in (0:ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos t) = 2 * Real.pi * besselI0 κ := by
    unfold besselI0
    field_simp
  unfold gk
  rw [← h1, h2, zero_add, h3]
  field_simp

lemma gk_zsmul (κ y : ℝ) (n : ℤ) :
    gk κ (y + n • (2 * Real.pi)) = gk κ y + n • (2 * Real.pi) := by
  have hper : Function.Periodic (fun y => gk κ y - y) (2 * Real.pi) := by
    intro y
    simp only
    rw [gk_add]
    ring
  have h : gk κ (y + n • (2 * Real.pi)) - (y + n • (2 * Real.pi)) = gk κ y - y := hper.zsmul n y
  linarith

lemma gk_zero (κ : ℝ) : gk κ 0 = 0 := by simp [gk]

lemma gk_strictMono (κ : ℝ) : StrictMono (gk κ) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(gk_hasDerivAt κ x).deriv]
  have := I0_pos κ
  positivity

lemma gk_surj (κ : ℝ) : Function.Surjective (gk κ) := by
  have hc : Continuous (gk κ) :=
    continuous_iff_continuousAt.2 fun y => (gk_hasDerivAt κ y).continuousAt
  have hpi : (1:ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  apply hc.surjective
  · apply (gk_strictMono κ).monotone.tendsto_atTop_atTop
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge b
    refine ⟨0 + (n : ℤ) • (2 * Real.pi), ?_⟩
    rw [gk_zsmul, gk_zero]
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    simp only [zero_add, zsmul_eq_mul, Int.cast_natCast]
    nlinarith
  · apply (gk_strictMono κ).monotone.tendsto_atBot_atBot
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    refine ⟨0 + (-(n : ℤ)) • (2 * Real.pi), ?_⟩
    rw [gk_zsmul, gk_zero]
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    simp only [zero_add, zsmul_eq_mul, Int.cast_neg, Int.cast_natCast]
    nlinarith

end OMA.S_mo_173099

open OMA.S_mo_173099

theorem OMA.solution : type_of% @OMA.S_mo_173099.main := by
  intro κ hκ
  have hsm1 : StrictMono (gk 1) := gk_strictMono 1
  let e : ℝ ≃o ℝ := hsm1.orderIsoOfSurjective _ (gk_surj 1)
  have he : ∀ y, gk 1 (e.symm y) = y := fun y => e.apply_symm_apply y
  have he' : ∀ y, e.symm (gk 1 y) = y := fun y => e.symm_apply_apply y
  have ha := I0_pos 1
  have hb := I0_pos κ
  have hT : ∀ x, HasDerivAt (fun x => e.symm (gk κ x))
      (((besselI0 1)⁻¹ * Real.exp (1 * Real.cos (e.symm (gk κ x))))⁻¹ *
        ((besselI0 κ)⁻¹ * Real.exp (κ * Real.cos x))) x := by
    intro x
    have h1 : HasDerivAt e.symm
        ((besselI0 1)⁻¹ * Real.exp (1 * Real.cos (e.symm (gk κ x))))⁻¹ (gk κ x) :=
      HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (gk_hasDerivAt 1 _)
        (by positivity) (Filter.Eventually.of_forall he)
    exact h1.comp x (gk_hasDerivAt κ x)
  have hTper : ∀ (x : ℝ) (n : ℤ),
      e.symm (gk κ (x + n • (2 * Real.pi))) = e.symm (gk κ x) + n • (2 * Real.pi) := by
    intro x n
    apply hsm1.injective
    rw [he, gk_zsmul, gk_zsmul, he]
  have hTinj : Function.Injective (fun x => e.symm (gk κ x)) :=
    fun x y h => (gk_strictMono κ).injective (e.symm.injective h)
  have hTsurj : Function.Surjective (fun x => e.symm (gk κ x)) := fun y => by
    obtain ⟨x, hx⟩ := gk_surj κ (gk 1 y)
    exact ⟨x, by simp only [hx, he']⟩
  refine ⟨fun x => e.symm (gk κ x), fun x => (hT x).differentiableAt, ?_, ?_⟩
  · have hper : Function.Periodic
        (fun x => ((e.symm (gk κ x) : ℝ) : AddCircle (2 * Real.pi))) (2 * Real.pi) := by
      intro x
      have := hTper x 1
      simp only [one_zsmul] at this
      simp only [this, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    refine ⟨hper.lift, ⟨?_, ?_⟩, fun x => rfl⟩
    · intro a b hab
      induction a using QuotientAddGroup.induction_on with | _ x => ?_
      induction b using QuotientAddGroup.induction_on with | _ y => ?_
      have h1 : ((e.symm (gk κ x) : ℝ) : AddCircle (2 * Real.pi)) =
          ((e.symm (gk κ y) : ℝ) : AddCircle (2 * Real.pi)) := hab
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2 : e.symm (gk κ x) = e.symm (gk κ (y + n • (2 * Real.pi))) := by
        rw [hTper]; linarith
      have hx := hTinj h2
      rw [hx]
      simp
    · intro b
      induction b using QuotientAddGroup.induction_on with | _ y => ?_
      obtain ⟨x, hx⟩ := hTsurj y
      exact ⟨(x : AddCircle (2 * Real.pi)), congrArg _ hx⟩
  · intro x
    rw [(hT x).deriv, abs_of_pos (by positivity)]
    simp only [one_mul]
    field_simp
