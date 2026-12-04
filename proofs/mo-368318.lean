import OMAStatements.S_mo_368318
import Mathlib

namespace OMA.P_mo_368318

open MeasureTheory Filter Topology

lemma exists_W {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ)
    (hw : AEStronglyMeasurable w μ) (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) (g : Lp ℝ 2 μ) :
    ∃ Wg : Lp ℝ 2 μ, ⇑Wg =ᵐ[μ] fun x => w x * g x := by
  have hmem : MemLp (fun x => w x * g x) 2 μ := by
    refine MemLp.of_le_mul (c := C) (Lp.memLp g) (hw.mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards [hC] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩

lemma part1 {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ)
    (hw : AEStronglyMeasurable w μ) (hC : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
        (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ)) := by
  obtain ⟨C, hC⟩ := hC
  choose W hW using exists_W μ w hw C hC
  have hlip : ∀ g₁ g₂ : Lp ℝ 2 μ, ‖W g₁ - W g₂‖ ≤ C * ‖g₁ - g₂‖ := by
    intro g₁ g₂
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (W g₁) (W g₂), Lp.coeFn_sub g₁ g₂, hW g₁, hW g₂, hC]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
  have hWu : Tendsto (fun n => W (u n)) atTop (𝓝 (W u₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => C * ‖u n - u₀‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul C
      simpa using this
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => hlip (u n) u₀) h0
  have hinner : Tendsto (fun n => inner ℝ (v n) (W (u n))) atTop (𝓝 (inner ℝ v₀ (W u₀))) :=
    hv.inner hWu
  have he : ∀ f g : Lp ℝ 2 μ, inner ℝ f (W g) = ∫ x, f x * w x * g x ∂μ := by
    intro f g
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hW g] with x hx
    rw [hx]
    rw [Real.inner_apply]
    ring
  simpa only [he] using hinner

lemma u_contDiff (n : ℕ) :
    ContDiff ℝ ⊤ (fun x : ℝ => Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2)) :=
  contDiff_const.mul ((((contDiff_id.sub contDiff_const).pow 2).neg).exp)

lemma u_sq (n : ℕ) (x : ℝ) :
    (Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2))^2
      = Real.exp (-(n:ℝ)) * Real.exp (-2 * (x - n)^2) := by
  rw [mul_pow, sq, sq (Real.exp (-(x - n)^2)), ← Real.exp_add, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

lemma u_deriv (n : ℕ) (x : ℝ) :
    deriv (fun x : ℝ => Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2)) x
      = Real.exp (-(n:ℝ)/2) * (Real.exp (-(x - n)^2) * (-(2 * (x - n)))) := by
  have h1 : HasDerivAt (fun x : ℝ => x - (n:ℝ)) 1 x := (hasDerivAt_id x).sub_const (n:ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (x - (n:ℝ))^2) (2 * (x - n)) x := by
    have := h1.fun_pow 2
    simpa using this
  have h3 : HasDerivAt (fun x : ℝ => Real.exp (-(x - (n:ℝ))^2))
      (Real.exp (-(x - n)^2) * (-(2 * (x - n)))) x := h2.fun_neg.exp
  exact (h3.const_mul _).deriv

lemma u_deriv_sq (n : ℕ) (x : ℝ) :
    (deriv (fun x : ℝ => Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2)) x)^2
      = Real.exp (-(n:ℝ)) * (4 * ((x - n)^2 * Real.exp (-2 * (x - n)^2))) := by
  rw [u_deriv]
  have e1 : Real.exp (-(n:ℝ)/2) * Real.exp (-(n:ℝ)/2) = Real.exp (-(n:ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(x - n)^2) * Real.exp (-(x - n)^2) = Real.exp (-2 * (x - n)^2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← e1, ← e2]
  ring

lemma u_exp (n : ℕ) (x : ℝ) :
    Real.exp x * (Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2))^2
      = Real.exp (1/8) * Real.exp (-2 * (x - ((n:ℝ) + 1/4))^2) := by
  rw [u_sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

lemma int_gauss : Integrable (fun y : ℝ => Real.exp (-2 * y^2)) :=
  integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 2)

lemma int_sq_gauss : Integrable (fun y : ℝ => y^2 * Real.exp (-2 * y^2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num : (0:ℝ) < 2)
    (s := 2) (by norm_num)
  simpa [Real.rpow_two] using h

lemma integrable_usq (n : ℕ) :
    Integrable (fun x : ℝ => (Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2))^2) := by
  have h := (int_gauss.const_mul (Real.exp (-(n:ℝ)))).comp_sub_right (n:ℝ)
  have e : (fun x : ℝ => (Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2))^2)
      = fun x : ℝ => Real.exp (-(n:ℝ)) * Real.exp (-2 * (x - n)^2) := funext (u_sq n)
  rw [e]
  exact h

lemma integral_usq (n : ℕ) :
    ∫ x : ℝ, (Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2))^2
      = Real.exp (-(n:ℝ)) * ∫ y : ℝ, Real.exp (-2 * y^2) := by
  have e : (fun x : ℝ => (Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2))^2)
      = fun x : ℝ => Real.exp (-(n:ℝ)) * Real.exp (-2 * (x - n)^2) := funext (u_sq n)
  rw [e, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(n:ℝ)) * Real.exp (-2 * y^2)) (n:ℝ),
    integral_const_mul]

lemma integrable_dsq (n : ℕ) :
    Integrable (fun x : ℝ =>
      (deriv (fun x : ℝ => Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2)) x)^2) := by
  have h := ((int_sq_gauss.const_mul 4).const_mul (Real.exp (-(n:ℝ)))).comp_sub_right (n:ℝ)
  have e : (fun x : ℝ =>
      (deriv (fun x : ℝ => Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2)) x)^2)
      = fun x : ℝ => Real.exp (-(n:ℝ)) * (4 * ((x - n)^2 * Real.exp (-2 * (x - n)^2))) :=
    funext (u_deriv_sq n)
  rw [e]
  exact h

lemma integral_dsq (n : ℕ) :
    ∫ x : ℝ, (deriv (fun x : ℝ => Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2)) x)^2
      = Real.exp (-(n:ℝ)) * ∫ y : ℝ, 4 * (y^2 * Real.exp (-2 * y^2)) := by
  have e : (fun x : ℝ =>
      (deriv (fun x : ℝ => Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2)) x)^2)
      = fun x : ℝ => Real.exp (-(n:ℝ)) * (4 * ((x - n)^2 * Real.exp (-2 * (x - n)^2))) :=
    funext (u_deriv_sq n)
  rw [e, integral_sub_right_eq_self
    (fun y : ℝ => Real.exp (-(n:ℝ)) * (4 * (y^2 * Real.exp (-2 * y^2)))) (n:ℝ),
    integral_const_mul]

lemma integrable_uexp (n : ℕ) :
    Integrable (fun x : ℝ =>
      Real.exp x * (Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2))^2) := by
  have h := (int_gauss.const_mul (Real.exp (1/8))).comp_sub_right ((n:ℝ) + 1/4)
  have e : (fun x : ℝ => Real.exp x * (Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2))^2)
      = fun x : ℝ => Real.exp (1/8) * Real.exp (-2 * (x - ((n:ℝ) + 1/4))^2) := funext (u_exp n)
  rw [e]
  exact h

lemma integral_uexp (n : ℕ) :
    ∫ x : ℝ, Real.exp x * (Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2))^2
      = Real.exp (1/8) * ∫ y : ℝ, Real.exp (-2 * y^2) := by
  have e : (fun x : ℝ => Real.exp x * (Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2))^2)
      = fun x : ℝ => Real.exp (1/8) * Real.exp (-2 * (x - ((n:ℝ) + 1/4))^2) := funext (u_exp n)
  rw [e, integral_sub_right_eq_self (fun y : ℝ => Real.exp (1/8) * Real.exp (-2 * y^2))
    ((n:ℝ) + 1/4), integral_const_mul]

lemma tendsto_exp_neg_mul (K : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-(n:ℝ)) * K) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const K
  simpa using h

lemma c_pos : 0 < Real.exp (1/8) * ∫ y : ℝ, Real.exp (-2 * y^2) := by
  rw [integral_gaussian 2]
  have : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

lemma part2 : ∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (u n)) ∧
      (∀ n, Integrable (fun x => (u n x)^2) ∧
        Integrable (fun x => (deriv (u n) x)^2) ∧
        Integrable (fun x => Real.exp x * (u n x)^2)) ∧
      Tendsto (fun n => ∫ x, (u n x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (u n) x)^2) atTop (𝓝 0) ∧
      ∃ c > 0, ∀ n, (∫ _t : ℝ in Set.Icc 0 1, ∫ x, Real.exp x * (u n x)^2) = c := by
  refine ⟨fun n x => Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2), u_contDiff,
    fun n => ⟨integrable_usq n, integrable_dsq n, integrable_uexp n⟩, ?_, ?_,
    Real.exp (1/8) * ∫ y : ℝ, Real.exp (-2 * y^2), c_pos, fun n => ?_⟩
  · exact (tendsto_exp_neg_mul _).congr (fun n => (integral_usq n).symm)
  · exact (tendsto_exp_neg_mul _).congr (fun n => (integral_dsq n).symm)
  · have hin : (∫ x : ℝ, Real.exp x * ((fun (n : ℕ) (x : ℝ) =>
        Real.exp (-(n:ℝ)/2) * Real.exp (-(x - n)^2)) n x)^2)
        = Real.exp (1/8) * ∫ y : ℝ, Real.exp (-2 * y^2) := integral_uexp n
    rw [hin, setIntegral_const]
    simp

end OMA.P_mo_368318

theorem OMA.solution : type_of% @OMA.S_mo_368318.main := by
  exact ⟨fun {X} _ μ w hw hC u v u₀ v₀ hu hv =>
    OMA.P_mo_368318.part1 μ w hw hC u v u₀ v₀ hu hv, OMA.P_mo_368318.part2⟩
