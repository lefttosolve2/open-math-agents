import OMAStatements.S_mo_368318
import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_368318.Pf

theorem smul_sub' {X : Type} [MeasurableSpace X] {μ : Measure X} (W : Lp ℝ ⊤ μ)
    (f g : Lp ℝ 2 μ) : (W • f : Lp ℝ 2 μ) - W • g = W • (f - g) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, Lp.add_smul, Lp.smul_neg]

theorem smul_cont {X : Type} [MeasurableSpace X] {μ : Measure X} (W : Lp ℝ ⊤ μ) :
    Continuous (fun g : Lp ℝ 2 μ => (W • g : Lp ℝ 2 μ)) := by
  refine LipschitzWith.continuous (K := ‖W‖₊) ?_
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm, smul_sub', coe_nnnorm]
  exact Lp.norm_smul_le W (f - g)

theorem key {X : Type} [MeasurableSpace X] {μ : Measure X} (w : X → ℝ) (hwm : MemLp w ⊤ μ)
    (f g : Lp ℝ 2 μ) : ∫ x, f x * w x * g x ∂μ =
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2 f (hwm.toLp w • g : Lp ℝ 2 μ) := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hwm.toLp w) g, hwm.coeFn_toLp] with x h1 h2
  simp only [ContinuousLinearMap.mul_apply']
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]
  ring

theorem part1 {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ)
    (hw : AEStronglyMeasurable w μ) (hb : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
      (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ)) := by
  obtain ⟨C, hC⟩ := hb
  have hwm : MemLp w ⊤ μ := memLp_top_of_bound hw C hC
  have hMu : Tendsto (fun n => (hwm.toLp w • u n : Lp ℝ 2 μ)) atTop
      (𝓝 (hwm.toLp w • u₀ : Lp ℝ 2 μ)) :=
    ((smul_cont (hwm.toLp w)).tendsto u₀).comp hu
  have hT := (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2).continuous₂.tendsto
    (v₀, (hwm.toLp w • u₀ : Lp ℝ 2 μ))).comp (hv.prodMk_nhds hMu)
  rw [key w hwm v₀ u₀]
  exact hT.congr (fun n => (key w hwm (v n) (u n)).symm)

end OMA.S_mo_368318.Pf

namespace OMA.S_mo_368318.Pf

noncomputable def U (n : ℕ) (x : ℝ) : ℝ := Real.exp (-(n : ℝ) / 2) * Real.exp (-(x - n) ^ 2)

theorem U_sq (n : ℕ) (x : ℝ) : U n x ^ 2 = Real.exp (-(n : ℝ)) * Real.exp (-2 * (x - n) ^ 2) := by
  unfold U
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1 <;> congr 1 <;> push_cast <;> ring

theorem U_hasDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (U n) (Real.exp (-(n : ℝ) / 2) * (Real.exp (-(x - n) ^ 2) * (-(2 * (x - n))))) x := by
  have h0 : HasDerivAt (fun y : ℝ => y - n) 1 x := (hasDerivAt_id' x).sub_const _
  have h1 : HasDerivAt (fun y : ℝ => -(y - n) ^ 2) (-(2 * (x - n))) x := by
    have := (h0.pow 2).neg
    refine this.congr_deriv ?_
    norm_num
  exact (h1.exp).const_mul _

theorem U_deriv (n : ℕ) : deriv (U n) = fun x =>
    Real.exp (-(n : ℝ) / 2) * (Real.exp (-(x - n) ^ 2) * (-(2 * (x - n)))) := by
  funext x; exact (U_hasDeriv n x).deriv

theorem dU_sq (n : ℕ) (x : ℝ) : deriv (U n) x ^ 2 =
    Real.exp (-(n : ℝ)) * (4 * ((x - n) ^ 2 * Real.exp (-2 * (x - n) ^ 2))) := by
  rw [U_deriv]
  have : (Real.exp (-(n : ℝ) / 2) * (Real.exp (-(x - n) ^ 2) * (-(2 * (x - n))))) ^ 2 =
      (Real.exp (-(n : ℝ) / 2)) ^ 2 * (Real.exp (-(x - n) ^ 2)) ^ 2 * (4 * (x - n) ^ 2) := by ring
  rw [this, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have e1 : ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) := by push_cast; ring
  have e2 : ((2 : ℕ) : ℝ) * (-(x - n) ^ 2) = -2 * (x - n) ^ 2 := by push_cast; ring
  rw [e1, e2]; ring

theorem expU_sq (n : ℕ) (x : ℝ) : Real.exp x * U n x ^ 2 =
    Real.exp ((x - n) - 2 * (x - n) ^ 2) := by
  rw [U_sq, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

theorem G1 : Integrable (fun y : ℝ => Real.exp (-2 * y ^ 2)) :=
  integrable_exp_neg_mul_sq (by norm_num)

theorem G2 : Integrable (fun y : ℝ => y ^ 2 * Real.exp (-2 * y ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num) (s := 2) (by norm_num)
  simpa [Real.rpow_two] using this

theorem G3 : Integrable (fun y : ℝ => Real.exp (y - 2 * y ^ 2)) := by
  have h := (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).comp_sub_right (1 / 4 : ℝ)
  have h2 := h.const_mul (Real.exp (1 / 8))
  refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [← Real.exp_add]; congr 1; ring

theorem part2 : ∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (u n)) ∧
      (∀ n, Integrable (fun x => (u n x)^2) ∧
        Integrable (fun x => (deriv (u n) x)^2) ∧
        Integrable (fun x => Real.exp x * (u n x)^2)) ∧
      Tendsto (fun n => ∫ x, (u n x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (u n) x)^2) atTop (𝓝 0) ∧
      ∃ c > 0, ∀ n, (∫ _t : ℝ in Set.Icc 0 1, ∫ x, Real.exp x * (u n x)^2) = c := by
  have hsq : ∀ n : ℕ, (fun x => U n x ^ 2) =
      fun x => Real.exp (-(n : ℝ)) * Real.exp (-2 * (x - n) ^ 2) := fun n => funext (U_sq n)
  have hdsq : ∀ n : ℕ, (fun x => deriv (U n) x ^ 2) = fun x =>
      Real.exp (-(n : ℝ)) * (4 * ((x - n) ^ 2 * Real.exp (-2 * (x - n) ^ 2))) :=
    fun n => funext (dU_sq n)
  have hexp : ∀ n : ℕ, (fun x => Real.exp x * U n x ^ 2) =
      fun x => Real.exp ((x - n) - 2 * (x - n) ^ 2) := fun n => funext (expU_sq n)
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨U, fun n => ?_, fun n => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold U; fun_prop
  · rw [hsq]; exact (G1.comp_sub_right (n : ℝ)).const_mul _
  · rw [hdsq]; exact ((G2.comp_sub_right (n : ℝ)).const_mul 4).const_mul _
  · rw [hexp]; exact G3.comp_sub_right (n : ℝ)
  · simp_rw [U_sq]
    simp_rw [integral_const_mul]
    rw [show (0 : ℝ) = 0 * ∫ x, Real.exp (-2 * (x - 0) ^ 2) by simp]
    refine Tendsto.mul hlim ?_
    have : ∀ n : ℕ, (∫ x, Real.exp (-2 * (x - (n : ℝ)) ^ 2)) = ∫ x, Real.exp (-2 * x ^ 2) :=
      fun n => integral_sub_right_eq_self (fun x => Real.exp (-2 * x ^ 2)) (n : ℝ)
    simp_rw [this]; simp
  · simp_rw [dU_sq]
    simp_rw [integral_const_mul]
    rw [show (0 : ℝ) = 0 * (4 * ∫ x, (x - 0) ^ 2 * Real.exp (-2 * (x - 0) ^ 2)) by simp]
    refine Tendsto.mul hlim ?_
    have : ∀ n : ℕ, (∫ x, (x - (n : ℝ)) ^ 2 * Real.exp (-2 * (x - (n : ℝ)) ^ 2)) =
        ∫ x, x ^ 2 * Real.exp (-2 * x ^ 2) :=
      fun n => integral_sub_right_eq_self (fun x => x ^ 2 * Real.exp (-2 * x ^ 2)) (n : ℝ)
    simp_rw [this]; simp
  · refine ⟨∫ y, Real.exp (y - 2 * y ^ 2), integral_exp_pos G3, fun n => ?_⟩
    simp_rw [expU_sq]
    rw [integral_sub_right_eq_self (fun y => Real.exp (y - 2 * y ^ 2)) (n : ℝ)]
    rw [setIntegral_const]
    simp

end OMA.S_mo_368318.Pf

open OMA.S_mo_368318.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_368318.main := by
  refine ⟨?_, part2⟩
  intro X _ μ w hw hb u v u₀ v₀ hu hv
  exact part1 μ w hw hb u v u₀ v₀ hu hv
