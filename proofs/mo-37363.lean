import OMAStatements.S_mo_37363

open MeasureTheory Set

namespace OMA.S_mo_37363

private def two (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | _ + 2 => 0

private theorem tsum_two (a b : ℝ) : (∑' n, two a b n) = a + b := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [two]
  · intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      cases n with
      | zero => simp at hn
      | succ n => rfl

private noncomputable def q (x : ℝ) : ℝ := 1 / (1 + |x|)

private theorem qpos (x : ℝ) : 0 < q x := by
  unfold q
  positivity

private theorem qle (x : ℝ) : q x ≤ 1 := by
  unfold q
  rw [div_le_iff₀ (by positivity)]
  linarith [abs_nonneg x]

private theorem qcont : Continuous q := by
  unfold q
  exact continuous_const.div (continuous_const.add continuous_id.abs) (fun x => by positivity)

private noncomputable def kernel (x : ℝ) : ℕ → ℝ := two (1 - q x) (q x)

private theorem kernel_prob (x : ℝ) : IsProbSeq (kernel x) := by
  constructor
  · intro n
    cases n with
    | zero => exact sub_nonneg.mpr (qle x)
    | succ n =>
      cases n with
      | zero => exact (qpos x).le
      | succ n => exact le_rfl
  · unfold kernel
    rw [tsum_two]
    ring

private theorem kernel_cont (n : ℕ) : Continuous (fun x => kernel x n) := by
  cases n with
  | zero => exact continuous_const.sub qcont
  | succ n =>
    cases n with
    | zero => exact qcont
    | succ n => exact continuous_const

private theorem q_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable q μ := by
  exact Integrable.of_bound qcont.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (qpos x)]
      exact qle x)

private theorem q_integral_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < ∫ x, q x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (qpos x).le) (q_integrable μ)).2
  have hs : Function.support q = univ := by
    ext x
    simp [Function.mem_support, (qpos x).ne']
  rw [hs, measure_univ]
  exact zero_lt_one

private theorem cost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    cost (two 1 0) kernel μ = 2 * ∫ x, q x ∂μ := by
  let m := ∫ x, q x ∂μ
  have hm : 0 ≤ m := (q_integral_pos μ).le
  have h0 : mixed kernel μ 0 = 1 - m := by
    change (∫ x, (1 - q x) ∂μ) = 1 - m
    rw [integral_sub (integrable_const (1 : ℝ)) (q_integrable μ)]
    simp [m, integral_const, Measure.real, measure_univ]
  have ht : (fun n => |two 1 0 n - mixed kernel μ n|) = two m m := by
    funext n
    cases n with
    | zero =>
      change |1 - mixed kernel μ 0| = m
      rw [h0, sub_sub_cancel, abs_of_nonneg hm]
    | succ n =>
      cases n with
      | zero =>
        change |0 - m| = m
        rw [zero_sub, abs_neg, abs_of_nonneg hm]
      | succ n =>
        change |0 - (∫ _ : ℝ, (0 : ℝ) ∂μ)| = 0
        simp
  unfold cost
  rw [ht, tsum_two]
  change m + m = 2 * m
  ring

end OMA.S_mo_37363

open OMA.S_mo_37363 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37363.main) := by
  intro h
  have hg : IsProbSeq (two 1 0) := by
    constructor
    · intro n
      cases n with
      | zero => exact zero_le_one
      | succ n => cases n <;> exact le_rfl
    · rw [tsum_two, add_zero]
  obtain ⟨μ, hμ, _, hmin⟩ := h (two 1 0) kernel hg kernel_prob kernel_cont
  letI : IsProbabilityMeasure μ := hμ
  let m := ∫ x, q x ∂μ
  have hm : 0 < m := q_integral_pos μ
  let a : ℝ := 2 / m
  let ν : Measure ℝ := volume.restrict (Icc a (a + 1))
  have hν : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff]
    change (volume.restrict (Icc a (a + 1))) univ = 1
    rw [Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left]
    simp
  letI : IsProbabilityMeasure ν := hν
  have hac : ν ≪ volume := Measure.absolutelyContinuous_restrict
  have hb : (∫ x, q x ∂ν) ≤ m / 2 := by
    calc
      (∫ x, q x ∂ν) ≤ ∫ _ : ℝ, m / 2 ∂ν := by
        apply integral_mono_ae (q_integrable ν) (integrable_const (m / 2))
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
          (measurableSet_Icc (a := a) (b := a + 1))] with x hx
        have ha : a ≤ x := hx.1
        have hap : 0 < a := by dsimp [a]; positivity
        calc
          q x ≤ 1 / a := one_div_le_one_div_of_le hap (by linarith [le_abs_self x])
          _ = m / 2 := by simp [a, one_div_div]
      _ = m / 2 := by simp [integral_const, Measure.real, measure_univ]
  have hh := hmin ν hν hac
  rw [cost_eq μ, cost_eq ν] at hh
  change 2 * m ≤ 2 * ∫ x, q x ∂ν at hh
  linarith
