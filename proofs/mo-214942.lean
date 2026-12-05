import OMAStatements.S_mo_214942

namespace OMA.P_mo_214942
open OMA.S_mo_214942 Filter
open scoped Topology

theorem solution : ∀ t : ℝ, 0 < t → ∀ m : ℕ,
    Tendsto (fun x : ℝ => |x| ^ m *
      (Real.exp (-x ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t)))
      (cocompact ℝ) (𝓝 0) := by
  intro t ht m
  have h4t : 0 < 4 * t := by linarith
  have hc : 0 < (4 * t) ^ m := pow_pos h4t m
  have hbase : Tendsto (fun u : ℝ => u ^ m * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have hsq : Tendsto (fun x : ℝ => x ^ 2 / (4 * t)) (cocompact ℝ) atTop := by
    refine (?_ : Tendsto (fun x : ℝ => x ^ 2 / (4 * t)) (atBot ⊔ atTop) atTop).mono_left
      cocompact_le_atBot_atTop
    rw [tendsto_sup]
    have hpos : Tendsto (fun x : ℝ => x ^ 2 / (4 * t)) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const h4t
    have hneg : Tendsto (fun x : ℝ => x ^ 2 / (4 * t)) atBot atTop := by
      have : (fun x : ℝ => x ^ 2 / (4 * t)) = (fun x : ℝ => (-x) ^ 2 / (4 * t)) := by
        ext x; ring
      rw [this]
      exact hpos.comp tendsto_neg_atBot_atTop
    exact ⟨hneg, hpos⟩
  have hcomp : Tendsto (fun x : ℝ => (x ^ 2 / (4 * t)) ^ m * Real.exp (-(x ^ 2 / (4 * t))))
      (cocompact ℝ) (𝓝 0) := hbase.comp hsq
  have hscaled : Tendsto (fun x : ℝ =>
      ((4 * t) ^ m / Real.sqrt (4 * Real.pi * t)) *
        ((x ^ 2 / (4 * t)) ^ m * Real.exp (-(x ^ 2 / (4 * t)))))
      (cocompact ℝ) (𝓝 (((4 * t) ^ m / Real.sqrt (4 * Real.pi * t)) * 0)) :=
    hcomp.const_mul _
  rw [mul_zero] at hscaled
  have hdom : Tendsto (fun x : ℝ => |x| ^ (2 * m) *
      (Real.exp (-x ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t)))
      (cocompact ℝ) (𝓝 0) := by
    refine hscaled.congr (fun x => ?_)
    have hsqabs : |x| ^ (2 * m) = (x ^ 2) ^ m := by
      rw [pow_mul, sq_abs]
    rw [hsqabs, div_pow, neg_div]
    have h4tne : (4 * t) ^ m ≠ 0 := ne_of_gt hc
    field_simp [h4tne]
  have hbd : ∀ᶠ x : ℝ in cocompact ℝ, 1 ≤ |x| := by
    refine cocompact_le_atBot_atTop (Filter.eventually_sup.mpr ?_)
    constructor
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
      rw [abs_of_nonpos (by linarith)]; linarith
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [abs_of_nonneg (by linarith)]; linarith
  refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ hdom
  filter_upwards [hbd] with x hx
  have hpow : |x| ^ m ≤ |x| ^ (2 * m) := pow_le_pow_right₀ hx (by omega)
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

end OMA.P_mo_214942

theorem OMA.solution : type_of% @OMA.S_mo_214942.main := OMA.P_mo_214942.solution
