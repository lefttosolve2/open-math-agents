import OMAStatements.S_mo_37363
import Mathlib

open OMA.S_mo_37363 MeasureTheory

namespace OMA.P_mo_37363

/-- `h x = 1 / (1 + |x|)`. -/
noncomputable def h (x : ℝ) : ℝ := 1 / (1 + |x|)

theorem h_pos (x : ℝ) : 0 < h x := by unfold h; positivity

theorem h_le_one (x : ℝ) : h x ≤ 1 := by
  unfold h; rw [div_le_one (by positivity)]; linarith [abs_nonneg x]

theorem h_cont : Continuous h := by
  unfold h
  exact continuous_const.div (continuous_const.add continuous_abs)
    (fun x => by positivity)

noncomputable def f (x : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 - h x else if n = 1 then h x else 0

noncomputable def g (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem h_integrable (m : Measure ℝ) [IsProbabilityMeasure m] : Integrable h m := by
  refine Integrable.of_bound (C := 1) h_cont.aestronglyMeasurable (Filter.Eventually.of_forall
    fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (h_pos x)]; exact h_le_one x

theorem cost_eq (m : Measure ℝ) [IsProbabilityMeasure m] : cost g f m = 2 * ∫ x, h x ∂m := by
  unfold cost
  rw [tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_pair (by norm_num)]
    simp only [g, f, mixed, if_true, one_ne_zero, if_false, sub_zero, zero_sub]
    rw [integral_sub (integrable_const 1) (h_integrable m), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    have hpos : 0 ≤ ∫ x, h x ∂m := integral_nonneg fun x => (h_pos x).le
    rw [show (1 : ℝ) - (1 - ∫ x, h x ∂m) = ∫ x, h x ∂m by ring, abs_of_nonneg hpos, abs_neg,
      abs_of_nonneg hpos]
    ring
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [g, f, mixed, hn.1, hn.2]

end OMA.P_mo_37363

open OMA.P_mo_37363 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37363.main) := by
  intro H
  have hg : IsProbSeq g := by
    refine ⟨fun n => by unfold g; split_ifs <;> norm_num, ?_⟩
    unfold g
    rw [tsum_ite_eq]
  have hf : ∀ x, IsProbSeq (f x) := by
    intro x
    refine ⟨fun n => ?_, ?_⟩
    · unfold f; split_ifs
      · linarith [h_le_one x]
      · exact (h_pos x).le
      · exact le_rfl
    · rw [tsum_eq_sum (s := {0, 1})]
      · rw [Finset.sum_pair (by norm_num)]; simp [f]
      · intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [f, hn.1, hn.2]
  have hc : ∀ n, Continuous (fun x => f x n) := by
    intro n
    unfold f
    split_ifs
    · exact continuous_const.sub h_cont
    · exact h_cont
    · exact continuous_const
  obtain ⟨μ, hμ, -, hmin⟩ := H g f hg hf hc
  have hpos : 0 < ∫ x, h x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (h_pos x).le) (h_integrable μ)]
    have : Function.support h = Set.univ := by
      ext x; simp [(h_pos x).ne']
    rw [this, measure_univ]; norm_num
  set c := ∫ x, h x ∂μ
  set R : ℝ := 2 / c with hR
  have hR0 : 0 < R := by positivity
  let ν := volume.restrict (Set.Icc R (R + 1))
  haveI : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num⟩
  have hac : ν ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have h1 := hmin ν inferInstance hac
  rw [cost_eq μ, cost_eq ν] at h1
  have hbound : ∫ x, h x ∂ν ≤ 1 / (1 + R) := by
    have hae : ∀ᵐ x ∂ν, h x ≤ 1 / (1 + R) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      unfold h
      rw [abs_of_nonneg (by linarith [hx.1])]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [hx.1])
    calc ∫ x, h x ∂ν ≤ ∫ _x, 1 / (1 + R) ∂ν :=
          integral_mono_ae (h_integrable ν) (integrable_const _) hae
      _ = 1 / (1 + R) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hRc : R * c = 2 := by rw [hR]; field_simp
  have hlt : 1 / (1 + R) < c := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith
