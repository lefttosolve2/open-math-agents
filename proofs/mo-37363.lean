import OMAStatements.S_mo_37363
import Mathlib

open OMA.S_mo_37363
open MeasureTheory

noncomputable def ff (x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then |x| / (1 + |x|) else if n = 1 then 1 / (1 + |x|) else 0

noncomputable def gg (n : ℕ) : ℝ := if n = 0 then 1 else 0

lemma den_pos (x : ℝ) : 0 < 1 + |x| := by positivity

lemma h_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Integrable (fun x : ℝ => 1 / (1 + |x|)) ρ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun x => ?_)
  · exact (continuous_const.div (continuous_const.add continuous_abs)
      (fun x => (den_pos x).ne')).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (by have := den_pos x; positivity)]
    rw [div_le_one (den_pos x)]; linarith [abs_nonneg x]

lemma cost_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    cost gg ff ρ = 2 * ∫ x, 1 / (1 + |x|) ∂ρ := by
  have hI := h_int ρ
  have e0 : mixed ff ρ 0 = 1 - ∫ x, 1 / (1 + |x|) ∂ρ := by
    unfold mixed ff
    simp only [if_true]
    have : (fun x : ℝ => |x| / (1 + |x|)) = fun x => 1 - 1 / (1 + |x|) := by
      funext x; field_simp [(den_pos x).ne']; ring
    rw [this, integral_sub (integrable_const 1) hI, integral_const]
    simp
  have e1 : mixed ff ρ 1 = ∫ x, 1 / (1 + |x|) ∂ρ := by
    unfold mixed ff; simp
  have hnn : 0 ≤ ∫ x, 1 / (1 + |x|) ∂ρ :=
    integral_nonneg fun x => by have := den_pos x; positivity
  unfold cost
  rw [tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, e0, e1]
    simp only [gg, if_true, one_ne_zero, if_false]
    rw [show (1 : ℝ) - (1 - ∫ x, 1 / (1 + |x|) ∂ρ) = ∫ x, 1 / (1 + |x|) ∂ρ by ring,
      zero_sub, abs_neg, abs_of_nonneg hnn]
    ring
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    simp [gg, mixed, ff, h0, h1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37363.main) := by
  intro H
  have hg : IsProbSeq gg := by
    refine ⟨fun n => by unfold gg; split_ifs <;> norm_num, ?_⟩
    unfold gg; rw [tsum_ite_eq]
  have hf : ∀ x, IsProbSeq (ff x) := by
    intro x
    have hp := den_pos x
    refine ⟨fun n => by unfold ff; split_ifs <;> positivity, ?_⟩
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, ff]
      field_simp
      ring
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      simp [ff, h0, h1]
  have hc : ∀ n, Continuous (fun x => ff x n) := by
    intro n
    unfold ff
    split_ifs
    · exact continuous_abs.div (continuous_const.add continuous_abs) (fun x => (den_pos x).ne')
    · exact continuous_const.div (continuous_const.add continuous_abs) (fun x => (den_pos x).ne')
    · exact continuous_const
  obtain ⟨μ, hμ, _, hmin⟩ := H gg ff hg hf hc
  set I := ∫ x, 1 / (1 + |x|) ∂μ with hIdef
  have hIpos : 0 < I := by
    rw [hIdef, integral_pos_iff_support_of_nonneg (fun x => by have := den_pos x; positivity)
      (h_int μ)]
    have : Function.support (fun x : ℝ => 1 / (1 + |x|)) = Set.univ := by
      ext x; simp [(den_pos x).ne']
    rw [this, measure_univ]; exact one_pos
  set R : ℝ := 2 / I with hR
  have hR0 : 0 ≤ R := by positivity
  let ν : Measure ℝ := volume.restrict (Set.Icc R (R + 1))
  haveI : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hac : ν ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hle := hmin ν inferInstance hac
  rw [cost_eq, cost_eq] at hle
  have hb : ∫ x, 1 / (1 + |x|) ∂ν ≤ 1 / (1 + R) := by
    have hconst : ∫ _x, (1 / (1 + R)) ∂ν = 1 / (1 + R) := by simp
    rw [← hconst]
    refine integral_mono_ae (h_int ν) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hx1 : R ≤ x := hx.1
    rw [abs_of_nonneg (by linarith)]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hlt : 1 / (1 + R) < I := by
    rw [div_lt_iff₀ (by linarith), hR]
    have : I * (1 + 2 / I) = I + 2 := by field_simp
    rw [this]; linarith
  linarith
