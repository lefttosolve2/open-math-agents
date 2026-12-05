import OMAStatements.S_mo_261580
import Mathlib

namespace OMA.D261580

open MeasureTheory ProbabilityTheory Set

/-- positive fix-up of the identity: equal to `x` for `x > 0`, and `1` otherwise -/
noncomputable def p (x : ℝ) : ℝ := if 0 < x then x else 1

lemma p_pos (x : ℝ) : 0 < p x := by
  unfold p
  split_ifs with h
  · exact h
  · exact one_pos

lemma p_of_pos {x : ℝ} (h : 0 < x) : p x = x := if_pos h

lemma measurable_p : Measurable p :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const

lemma p_le {x c : ℝ} (hc : c < 1) (h : p x ≤ c) : x ≤ c := by
  unfold p at h
  split_ifs at h with hx
  · exact h
  · linarith

lemma expMeasure_Iic {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (Iic x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_cdf, cdf_expMeasure_eq hr]

lemma ae_pos {r : ℝ} (hr : 0 < r) : ∀ᵐ x ∂(expMeasure r), 0 < x := by
  have h : expMeasure r (Iic 0) = 0 := by
    rw [expMeasure_Iic hr]; simp
  rw [ae_iff]
  have e : {a : ℝ | ¬ 0 < a} = Iic 0 := by
    ext x; simp
  rw [e]; exact h

lemma map_half : (expMeasure 1).map (fun x : ℝ => x / 2) = expMeasure 2 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 2) two_pos
  have : IsProbabilityMeasure ((expMeasure 1).map (fun x : ℝ => x / 2)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have e : (fun x : ℝ => x / 2) ⁻¹' Iic x = Iic (2 * x) := by
    ext y
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [e, expMeasure_Iic one_pos, expMeasure_Iic two_pos]
  have e2 : (0 ≤ 2 * x) ↔ 0 ≤ x := by constructor <;> intro h <;> linarith
  simp [e2]

lemma num_aux : ¬ (1 - Real.exp (-(1 / 8)) ≤ (1 - Real.exp (-(1 / 4))) * (1 - Real.exp (-(1 / 4)))) := by
  have h1 : (-(1 / 4) : ℝ) + 1 ≤ Real.exp (-(1 / 4)) := Real.add_one_le_exp _
  have h2 : Real.exp (-(1 / 4) : ℝ) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h3 : (1 / 8 : ℝ) + 1 ≤ Real.exp (1 / 8) := Real.add_one_le_exp _
  have h4 : Real.exp (-(1 / 8) : ℝ) * Real.exp (1 / 8) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-(1 / 8) : ℝ) := Real.exp_pos _
  intro h
  nlinarith

end OMA.D261580

open MeasureTheory ProbabilityTheory Set OMA.D261580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main) := by
  intro h
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 2) two_pos
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (ℝ × ℝ), μ = (expMeasure 1).prod (expMeasure 2) := ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hae1 : ∀ᵐ z ∂μ, 0 < z.1 := by
    rw [hμ]; exact Measure.quasiMeasurePreserving_fst.ae (ae_pos one_pos)
  have hae2 : ∀ᵐ z ∂μ, 0 < z.2 := by
    rw [hμ]; exact Measure.quasiMeasurePreserving_snd.ae (ae_pos two_pos)
  have hfst : μ.map Prod.fst = expMeasure 1 := by simp [hμ]
  have hsnd : μ.map Prod.snd = expMeasure 2 := by simp [hμ]
  have hb : OMA.S_mo_261580.hypoexp [2] = expMeasure 2 := by simp [OMA.S_mo_261580.hypoexp]
  have ha : OMA.S_mo_261580.hypoexp [1, 2] = μ.map (fun z : ℝ × ℝ => z.1 + z.2) := by
    simp [OMA.S_mo_261580.hypoexp, hμ]
  have hX : μ.map (fun z : ℝ × ℝ => p z.1 + p z.2) = OMA.S_mo_261580.hypoexp [1, 2] := by
    rw [ha]
    apply Measure.map_congr
    filter_upwards [hae1, hae2] with z h1 h2
    rw [p_of_pos h1, p_of_pos h2]
  have hY : μ.map (fun z : ℝ × ℝ => p z.2) = OMA.S_mo_261580.hypoexp [2] := by
    rw [hb, ← hsnd]
    apply Measure.map_congr
    filter_upwards [hae2] with z h2
    rw [p_of_pos h2]
  have hY' : μ.map (fun z : ℝ × ℝ => p z.1 / 2) = OMA.S_mo_261580.hypoexp [2] := by
    rw [hb, ← map_half, ← hfst, Measure.map_map (by fun_prop) measurable_fst]
    apply Measure.map_congr
    filter_upwards [hae1] with z h1
    simp [p_of_pos h1]
  have mp := measurable_p
  have key := h [1, 2] [2] (by simp) (by simp) (by simp) (by simp) (ℝ × ℝ) μ
    (fun z => p z.1 + p z.2) (fun z => p z.2) (fun z => p z.1 + p z.2) (fun z => p z.1 / 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hX hY hX hY'
    (fun z => by have := p_pos z.1; linarith)
    (fun z => by have := p_pos z.1; have := p_pos z.2; linarith)
  have e1 : μ.map (fun z : ℝ × ℝ => p z.1 + p z.2 - p z.2) (Iic (1 / 8))
      = ENNReal.ofReal (1 - Real.exp (-(1 / 8))) := by
    have e : μ.map (fun z : ℝ × ℝ => p z.1 + p z.2 - p z.2) = expMeasure 1 := by
      rw [← hfst]
      apply Measure.map_congr
      filter_upwards [hae1] with z h1
      simp [p_of_pos h1]
    rw [e, expMeasure_Iic one_pos]
    norm_num
  have e2 : μ.map (fun z : ℝ × ℝ => p z.1 + p z.2 - p z.1 / 2) (Iic (1 / 8))
      ≤ ENNReal.ofReal (1 - Real.exp (-(1 / 4))) * ENNReal.ofReal (1 - Real.exp (-(1 / 4))) := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    calc μ ((fun z : ℝ × ℝ => p z.1 + p z.2 - p z.1 / 2) ⁻¹' Iic (1 / 8))
        ≤ μ (Iic (1 / 4) ×ˢ Iic (1 / 8)) := by
          apply measure_mono
          rintro ⟨x, y⟩ hz
          simp only [mem_preimage, mem_Iic] at hz
          have := p_pos x
          have := p_pos y
          exact ⟨p_le (by norm_num) (by linarith), p_le (by norm_num) (by linarith)⟩
      _ = expMeasure 1 (Iic (1 / 4)) * expMeasure 2 (Iic (1 / 8)) := by
          rw [hμ, Measure.prod_prod]
      _ = _ := by
          rw [expMeasure_Iic one_pos, expMeasure_Iic two_pos]
          norm_num
  rw [← key, e1] at e2
  rw [← ENNReal.ofReal_mul (by
    have : Real.exp (-(1 / 4) : ℝ) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith)] at e2
  rw [ENNReal.ofReal_le_ofReal_iff (mul_self_nonneg _)] at e2
  exact num_aux e2
