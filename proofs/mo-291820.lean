import OMAStatements.S_mo_291820
import Mathlib
namespace OMA.P_mo_291820

open MeasureTheory Filter Topology

noncomputable def ν (ε : ℝ) : Measure ℝ :=
  if ε < 1 then ENNReal.ofReal (ε ^ 2) • Measure.dirac (-(1 / ε)) +
      ENNReal.ofReal (1 - ε ^ 2) • Measure.dirac 0
    else Measure.dirac (-ε)

lemma ν_lt {ε : ℝ} (h : ε < 1) : ν ε = ENNReal.ofReal (ε ^ 2) • Measure.dirac (-(1 / ε)) +
      ENNReal.ofReal (1 - ε ^ 2) • Measure.dirac 0 := if_pos h

lemma ν_ge {ε : ℝ} (h : ¬ ε < 1) : ν ε = Measure.dirac (-ε) := if_neg h

lemma integ_lt {ε : ℝ} (h0 : 0 < ε) (h : ε < 1) (f : ℝ → ℝ) :
    Integrable f (ν ε) ∧ ∫ x, f x ∂(ν ε) = ε ^ 2 * f (-(1 / ε)) + (1 - ε ^ 2) * f 0 := by
  rw [ν_lt h]
  have i1 : Integrable f (ENNReal.ofReal (ε ^ 2) • Measure.dirac (-(1 / ε))) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have i2 : Integrable f (ENNReal.ofReal (1 - ε ^ 2) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨i1.add_measure i2, ?_⟩
  rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by nlinarith)]
  simp [smul_eq_mul]

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_291820.main) := by
  intro H
  have hprops : ∀ ε > 0, IsProbabilityMeasure (ν ε) ∧ Integrable (fun x : ℝ => x) (ν ε) ∧
      Integrable (fun x : ℝ => x ^ 2) (ν ε) ∧ ∫ x, x ∂(ν ε) = -ε := by
    intro ε hε
    by_cases h : ε < 1
    · obtain ⟨i1, e1⟩ := integ_lt hε h (fun x => x)
      obtain ⟨i2, -⟩ := integ_lt hε h (fun x => x ^ 2)
      refine ⟨⟨?_⟩, i1, i2, ?_⟩
      · rw [ν_lt h]
        simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by positivity) (by nlinarith)]
        simp
      · rw [e1]
        field_simp
        ring
    · rw [ν_ge h]
      refine ⟨inferInstance, integrable_dirac (by simp), integrable_dirac (by simp), ?_⟩
      simp
  have hsq : ∀ ε, 0 < ε → ε < 1 → ∫ x, x ^ 2 ∂(ν ε) = 1 := by
    intro ε h0 h1
    rw [(integ_lt h0 h1 (fun x => x ^ 2)).2]
    field_simp
    ring
  have hT : Tendsto (fun ε => ∫ x, x ^ 2 ∂(ν ε)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact (hsq ε hε.1 hε.2).symm
  have hE := H ν 1 hprops hT one_pos
  have hZ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ 0 < ν ε (Set.Ioi 0) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    rw [ν_lt hε.2]
    simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']
    exact fun _ => hε.1.le
  obtain ⟨ε, h1, h2⟩ := (hE.and hZ).exists
  exact h2 h1

end OMA.P_mo_291820

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291820.main) := OMA.P_mo_291820.disproof_aux
