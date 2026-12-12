import OMAStatements.S_mo_76324
import Mathlib

open OMA.S_mo_76324 MeasureTheory in
theorem X76324_half (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (c : ℝ × ℝ)
    (hμ : μ.map (reflection c) = μ) (L : ℝ × ℝ → ℝ) (hL : Continuous L)
    (hR : ∀ x, L (reflection c x) = 2 * L c - L x) :
    (L c ≤ 0 → (1 / 2 : ENNReal) ≤ μ {x | L x ≤ 0}) ∧
    (L c < 0 → [μ.IsOpenPosMeasure] → (1 / 2 : ENNReal) < μ {x | L x < 0}) := by
  have hRm : Measurable (reflection c) := by unfold reflection; fun_prop
  have hpre (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) : μ (reflection c ⁻¹' T) = μ T := by
    rw [← Measure.map_apply hRm hT, hμ]
  constructor
  · intro hc
    let S := {x | L x ≤ 0}
    have hSm : MeasurableSet S := measurableSet_le hL.measurable measurable_const
    have h1 : μ Sᶜ ≤ μ S := by
      rw [← hpre _ hSm.compl]
      apply measure_mono
      intro x hx
      change ¬ L (reflection c x) ≤ 0 at hx
      rw [hR, not_le] at hx
      change L x ≤ 0
      linarith
    apply ENNReal.div_le_of_le_mul
    rw [mul_two, ← measure_univ (μ := μ), ← measure_add_measure_compl hSm]
    exact add_le_add_right h1 _
  · intro hc _
    let S := {x | L x < 0}
    let P := reflection c ⁻¹' Sᶜ
    have hSm : MeasurableSet S := measurableSet_lt hL.measurable measurable_const
    have hPm : MeasurableSet P := hRm hSm.compl
    have hsub : P ⊆ S := by
      intro x hx
      change ¬ L (reflection c x) < 0 at hx
      rw [hR, not_lt] at hx
      change L x < 0
      linarith
    let U := {x | 2 * L c < L x ∧ L x < 0}
    have hUo : IsOpen U :=
      (isOpen_lt continuous_const hL).inter (isOpen_lt hL continuous_const)
    have hUne : U.Nonempty := ⟨c, by change _ ∧ _; constructor <;> linarith⟩
    have hUsub : U ⊆ S \ P := by
      rintro x ⟨hl, hu⟩
      refine ⟨hu, ?_⟩
      change ¬ ¬ L (reflection c x) < 0
      rw [not_not, hR]
      linarith
    have hpos : 0 < μ (S \ P) := (hUo.measure_pos μ hUne).trans_le (measure_mono hUsub)
    have h1 : μ Sᶜ < μ S := by
      rw [← hpre _ hSm.compl]
      change μ P < μ S
      rw [← measure_sdiff_add_inter S hPm, Set.inter_eq_right.mpr hsub, add_comm]
      exact ENNReal.lt_add_right (measure_ne_top μ _) hpos.ne'
    apply ENNReal.div_lt_of_lt_mul
    rw [mul_two, ← measure_univ (μ := μ), ← measure_add_measure_compl hSm]
    exact ENNReal.add_lt_add_left (measure_ne_top μ _) h1

open OMA.S_mo_76324 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_76324.main := by
  intro μ _ _ c a hμ
  let L (i j : Fin 3) (x : ℝ × ℝ) := squaredDistance x (a i) - squaredDistance x (a j)
  have half (i j : Fin 3) := X76324_half μ c hμ (L i j)
    (by unfold L squaredDistance; fun_prop)
    (by intro x; simp only [L, squaredDistance, reflection]; ring)
  constructor
  · obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
      (fun k => squaredDistance c (a k)) Finset.univ_nonempty
    refine ⟨i, fun j => ?_⟩
    simpa only [L, sub_nonpos] using (half i j).1 (sub_nonpos.mpr (hi j (Finset.mem_univ _)))
  · intro i hi j hj
    simpa only [L, sub_neg] using (half i j).2 (sub_neg.mpr (hi j hj))
